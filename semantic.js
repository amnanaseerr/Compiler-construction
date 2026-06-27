/* ================================================================
   W++ COMPILER  —  semantic.js
   Semantic Analyzer  (Symbol Table  +  Type Checking  +  Scope Rules)

   This file is SEMANTIC-ONLY. It assumes the token stream is
   grammatically "close enough" to walk (detectErrors() in parser.js
   already reported any pure grammar problems). Its job is to answer
   questions the grammar can't: "is this name declared?", "is this a
   type mismatch?", "is this used before being initialized?", "is
   this function called with the right number of arguments?".

   WHAT CHANGED vs the old version:
   ─────────────────────────────────────────────────────────────────
   1. Multi-function programs: the walker now scans every top-level
      function (not just main()), builds a FUNCTION TABLE first
      (name -> {paramTypes, returnType, line}), then walks each
      function body in its own fresh scope (with parameters
      pre-declared as initialized locals).

   2. Arrays: "int arr[5];" now declares 'arr' as a symbol with
      isArray=true. "arr[10] = 100;" and "arr[i]" are recognized as
      array-subscript usage, not as separate broken statements. The
      old version's parser desynced on array syntax, which corrupted
      everything semantic.js saw afterward — that desync is fixed in
      parser.js, and this file independently walks the same array
      grammar correctly.

   3. Function calls: "sum(5)" is now resolved against the function
      table. If 'sum' isn't a known function -> undeclared-function
      error. If the argument count doesn't match the declared
      parameter count -> a clear "wrong number of arguments" error.

   4. The root cause of almost all the old false "undeclared" errors
      (b, arr, result, d, temp, etc.) was token-stream DESYNC caused
      by the old parser's lack of array support. Once the walker here
      uses the same correct grammar as parser.js, normal declarations
      are found and added to the symbol table exactly once, so
      legitimate uses are no longer flagged.
   ================================================================ */

'use strict';

// ================================================================
// 0.  SHARED CONSTANTS
// ================================================================

// NOTE: BUILTIN_IDS is declared once in parser.js and reused here —
// both files are loaded on the same page, so we don't redeclare it
// (a duplicate `const` would throw a SyntaxError in the browser).

const TYPE_OF_LITERAL = {
  LITERAL_INTEGER: 'int',
  LITERAL_FLOAT:   'float',
  LITERAL_CHAR:    'char',
  CHAR:            'char',
  LITERAL_STRING:  'string',
  STRING:          'string'
};

const COMPATIBLE = {
  int:    new Set(['int']),
  float:  new Set(['int', 'float', 'double']),
  double: new Set(['int', 'float', 'double']),
  long:   new Set(['int']),
  short:  new Set(['int']),
  char:   new Set(['char']),
  string: new Set(['string']),
  bool:   new Set(['int', 'bool'])
};

// ================================================================
// 1.  SEMANTIC ANALYZER
// ================================================================

function detectSemanticErrors(source, tokens) {
  const errors  = [];
  const errKeys = new Set();
  const srcLines = source.split('\n');

  function addError(line, col, msg) {
    const key = `${line}|${col}|${msg}`;
    if (errKeys.has(key)) return;
    errKeys.add(key);
    errors.push({
      line: line || 1,
      col:  col  || 1,
      msg,
      snippet: srcLines[(line || 1) - 1] || ''
    });
  }

  const toks = tokens.filter(t => t.category !== 'COMMENT');
  if (toks.length === 0) return errors;

  // ----------------------------------------------------------------
  // Scope stack: Map(name -> {type, line, col, initialized, syntaxError, isArray})
  // ----------------------------------------------------------------
  const scopes = [new Map()];

  function declare(name, type, tok, isInitialized, hasSyntaxError, isArray, arraySize) {
    const scope = scopes[scopes.length - 1];
    if (scope.has(name)) {
      const prevDecl = scope.get(name);
      if (!prevDecl.syntaxError) {
        addError(tok.line, tok.col,
          `Redeclaration of '${name}' — already declared at line ${prevDecl.line} (semantic error)`);
      }
      return;
    }
    scope.set(name, {
      type,
      line: tok.line,
      col:  tok.col,
      initialized: !!isInitialized,
      syntaxError: !!hasSyntaxError,
      isArray: !!isArray,
      arraySize: typeof arraySize === 'number' ? arraySize : null
    });
  }

  function lookup(name) {
    for (let i = scopes.length - 1; i >= 0; i--) {
      if (scopes[i].has(name)) return scopes[i].get(name);
    }
    return null;
  }

  function markInitialized(name) {
    for (let i = scopes.length - 1; i >= 0; i--) {
      if (scopes[i].has(name)) {
        scopes[i].get(name).initialized = true;
        return;
      }
    }
  }

  function pushScope() { scopes.push(new Map()); }
  function popScope()  { if (scopes.length > 1) scopes.pop(); }

  // ----------------------------------------------------------------
  // Function table: name -> { paramTypes: [...], paramNames: [...], returnType, line, col }
  // Built in a pre-pass so calls can be checked regardless of
  // declaration order (e.g. main() calling sum() declared above it).
  // ----------------------------------------------------------------
  const functions = new Map();

  let pos = 0;
  function cur()     { return toks[pos]   || null; }
  function peek(n=1) { return toks[pos+n] || null; }
  function consume() { return toks[pos++] || null; }
  function isEOF()   { return pos >= toks.length; }

  function looksLikeFunctionHeader() {
    if (isEOF() || !DATATYPES.has(cur().value)) return false;
    const nameTok = peek();
    if (!nameTok) return false;
    const isNameOk = nameTok.type === 'IDENTIFIER' || nameTok.value === 'main';
    return isNameOk && peek(2) && peek(2).value === '(';
  }

  // Skip balanced braces (used for pre-pass body skipping).
  function skipBalanced(openVal, closeVal) {
    if (isEOF() || cur().value !== openVal) return;
    let depth = 0;
    do {
      if (cur().value === openVal) depth++;
      else if (cur().value === closeVal) depth--;
      consume();
    } while (!isEOF() && depth > 0);
  }

  // PRE-PASS: collect all function signatures without evaluating bodies.
  function collectFunctionSignatures() {
    const savedPos = pos;
    pos = 0;
    while (!isEOF()) {
      if (looksLikeFunctionHeader()) {
        const fnTok = cur();
        const returnType = consume().value;
        const nameTok = consume();
        const fnName = nameTok.value;

        const paramTypes = [];
        const paramNames = [];
        if (!isEOF() && cur().value === '(') {
          consume();
          while (!isEOF() && cur().value !== ')') {
            if (DATATYPES.has(cur().value)) {
              const pType = consume().value;
              let pName = null;
              if (!isEOF() && cur().type === 'IDENTIFIER') {
                pName = consume().value;
              }
              let pIsArray = false;
              if (!isEOF() && cur().value === '[') {
                pIsArray = true;
                consume();
                if (!isEOF() && cur().value === ']') consume();
              }
              paramTypes.push(pIsArray ? pType + '[]' : pType);
              paramNames.push(pName);
              if (!isEOF() && cur().value === ',') consume();
            } else {
              consume(); // skip unexpected token defensively
            }
          }
          if (!isEOF() && cur().value === ')') consume();
        }

        if (functions.has(fnName)) {
          addError(nameTok.line, nameTok.col,
            `Redeclaration of function '${fnName}' — already declared at line ${functions.get(fnName).line} (semantic error)`);
        } else {
          functions.set(fnName, {
            returnType, paramTypes, paramNames,
            line: fnTok.line, col: fnTok.col
          });
        }

        // skip the body without analyzing it (real walk happens later)
        if (!isEOF() && cur().value === '{') skipBalanced('{', '}');
        else if (!isEOF() && cur().value === ';') consume();
        continue;
      }
      consume();
    }
    pos = savedPos;
  }

  collectFunctionSignatures();

  if (!functions.has('main')) {
    // parser.js already reports the missing-main syntax error;
    // semantic analysis simply has nothing to walk.
    return errors;
  }

  // ----------------------------------------------------------------
  // Token-list expression reader (skips built-ins, respects nesting)
  // ----------------------------------------------------------------
  // Tokens that mark the start of a NEW statement. If we're scanning
  // an expression at depth 0 and run into one of these without first
  // hitting an explicit stop value (',' or ';'), it almost certainly
  // means the previous statement's ';' was missing (a syntax error
  // parser.js already reports separately). Stop here instead of
  // swallowing the next statement's tokens into "this" expression —
  // that swallowing is what previously caused legitimately-declared
  // variables in the next statement to be missed entirely and then
  // misreported as "undeclared" later.
  const STATEMENT_START = new Set([
    'if', 'while', 'for', 'do', 'return', 'break', 'continue',
    'print', 'read', 'else'
  ]);

  function readExprTokens(stopVals) {
    const out = [];
    let depth = 0;
    while (!isEOF()) {
      const t = cur();
      if (depth === 0 && stopVals.includes(t.value)) break;
      if (depth === 0 && (DATATYPES.has(t.value) || STATEMENT_START.has(t.value))) break;
      // ERROR tokens (unterminated strings, bad chars) stop expression reading
      // and are NOT added to out[] — parser already reported the lexical error.
      if (t.category === 'ERROR') { consume(); break; }

      if (['(', '[', '{'].includes(t.value)) {
        depth++;
        if (!BUILTIN_IDS.has(t.value)) out.push(t);
        consume();
      } else if ([')', ']', '}'].includes(t.value)) {
        if (depth === 0) break;
        depth--;
        out.push(t);
        consume();
      } else {
        if (!BUILTIN_IDS.has(t.value)) out.push(t);
        consume();
      }
    }
    return out;
  }

  // Check identifier usage (+ function-call validation) in an
  // expression token list. Returns the inferred type of the
  // expression's first resolvable term (used for simple type-mismatch
  // checks on assignment/initialization), and ALSO flags arithmetic
  // operand mismatches anywhere in the expression (e.g. int + string),
  // not just at the very start of the expression.
  const ARITH_OPS = new Set(['+', '-', '*', '/', '%']);

  function checkExprUsage(exprToks) {
    let inferredType = null;
    // operandTypes[i] = type of the operand token at index i (or null
    // if it's an operator/paren/unresolvable). Used afterward to scan
    // for "TYPE op TYPE" mismatches across the whole expression.
    const operandType = new Array(exprToks.length).fill(null);

    for (let k = 0; k < exprToks.length; k++) {
      const tk = exprToks[k];

      if (BUILTIN_IDS.has(tk.value)) continue;
      if (tk.category === 'ERROR') continue; // lexical error token — already reported

      if (tk.type === 'IDENTIFIER') {
        const isCall  = exprToks[k+1] && exprToks[k+1].value === '(';
        const isIndex = exprToks[k+1] && exprToks[k+1].value === '[';

        if (isCall) {
          checkFunctionCall(tk, exprToks, k);
          // skip ahead past the call's argument list so we don't
          // re-check the same identifiers as bare variable usage
          let depth = 0;
          let j = k + 1;
          for (; j < exprToks.length; j++) {
            if (exprToks[j].value === '(') depth++;
            else if (exprToks[j].value === ')') { depth--; if (depth === 0) break; }
          }
          const fn = functions.get(tk.value);
          const callType = fn ? fn.returnType : null;
          operandType[k] = callType;
          if (inferredType === null) inferredType = callType;
          k = j; // resume after the matching ')'
          continue;
        }

        const sym = lookup(tk.value);
        if (!sym) {
          if (functions.has(tk.value)) {
            // referencing a function name without calling it — not
            // an error W++ needs to police; skip silently.
            continue;
          }
          addError(tk.line, tk.col,
            `Use of undeclared identifier '${tk.value}' (semantic error)`);
          continue;
        }
        if (sym.syntaxError) continue;

        if (isIndex && !sym.isArray) {
          addError(tk.line, tk.col,
            `'${tk.value}' is not an array — cannot use '[]' subscript (semantic error)`);
        }
        if (isIndex && sym.isArray) {
          // Validate the subscript expression's type AND, when the
          // index is a constant integer literal and the array's
          // declared size is known, validate it's in bounds.
          let depth = 0;
          let j = k + 1;
          const idxToks = [];
          for (; j < exprToks.length; j++) {
            if (exprToks[j].value === '[') { depth++; if (depth === 1) continue; }
            if (exprToks[j].value === ']') { depth--; if (depth === 0) break; }
            idxToks.push(exprToks[j]);
          }
          const idxType = checkExprUsage(idxToks);
          if (idxType && idxType !== 'int') {
            const firstTok = idxToks[0] || tk;
            addError(firstTok.line, firstTok.col,
              `Type mismatch: array index for '${tk.value}' must be of type 'int' but got '${idxType}' (semantic error)`);
          } else if (idxToks.length === 1 && idxToks[0].type === 'LITERAL_INTEGER' &&
                     typeof sym.arraySize === 'number') {
            const idxVal = parseInt(idxToks[0].value, 10);
            if (idxVal < 0 || idxVal >= sym.arraySize) {
              addError(idxToks[0].line, idxToks[0].col,
                `Array index out of bounds: '${tk.value}' has size ${sym.arraySize} but index ${idxVal} was used (semantic error)`);
            }
          }
        }

        if (!sym.initialized && !isIndex) {
          addError(tk.line, tk.col,
            `Variable '${tk.value}' is used before being initialized — declare with a value first (semantic error)`);
        }
        operandType[k] = sym.isArray && !isIndex ? null : sym.type;
        if (inferredType === null) inferredType = operandType[k];
      } else if (TYPE_OF_LITERAL[tk.type]) {
        operandType[k] = TYPE_OF_LITERAL[tk.type];
        if (inferredType === null) inferredType = operandType[k];
      } else if (tk.value === 'true' || tk.value === 'false') {
        operandType[k] = 'bool';
        if (inferredType === null) inferredType = operandType[k];
      }
    }

    // Scan for "operand ARITH_OP operand" pairs with incompatible types,
    // e.g.  int + string   ->  flag at the operator's position.
    // Only flag when BOTH sides resolved to a concrete type and neither
    // side is compatible with the other (string mixed with a numeric
    // type is always invalid in W++; numeric-with-numeric is fine).
    for (let k = 1; k < exprToks.length - 1; k++) {
      const opTok = exprToks[k];
      if (!ARITH_OPS.has(opTok.value)) continue;
      const leftType  = operandType[k - 1];
      const rightType = operandType[k + 1];
      if (!leftType || !rightType) continue;
      const leftIsString  = leftType === 'string' || leftType === 'char';
      const rightIsString = rightType === 'string' || rightType === 'char';
      const mismatch = leftIsString !== rightIsString; // one is text, other is numeric
      if (mismatch) {
        addError(opTok.line, opTok.col,
          `Invalid operands: cannot apply '${opTok.value}' to '${leftType}' and '${rightType}' (semantic error)`);
      }
    }

    return inferredType;
  }

  // Validates a function call's argument count (and a best-effort
  // type check on each argument) against the function table.
  function checkFunctionCall(nameTok, exprToks, callIdx) {
    const fn = functions.get(nameTok.value);
    if (!fn) {
      addError(nameTok.line, nameTok.col,
        `Call to undeclared function '${nameTok.value}' (semantic error)`);
      return;
    }

    // exprToks[callIdx+1] is '(' — collect argument groups up to the matching ')'
    let depth = 0;
    let j = callIdx + 1;
    const args = [];
    let curArg = [];
    for (; j < exprToks.length; j++) {
      const t = exprToks[j];
      if (t.value === '(') { depth++; if (depth === 1) continue; }
      if (t.value === ')') { depth--; if (depth === 0) { if (curArg.length) args.push(curArg); break; } }
      if (depth === 1 && t.value === ',') { args.push(curArg); curArg = []; continue; }
      curArg.push(t);
    }

    const expected = fn.paramTypes.length;
    const got = args.length;
    if (got !== expected) {
      addError(nameTok.line, nameTok.col,
        `Function '${nameTok.value}' expects ${expected} argument${expected === 1 ? '' : 's'} but got ${got} (semantic error)`);
    } else {
      // best-effort per-argument type check
      for (let a = 0; a < args.length; a++) {
        const argType = checkExprUsage(args[a]);
        const expectedType = fn.paramTypes[a];
        if (argType && expectedType && COMPATIBLE[expectedType] &&
            !expectedType.endsWith('[]') &&
            !COMPATIBLE[expectedType].has(argType)) {
          const firstTok = args[a][0] || nameTok;
          addError(firstTok.line, firstTok.col,
            `Type mismatch: argument ${a+1} of '${nameTok.value}' expects '${expectedType}' but got '${argType}' (semantic error)`);
        }
      }
    }
  }

  // ----------------------------------------------------------------
  // Variable declaration:  TYPE name [ '[' size ']' ] [ '=' expr ] (',' ...)* ';'
  // ----------------------------------------------------------------
  function processVarDecl() {
    const typeTok = consume();
    const declType = typeTok.value;

    while (true) {
      if (isEOF() || cur().type !== 'IDENTIFIER') {
        while (!isEOF() && cur().value !== ',' && cur().value !== ';') consume();
        if (!isEOF() && cur().value === ',') { consume(); continue; }
        break;
      }

      const idTok = consume();

      // Mirror parser.js's invalid-name detection: if the declared
      // name is immediately followed by another identifier (spaces
      // in a name, e.g. "first name") or by a symbol that can't
      // legally appear here (e.g. the '-' in "my-var"), the whole
      // declaration is malformed. parser.js already reports this as
      // a syntax error — don't also declare a bogus partial symbol
      // here and then walk the leftover tokens as if they were a
      // separate, unrelated statement (that's what previously caused
      // phantom "undeclared identifier" reports for things like
      // 'var' or 'name' that are actually part of the bad name).
      if (!isEOF() && (cur().type === 'IDENTIFIER' ||
          ['-', '@', '#', '$', '%', '!', '~', '`', '&', '^'].includes(cur().value))) {
        while (!isEOF() && cur().value !== ';' && cur().value !== '}') consume();
        if (!isEOF() && cur().value === ';') consume();
        return;
      }

      let hasSyntaxErr = false;
      let isInit       = false;
      let isArray      = false;
      let arraySize    = null;

      // Array declarator
      while (!isEOF() && cur().value === '[') {
        isArray = true;
        consume();
        if (!isEOF() && cur().value !== ']') {
          const sizeToks = readExprTokens([']']);
          // Self-referential array size: int arr[arr]
          for (const st of sizeToks) {
            if (st.type === 'IDENTIFIER' && st.value === idTok.value) {
              addError(st.line, st.col,
                `Self-referential array size: '${idTok.value}' cannot be used as its own array size before it is declared (semantic error)`);
            } else if (st.type === 'IDENTIFIER' && !lookup(st.value) && !functions.has(st.value)) {
              addError(st.line, st.col,
                `Use of undeclared identifier '${st.value}' (semantic error)`);
            }
          }
          if (sizeToks.length === 1 && sizeToks[0].type === 'LITERAL_INTEGER') {
            arraySize = parseInt(sizeToks[0].value, 10);
          }
        }
        if (!isEOF() && cur().value === ']') consume();
      }

      if (!isEOF() && cur().value === '=') {
        consume();
        if (isEOF() || cur().value === ';' || cur().value === ',') {
          hasSyntaxErr = true;
        } else if (isArray && cur().value === '{') {
          // array initializer list: walk each element for undeclared-use checks
          consume();
          while (!isEOF() && cur().value !== '}') {
            const elemToks = readExprTokens([',', '}']);
            checkExprUsage(elemToks);
            if (!isEOF() && cur().value === ',') consume();
          }
          if (!isEOF() && cur().value === '}') consume();
          isInit = true;
        } else {
          const exprToks = readExprTokens([';', ',']);

          // Self-referential initializer: int x = x + 1
          // idTok not yet declared, so flag its own name appearing on RHS
          for (const et of exprToks) {
            if (et.type === 'IDENTIFIER' && et.value === idTok.value) {
              addError(et.line, et.col,
                `Self-referential initialization: '${idTok.value}' used in its own initializer before being declared (semantic error)`);
            }
          }
          const filteredExpr = exprToks.filter(et => et.value !== idTok.value);
          const valType = checkExprUsage(filteredExpr);

          if (!isArray && valType && declType in COMPATIBLE &&
              !COMPATIBLE[declType].has(valType)) {
            addError(idTok.line, idTok.col,
              `Type mismatch: cannot initialize '${declType} ${idTok.value}' with a value of type '${valType}' (semantic error)`);
          }
          isInit = !hasSyntaxErr;
        }
      } else if (isArray) {
        // "int arr[5];" with no initializer — array exists but is
        // considered initialized (per-element init tracking is out
        // of scope for this checker).
        isInit = true;
      }

      declare(idTok.value, declType, idTok, isInit, hasSyntaxErr, isArray, arraySize);

      if (!isEOF() && cur().value === ',') { consume(); continue; }
      break;
    }
    if (!isEOF() && cur().value === ';') consume();
  }

  // ----------------------------------------------------------------
  // Assignment / bare expression statement (includes array element
  // assignment: arr[i] = expr;)
  // ----------------------------------------------------------------
  function processAssignmentOrExpr() {
    if (cur() && cur().type === 'IDENTIFIER') {
      const idTok = cur();
      const afterId = peek();

      // arr[index] = expr;   OR   arr[index]  (bare usage, rare)
      if (afterId && afterId.value === '[') {
        consume(); // identifier
        const sym = lookup(idTok.value);
        if (!sym) {
          if (!functions.has(idTok.value)) {
            addError(idTok.line, idTok.col,
              `Use of undeclared identifier '${idTok.value}' (semantic error)`);
          }
        } else if (!sym.isArray) {
          addError(idTok.line, idTok.col,
            `'${idTok.value}' is not an array — cannot use '[]' subscript (semantic error)`);
        }
        consume(); // '['
        const idxToks = readExprTokens([']']);
        const idxType = checkExprUsage(idxToks);
        if (sym && sym.isArray && idxType && idxType !== 'int') {
          const firstTok = idxToks[0] || idTok;
          addError(firstTok.line, firstTok.col,
            `Type mismatch: array index for '${idTok.value}' must be of type 'int' but got '${idxType}' (semantic error)`);
        } else if (sym && sym.isArray && idxToks.length === 1 &&
                   idxToks[0].type === 'LITERAL_INTEGER' &&
                   typeof sym.arraySize === 'number') {
          const idxVal = parseInt(idxToks[0].value, 10);
          if (idxVal < 0 || idxVal >= sym.arraySize) {
            addError(idxToks[0].line, idxToks[0].col,
              `Array index out of bounds: '${idTok.value}' has size ${sym.arraySize} but index ${idxVal} was used (semantic error)`);
          }
        }
        if (!isEOF() && cur().value === ']') consume();

        if (!isEOF() && ['=', '+=', '-=', '*=', '/=', '%='].includes(cur().value)) {
          consume(); // assignment op
          const exprToks = readExprTokens([';']);
          checkExprUsage(exprToks);
          if (sym) markInitialized(idTok.value);
        }
        if (!isEOF() && cur().value === ';') consume();
        return;
      }

      // plain assignment: name = expr;  /  name += expr;  etc.
      if (afterId && ['=', '+=', '-=', '*=', '/=', '%='].includes(afterId.value)) {
        consume(); // identifier
        const opTok = consume(); // operator

        const sym = lookup(idTok.value);
        if (!sym && !functions.has(idTok.value)) {
          addError(idTok.line, idTok.col,
            `Assignment to undeclared identifier '${idTok.value}' (semantic error)`);
        }

        const exprToks = readExprTokens([';']);
        if (opTok.value !== '=' && sym && !sym.initialized && !sym.syntaxError) {
          addError(idTok.line, idTok.col,
            `Variable '${idTok.value}' is used before being initialized — '${opTok.value}' requires an initial value (semantic error)`);
        }
        const valType = checkExprUsage(exprToks);

        if (sym && valType && opTok.value === '=' && sym.type in COMPATIBLE &&
            !sym.isArray && !COMPATIBLE[sym.type].has(valType)) {
          addError(idTok.line, idTok.col,
            `Type mismatch: cannot assign value of type '${valType}' to '${sym.type} ${idTok.value}' (semantic error)`);
        }

        if (sym) markInitialized(idTok.value);
        if (!isEOF() && cur().value === ';') consume();
        return;
      }
    }

    // bare expression statement (function call, i++, etc.)
    const exprToks = readExprTokens([';']);
    checkExprUsage(exprToks);

    if (exprToks.length === 2) {
      const [a, b] = exprToks;
      if (a.type === 'IDENTIFIER' && (b.value === '++' || b.value === '--')) {
        markInitialized(a.value);
      } else if ((a.value === '++' || a.value === '--') && b.type === 'IDENTIFIER') {
        markInitialized(b.value);
      }
    }

    if (!isEOF() && cur().value === ';') consume();
  }

  function skipParenExpr() {
    if (!isEOF() && cur().value === '(') {
      consume();
      const exprToks = [];
      let depth = 1;
      while (!isEOF() && depth > 0) {
        // Recovery: if we hit a block-opening '{' or a statement
        // terminator while still "inside" the condition, the ')' is
        // missing (a syntax error already reported by parser.js).
        // Stop here instead of consuming the rest of the function —
        // otherwise every declaration after this point would be
        // skipped over and falsely reported as "undeclared" later.
        if (cur().value === '{' || cur().value === ';' || cur().value === '}') break;
        if (cur().value === '(') depth++;
        else if (cur().value === ')') { depth--; if (depth === 0) { consume(); break; } }
        if (!BUILTIN_IDS.has(cur().value)) exprToks.push(cur());
        consume();
      }
      checkExprUsage(exprToks);
    }
  }

  function processStatement() {
    const t = cur();
    if (!t) return;

    if (t.value === '{') { processBlock(); return; }
    if (t.value === '}') return;

    if (DATATYPES.has(t.value)) { processVarDecl(); return; }

    if (t.value === 'if' || t.value === 'while') {
      consume();
      skipParenExpr();
      if (!isEOF() && cur().value === '{') processBlock();
      else if (!isEOF()) processStatement();
      if (t.value === 'if' && !isEOF() && cur().value === 'else') {
        consume();
        if (!isEOF() && cur().value === '{') processBlock();
        else if (!isEOF()) processStatement();
      }
      return;
    }

    if (t.value === 'do') {
      consume();
      if (!isEOF() && cur().value === '{') processBlock();
      else if (!isEOF()) processStatement();
      if (!isEOF() && cur().value === 'while') { consume(); skipParenExpr(); }
      if (!isEOF() && cur().value === ';') consume();
      return;
    }

    if (t.value === 'for') {
      consume();
      if (!isEOF() && cur().value === '(') {
        consume();
        pushScope();
        if (!isEOF() && cur().value !== ';') {
          if (DATATYPES.has(cur().value)) processVarDecl();
          else {
            const e = readExprTokens([';']);
            // handle for(i = 1; ...) as initialization, not use-before-init
            if (e.length >= 3 && e[0].type === 'IDENTIFIER' && e[1].value === '=') {
              const rhs = e.slice(2);
              checkExprUsage(rhs);
              if (lookup(e[0].value)) markInitialized(e[0].value);
            } else {
              checkExprUsage(e);
            }
            if (!isEOF() && cur().value === ';') consume();
          }
        } else if (!isEOF()) consume();
        if (!isEOF() && cur().value !== ';') {
          const e = readExprTokens([';']);
          checkExprUsage(e);
        }
        if (!isEOF() && cur().value === ';') consume();
        if (!isEOF() && cur().value !== ')') {
          const e = readExprTokens([')']);
          checkExprUsage(e);
        }
        if (!isEOF() && cur().value === ')') consume();
        if (!isEOF() && cur().value === '{') processBlock();
        else if (!isEOF()) processStatement();
        popScope();
      }
      return;
    }

    if (t.value === 'return') {
      consume();
      const e = readExprTokens([';']);
      checkExprUsage(e);
      if (!isEOF() && cur().value === ';') consume();
      return;
    }

    if (t.value === 'print' || t.value === 'read') {
      const kwTok = consume();
      const e = readExprTokens([';']);
      if (kwTok.value === 'print') {
        checkExprUsage(e);
      } else {
        for (const tk of e) {
          if (tk.type === 'IDENTIFIER') {
            if (!lookup(tk.value)) {
              addError(tk.line, tk.col,
                `Use of undeclared identifier '${tk.value}' (semantic error)`);
            } else {
              markInitialized(tk.value);
            }
          }
        }
      }
      if (!isEOF() && cur().value === ';') consume();
      return;
    }

    if (t.value === 'break' || t.value === 'continue') {
      consume();
      if (!isEOF() && cur().value === ';') consume();
      return;
    }

    if (t.value === 'else') {
      consume();
      if (!isEOF() && cur().value === '{') processBlock();
      else if (!isEOF()) processStatement();
      return;
    }

    processAssignmentOrExpr();
  }

  function processBlock() {
    if (!isEOF() && cur().value === '{') consume();
    pushScope();
    while (!isEOF() && cur().value !== '}') {
      const before = pos;
      while (!isEOF() && cur().value === ';') consume();
      if (isEOF() || cur().value === '}') break;
      processStatement();
      if (pos === before) consume();
    }
    if (!isEOF() && cur().value === '}') consume();
    popScope();
  }

  // ----------------------------------------------------------------
  // Walk every top-level function body, each in its own fresh
  // scope, with parameters pre-declared as initialized locals.
  // ----------------------------------------------------------------
  function processFunction() {
    consume(); // return type
    const nameTok = consume(); // function name
    const fnInfo = functions.get(nameTok.value);

    // fresh top-level scope per function
    scopes.length = 1;
    scopes[0] = new Map();

    if (fnInfo) {
      for (let i = 0; i < fnInfo.paramNames.length; i++) {
        const pName = fnInfo.paramNames[i];
        if (!pName) continue;
        let pType = fnInfo.paramTypes[i];
        const isArr = pType.endsWith('[]');
        if (isArr) pType = pType.slice(0, -2);
        scopes[0].set(pName, {
          type: pType, line: nameTok.line, col: nameTok.col,
          initialized: true, syntaxError: false, isArray: isArr, arraySize: null
        });
      }
    }

    // consume the parameter list tokens '(' ... ')'
    if (!isEOF() && cur().value === '(') {
      let depth = 0;
      do {
        if (cur().value === '(') depth++;
        else if (cur().value === ')') depth--;
        consume();
      } while (!isEOF() && depth > 0);
    }

    if (!isEOF() && cur().value === '{') {
      processBlock();
    } else if (!isEOF() && cur().value === ';') {
      consume(); // forward-declared prototype, no body
    }
  }

  // ----------------------------------------------------------------
  // Top-level walk: visit every function in source order.
  // ----------------------------------------------------------------
  pos = 0;
  while (!isEOF()) {
    if (looksLikeFunctionHeader()) {
      processFunction();
      continue;
    }
    consume();
  }

  return errors;
}