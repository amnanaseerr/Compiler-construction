/* ================================================================
   W++ COMPILER  —  parser.js
   Recursive Descent Parser  +  SYNTAX Error Detector  +  AST Builder

   This file is SYNTAX-ONLY. It checks the grammar of W++ source code:
   declarations, statements, expressions, braces/parens/brackets,
   semicolons, function definitions, etc.

   It does NOT know about variable types, scope, or "undeclared
   identifier" errors — that is semantic.js's job. Keeping the two
   separate means a syntax bug can never produce a wrong semantic
   error and vice versa.

   WHAT CHANGED vs the old version:
   ─────────────────────────────────────────────────────────────────
   1. Multiple top-level functions are now supported.
      int main() { ... } is still REQUIRED (per project spec), but
      the program can also contain other functions declared the same
      way, e.g.  int sum(int a, int b) { return a + b; }
      Previously the parser only recognized "int main" at the very
      start of the token stream, so ANY other function before main()
      produced 16+ cascading "outside any function" errors.

   2. Array declarations are now supported:
        int arr[5];
        int arr[5] = ...;   (not required by spec, but harmless)
        arr[10] = 100;
      Previously parseVarDecl() had no '[' handling at all, so
      "int arr[5];" desynced the parser and produced 5 cascading
      fake errors, and everything parsed AFTER it shifted out of
      alignment.

   3. Function CALL syntax (sum(5), sum(1,2,3)) was already handled
      by parsePostfix()/parseArgList() and continues to work — this
      was not the bug. The bug was upstream (array decl desync)
      corrupting the token stream before the call was ever reached.
   ================================================================ */

'use strict';

// W++ built-in identifiers. NOTE: cout/cin/endl are intentionally NOT
// included — W++ only supports 'print'/'read' for I/O, not C++-style
// stream operators. Using cout/cin/endl will correctly fall through
// to normal identifier handling and be reported as undeclared.
const BUILTIN_IDS = new Set(['true', 'false', 'null']);

// ================================================================
// 1.  RECURSIVE DESCENT PARSER  +  SYNTAX ERROR DETECTOR
// ================================================================

function detectErrors(source, tokens) {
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
  if (toks.length === 0) {
    return errors.sort((a, b) => a.line - b.line || a.col - b.col);
  }

  let pos = 0;
  let lastConsumedError = false; // set true when ERROR token consumed in parsePrimary

  function cur()     { return toks[pos]   || null; }
  function peek(n=1) { return toks[pos+n] || null; }
  function prev()    { return toks[pos-1] || null; }
  function consume() { return toks[pos++] || null; }
  function isEOF()   { return pos >= toks.length; }
  function lastTok() { return toks[toks.length - 1] || { line:1, col:1, value:'<EOF>' }; }

  function expect(val) {
    const t = cur();
    if (!t) {
      const lt = lastTok();
      addError(lt.line, lt.col, `Expected '${val}' but reached end of file`);
      return null;
    }
    if (t.value !== val) {
      // Special-case the most common/confusing pattern: a missing
      // closing ')' or ']' immediately followed by a statement
      // terminator. "Expected ')' but found ';'" reads like the ';'
      // itself is the mistake; what's actually wrong is that the
      // closing bracket is missing before it. State it that way.
      if ((val === ')' || val === ']') && t.value === ';') {
        addError(t.line, t.col, `Missing closing '${val}' before ';'`);
      } else {
        addError(t.line, t.col, `Expected '${val}' but found '${t.value}'`);
      }
      return null;
    }
    return consume();
  }

  function expectSemi() {
    const t = cur();
    if (t && t.value === ';') {
      consume();
      while (!isEOF() && cur().value === ';') {
        addError(cur().line, cur().col, `Extra ';' after statement — only one ';' expected`);
        consume();
      }
      return true;
    }
    const ref = prev() || (t || lastTok());
    // Space-in-identifier: "string first name" — two words on same line after identifier
    if (t && t.type === 'IDENTIFIER' && ref && ref.type === 'IDENTIFIER' && t.line === ref.line) {
      const good1 = ref.value + '_' + t.value;
      const good2 = ref.value + t.value[0].toUpperCase() + t.value.slice(1);
      addError(ref.line, ref.col,
        `Invalid identifier '${ref.value} ${t.value}' — spaces not allowed in identifiers (use '${good1}' or '${good2}')`);
      consume(); // consume 2nd word so no cascade
      return false;
    }
    // Suppress false "missing ;" when:
    // 1. Next token is ERROR (unterminated string ate the semicolon)
    // 2. Prev token was ERROR (unterminated string was the RHS expression)
    // 3. parsePrimary just consumed an ERROR token this statement
    // 4. Next token is '}' or EOF
    if (t && t.category === 'ERROR') { lastConsumedError = false; return false; }
    if (ref && ref.category === 'ERROR') { lastConsumedError = false; return false; }
    if (lastConsumedError) { lastConsumedError = false; return false; }
    if (!t || t.value === '}') return false;
    lastConsumedError = false;
    addError(ref.line, ref.col, `Missing ';' after statement`);
    return false;
  }

  function syncTo(...vals) {
    while (!isEOF() && !vals.includes(cur().value)) consume();
  }

  // ----------------------------------------------------------------
  // PROGRAM: a sequence of function declarations.
  // Exactly one of them must be "int main()". Anything that is not
  // a recognizable "TYPE IDENTIFIER (" function header at top level
  // is reported as a top-level error instead of nuking the whole
  // rest of the file.
  // ----------------------------------------------------------------
  function looksLikeFunctionHeader() {
    // TYPE IDENTIFIER '(' ...   OR   TYPE main '(' ...
    // NOTE: 'main' is lexed as a KEYWORD (type/category KEYWORD_MAIN),
    // not as an IDENTIFIER, so it needs its own check here.
    if (!cur() || !DATATYPES.has(cur().value)) return false;
    const nameTok = peek();
    if (!nameTok) return false;
    const isNameOk = nameTok.type === 'IDENTIFIER' || nameTok.value === 'main';
    return isNameOk && peek(2) && peek(2).value === '(';
  }

  function parseProgram() {
    let sawMain = false;

    while (!isEOF()) {
      if (looksLikeFunctionHeader()) {
        const isMain = peek().value === 'main';
        if (isMain) sawMain = true;
        parseFunction();
        continue;
      }

      const t = cur();
      if (t.category !== 'ERROR') {
        addError(t.line, t.col,
          `Unexpected '${t.value}' at top level — expected a function declaration (e.g. 'int main() { ... }')`);
      }
      consume();
    }

    if (!sawMain) {
      const meaningful = source
        .replace(/\/\/[^\n]*/g, '')
        .replace(/\/\*[\s\S]*?\*\//g, '')
        .trim();
      if (meaningful.length > 0) {
        addError(1, 1, `Missing 'int main()' — every W++ program must have an int main() function`);
      }
    }
  }

  // TYPE NAME ( params ) { body }
  function parseFunction() {
    consume(); // return type
    const nameTok = consume(); // function/main name
    consume(); // '('

    if (cur() && cur().value !== ')') {
      parseParamList();
    }
    if (!expect(')')) syncTo('{', ';');

    if (cur() && cur().value === ';') {
      addError(cur().line, cur().col,
        `Unexpected ';' after '${nameTok ? nameTok.value : 'function'}(...)' — function definition must be followed by '{'`);
      consume();
      return;
    }

    if (!cur() || cur().value !== '{') {
      addError((nameTok||prev()).line, (nameTok||prev()).col,
        `Expected '{' to begin function body`);
      return;
    }
    parseBlock();
  }

  // TYPE NAME, TYPE NAME, ...
  function parseParamList() {
    parseParam();
    while (!isEOF() && cur().value === ',') {
      consume();
      parseParam();
    }
  }

  function parseParam() {
    if (!isEOF() && DATATYPES.has(cur().value)) {
      const dtTok = consume();
      if (!isEOF() && cur().type === 'IDENTIFIER') {
        consume();
        // allow array-style params: int arr[]
        if (!isEOF() && cur().value === '[') {
          consume();
          if (!isEOF() && cur().value !== ']') {
            addError(cur().line, cur().col, `Expected ']' in parameter array type`);
          } else {
            consume();
          }
        }
      } else if (!isEOF() && cur().value !== ')' && cur().value !== ',') {
        addError(dtTok.line, dtTok.col, `Expected parameter name after '${dtTok.value}'`);
      }
    } else if (!isEOF() && cur().value !== ')') {
      addError(cur().line, cur().col, `Expected a parameter type but found '${cur().value}'`);
      syncTo(',', ')');
    }
  }

  function parseBlock() {
    const openTok = cur();
    if (!openTok || openTok.value !== '{') return;
    consume();

    while (!isEOF() && cur().value === ';') {
      addError(cur().line, cur().col, `Unexpected ';' right after '{'`);
      consume();
    }

    while (!isEOF() && cur().value !== '}') {
      if (cur().value === ';') {
        addError(cur().line, cur().col, `Unexpected extra ';' — empty statement`);
        consume();
        continue;
      }
      const before = pos;
      parseStatement();
      while (!isEOF() && cur().value === ';') {
        addError(cur().line, cur().col, `Extra ';' after statement — only one ';' expected`);
        consume();
      }
      if (pos === before) consume();
    }

    if (isEOF()) {
      addError(openTok.line, openTok.col,
        `Missing '}' — block opened here is never closed`);
    } else {
      consume();
    }
  }

  function parseStatement() {
    const t = cur();
    if (!t) return;

    if (t.value === '{')           { parseBlock();     return; }
    if (t.value === '}')           { return; }
    if (DATATYPES.has(t.value))    { parseVarDecl();   return; }
    if (t.value === 'if')          { parseIf();        return; }
    if (t.value === 'while')       { parseWhile();     return; }
    if (t.value === 'do')          { parseDoWhile();   return; }
    if (t.value === 'for')         { parseFor();       return; }
    if (t.value === 'return')      { parseReturn();    return; }

    if (t.value === 'print' || t.value === 'read') {
      const kwTok = consume();
      // Both forms are valid W++ syntax:
      //   print(expr);   -- parenthesized, function-call style
      //   print expr;    -- bare statement style
      if (!isEOF() && cur().value === '(') {
        consume(); // '('
        if (!isEOF() && cur().value === ')') {
          addError(cur().line, cur().col, `Empty expression inside parentheses`);
        } else {
          parseExpr();
        }
        expect(')');
      } else if (!isEOF() && cur().value !== ';') {
        parseExpr();
      } else {
        addError(kwTok.line, kwTok.col,
          `Missing expression after '${kwTok.value}'`);
      }
      expectSemi();
      return;
    }

    if (t.value === 'break' || t.value === 'continue') {
      consume(); expectSemi(); return;
    }
    if (t.value === 'else') {
      addError(t.line, t.col, `'else' without matching 'if'`);
      consume();
      if (!isEOF()) {
        if (cur().value === '{') parseBlock();
        else parseStatement();
      }
      return;
    }
    parseExprStatement();
  }

  // TYPE name [ '[' size ']' ] [ '=' expr ] ( ',' name ... )* ';'
  function parseVarDecl() {
    const typeTok = consume();

    while (true) {
      const idTok = cur();
      if (!idTok) {
        addError(typeTok.line, typeTok.col,
          `Expected identifier after '${typeTok.value}' but reached end of file`);
        return;
      }
      // An ERROR-category token (e.g. '@', '#', '$' — characters the
      // scanner doesn't recognize as part of any valid W++ token) can
      // never legally start an identifier. Reject it with a clear,
      // specific message instead of treating it as "close enough" to
      // a name and consuming it (which previously let "@price" sneak
      // through silently once the scanner started emitting a token
      // for it at all).
      if (idTok.category === 'ERROR') {
        addError(idTok.line, idTok.col,
          `Invalid variable name: '${idTok.value}' is not a valid character to start an identifier — names must begin with a letter or underscore`);
        syncTo(';', '}', '{');
        if (!isEOF() && cur().value === ';') consume();
        return;
      }
      // Keyword used as variable name: int if = 5;
      if (idTok.category === 'KEYWORD' && !DATATYPES.has(idTok.value)) {
        addError(idTok.line, idTok.col,
          `'${idTok.value}' is a reserved keyword — cannot be used as a variable name`);
        syncTo(';', '}', '{');
        if (!isEOF() && cur().value === ';') consume();
        return;
      }
      if (idTok.type !== 'IDENTIFIER') {
        addError(idTok.line, idTok.col,
          `Expected identifier after '${typeTok.value}', found '${idTok.value}'`);
        syncTo(';', '}', '{');
        if (!isEOF() && cur().value === ';') consume();
        return;
      }
      consume();

      // Invalid name pattern: TWO identifiers back-to-back with no
      // operator between them (e.g. "string first name = ...").
      // This is a variable-naming violation (spaces aren't allowed
      // in a single identifier), not a missing ';' — without this
      // check the parser falls straight through to expectSemi() and
      // reports a confusing "Missing ';'" instead of naming the
      // real problem.
      if (!isEOF() && cur().type === 'IDENTIFIER') {
        addError(idTok.line, idTok.col,
          `Invalid variable name: '${idTok.value} ${cur().value}' — identifiers cannot contain spaces. Did you mean '${idTok.value}${cur().value}' or '${idTok.value}_${cur().value}'?`);
        syncTo(';', '}', '{');
        if (!isEOF() && cur().value === ';') consume();
        return;
      }

      // Invalid name pattern: identifier immediately followed by an
      // operator/symbol that can't legally continue a declaration
      // (e.g. the '-' in "my-var", which the scanner lexes as
      // IDENTIFIER '-' IDENTIFIER). Naming a variable with '-', '@',
      // etc. is not allowed in W++ (identifiers must be letters,
      // digits, and underscores only). Catch this explicitly instead
      // of letting it fall through to a confusing "Missing ';'".
      if (!isEOF() && ['-', '@', '#', '$', '%', '!', '~', '`', '&', '^'].includes(cur().value)) {
        const badTok = cur();
        addError(idTok.line, idTok.col,
          `Invalid variable name: '${idTok.value}' — identifiers can only contain letters, digits, and underscores (cannot use '${badTok.value}')`);
        syncTo(';', '}', '{');
        if (!isEOF() && cur().value === ';') consume();
        return;
      }

      // Array declarator: name [ size ]
      let isArray = false;
      while (!isEOF() && cur().value === '[') {
        isArray = true;
        const brTok = consume();
        if (!isEOF() && cur().value !== ']') {
          parseExpr(); // array size expression (usually an integer literal)
        } else {
          addError(brTok.line, brTok.col, `Missing array size inside '[]'`);
        }
        if (!expect(']')) syncTo(';', ',', '}');
      }

      if (!isEOF() && cur().value === '=') {
        if (isArray) {
          // array initializer: = { 1, 2, 3 }  — accept a brace list or a single expr
          consume();
          if (!isEOF() && cur().value === '{') {
            parseArrayInitList();
          } else if (isEOF() || cur().value === ';' || cur().value === ',') {
            // Missing expression after '=' — the declaration itself
            // recovers cleanly because we're already sitting on the
            // ';' (or ',') that expectSemi()/the comma-loop below
            // will consume normally. No panic-mode skip is needed —
            // setting one here would corrupt the NEXT, unrelated
            // statement instead of this one.
            addError(prev().line, prev().col, `Missing expression after '='`);
          } else {
            parseExpr();
          }
        } else {
          consume();
          if (isEOF() || cur().value === ';' || cur().value === ',') {
            addError(prev().line, prev().col, `Missing expression after '='`);
          } else {
            parseExpr();
          }
        }
      }

      if (!isEOF() && cur().value === ',') {
        consume();
        continue;
      }
      break;
    }
    expectSemi();
  }

  function parseArrayInitList() {
    const openTok = consume(); // '{'
    if (!isEOF() && cur().value === '}') { consume(); return; }
    parseExpr();
    while (!isEOF() && cur().value === ',') {
      consume();
      if (!isEOF() && cur().value === '}') break; // trailing comma tolerant
      parseExpr();
    }
    if (!expect('}')) syncTo(';', ',');
  }

  function parseIf() {
    const ifTok = consume();
    if (isEOF() || cur().value !== '(') {
      addError(ifTok.line, ifTok.col, `Expected '(' after 'if' — condition must be in parentheses e.g. if (x > 5)`);
      // Skip the bare condition so we don't cascade "missing ';'" errors
      syncTo('{', '}', 'if', 'while', 'for', 'return', 'else', 'int', 'float', 'string', 'bool', 'char', 'double');
    } else {
      consume();
      if (isEOF() || cur().value === ')') {
        addError(ifTok.line, ifTok.col, `Empty condition in 'if' statement`);
      } else {
        parseExpr();
      }
      if (!expect(')')) syncTo('{', ';');
    }
    if (!isEOF() && cur().value === '{') parseBlock();
    else if (!isEOF()) parseStatement();

    if (!isEOF() && cur().value === 'else') {
      consume();
      if (!isEOF() && cur().value === 'if')       parseIf();
      else if (!isEOF() && cur().value === '{')   parseBlock();
      else if (!isEOF())                           parseStatement();
    }
  }

  function parseWhile() {
    const wTok = consume();
    if (isEOF() || cur().value !== '(') {
      addError(wTok.line, wTok.col, `Expected '(' after 'while' — condition must be in parentheses e.g. while (i < 10)`);
      // No '(' found — skip the condition tokens up to '{', '}', or next statement
      // so we don't produce cascading false "missing ';'" errors on the condition.
      syncTo('{', '}', 'if', 'while', 'for', 'return', 'int', 'float', 'string', 'bool', 'char', 'double');
    } else {
      consume();
      if (isEOF() || cur().value === ')') {
        addError(wTok.line, wTok.col, `Empty condition in 'while' loop`);
      } else {
        parseExpr();
      }
      if (!expect(')')) syncTo('{', ';');
    }
    if (!isEOF() && cur().value === '{') parseBlock();
    else if (!isEOF() && cur().value !== '}') parseStatement();
  }

  function parseDoWhile() {
    const doTok = consume();
    if (!isEOF() && cur().value === '{') parseBlock();
    else if (!isEOF()) parseStatement();

    if (isEOF() || cur().value !== 'while') {
      addError((prev()||doTok).line, (prev()||doTok).col, `Expected 'while' after 'do' block`);
      return;
    }
    consume();
    if (isEOF() || cur().value !== '(') {
      addError(prev().line, prev().col, `Expected '(' after 'while' in do-while`);
    } else {
      consume();
      parseExpr();
      if (!expect(')')) syncTo(';', '}');
    }
    expectSemi();
  }

  function parseFor() {
    const fTok = consume();
    if (isEOF() || cur().value !== '(') {
      addError(fTok.line, fTok.col, `Expected '(' after 'for'`); return;
    }
    consume();

    if (!isEOF() && cur().value !== ';') {
      if (DATATYPES.has(cur().value)) {
        const dtTok = consume();
        if (!isEOF() && cur().type === 'IDENTIFIER') {
          consume();
          if (!isEOF() && cur().value === '=') { consume(); parseExpr(); }
          while (!isEOF() && cur().value === ',') {
            consume();
            if (!isEOF() && cur().type === 'IDENTIFIER') {
              consume();
              if (!isEOF() && cur().value === '=') { consume(); parseExpr(); }
            }
          }
        } else if (!isEOF() && cur().value !== ';') {
          addError(dtTok.line, dtTok.col,
            `Expected identifier after '${dtTok.value}' in for-init`);
        }
      } else {
        parseExpr();
      }
    }
    const firstSemiOk = expect(';');
    if (!firstSemiOk) {
      // Recovery: if a ',' shows up where ';' was expected, the whole
      // for-header was very likely written in old-style comma-separated
      // form (e.g. "for (i=0, i<10, i++)") instead of W++'s required
      // "for (init; cond; inc)". Rather than re-running the ';' check
      // a second time (which would just fail again on the SAME
      // underlying mistake and report a redundant second error), skip
      // straight through the rest of the header to the closing ')'
      // and stop here with the single error already reported.
      syncTo(')', '{', ';');
      if (!isEOF() && cur().value === ')') consume();
      else if (!isEOF() && cur().value === '{') { /* fall through to body */ }
      if (!isEOF() && cur().value === '{') parseBlock();
      else if (!isEOF()) parseStatement();
      return;
    }
    if (!isEOF() && cur().value !== ';') parseExpr();
    if (!expect(';')) syncTo(';', ')', '}');
    if (!isEOF() && cur().value !== ')') parseExpr();
    if (!expect(')')) syncTo('{', ';');

    if (!isEOF() && cur().value === '{') parseBlock();
    else if (!isEOF()) parseStatement();
  }

  // Tokens that mark the start of a brand-new statement. If 'return'
  // is immediately followed by one of these (with no ';' in between),
  // the ';' was almost certainly omitted — don't try to parse the
  // next statement as part of the return expression (that would
  // desync the whole rest of the block, exactly like the analogous
  // fix in semantic.js's readExprTokens()).
  function looksLikeNewStatementStart(tok) {
    if (!tok) return false;
    if (DATATYPES.has(tok.value)) return true;
    return ['if', 'while', 'for', 'do', 'return', 'break', 'continue',
            'print', 'read', 'else', '{', '}'].includes(tok.value);
  }

  function parseReturn() {
    consume();
    if (!isEOF() && cur().value !== ';' && !looksLikeNewStatementStart(cur())) {
      parseExpr();
    }
    expectSemi();
  }

  function parseExprStatement() {
    parseExpr();
    expectSemi();
  }

  const ASSIGN_OPS = new Set(['=', '+=', '-=', '*=', '/=', '%=']);

  function parseExpr() {
    parseAssignment();
  }

  function parseAssignment() {
    parseTernary();
    while (!isEOF() && ASSIGN_OPS.has(cur().value)) {
      const op = consume();
      if (isEOF() || cur().value === ';' || cur().value === ')' || cur().value === '}') {
        addError(op.line, op.col, `Missing expression after '${op.value}'`); return;
      }
      parseTernary();
    }
  }

  function parseTernary() {
    parseLogical();
    if (!isEOF() && cur().value === '?') {
      consume();
      parseExpr();
      if (!expect(':')) syncTo(';', ')');
      parseExpr();
    }
  }

  function parseLogical() {
    parseEquality();
    while (!isEOF() && (cur().value === '&&' || cur().value === '||')) {
      const op = consume();
      if (isEOF() || cur().value === ';' || cur().value === ')') {
        addError(op.line, op.col, `Missing operand after '${op.value}'`); return;
      }
      parseEquality();
    }
  }

  function parseEquality() {
    parseRelational();
    while (!isEOF() && (cur().value === '==' || cur().value === '!=')) {
      const op = consume();
      if (isEOF() || cur().value === ';' || cur().value === ')') {
        addError(op.line, op.col, `Missing operand after '${op.value}'`); return;
      }
      parseRelational();
    }
  }

  function parseRelational() {
    parseAdditive();
    while (!isEOF() && ['<', '>', '<=', '>='].includes(cur().value)) {
      if (cur().value === '<' && peek() && peek().value === '<') break;
      if (cur().value === '>' && peek() && peek().value === '>') break;
      const op = consume();
      if (isEOF() || cur().value === ';' || cur().value === ')') {
        addError(op.line, op.col, `Missing operand after '${op.value}'`); return;
      }
      parseAdditive();
    }
  }

  function parseAdditive() {
    parseMultiplicative();
    while (!isEOF() && (cur().value === '+' || cur().value === '-')) {
      const op = consume();
      if (isEOF() || [';', ')', '}', ','].includes(cur().value)) {
        addError(op.line, op.col, `Missing operand after '${op.value}'`); return;
      }
      parseMultiplicative();
    }
  }

  function parseMultiplicative() {
    parseUnary();
    while (!isEOF() && ['*', '/', '%'].includes(cur().value)) {
      const op = consume();
      if (isEOF() || [';', ')', '}', ','].includes(cur().value)) {
        addError(op.line, op.col, `Missing operand after '${op.value}'`); return;
      }
      parseUnary();
    }
  }

  function parseUnary() {
    const t = cur();
    if (!t) return;
    if (t.value === '!' || t.value === '-' || t.value === '+') {
      const op = consume();
      if (isEOF() || [';', ')'].includes(cur().value)) {
        addError(op.line, op.col, `Missing operand after '${op.value}'`); return;
      }
      parseUnary(); return;
    }
    if (t.value === '++' || t.value === '--') { consume(); parseUnary(); return; }
    parsePostfix();
  }

  function parsePostfix() {
    parsePrimary();
    while (!isEOF()) {
      const t = cur();
      if (t.value === '++' || t.value === '--') { consume(); }
      else if (t.value === '[') {
        const br = consume();
        if (!isEOF() && cur().value === ']') {
          addError(br.line, br.col, `Empty array subscript '[]'`);
        } else { parseExpr(); }
        expect(']');
      } else if (t.value === '(') {
        consume(); parseArgList(); expect(')');
      } else break;
    }
  }

  function parseArgList() {
    if (isEOF() || cur().value === ')') return;
    parseExpr();
    while (!isEOF() && cur().value === ',') {
      consume();
      if (isEOF() || cur().value === ')') {
        addError(prev().line, prev().col, `Trailing ',' in argument list`); break;
      }
      parseExpr();
    }
  }

  function parsePrimary() {
    const t = cur();
    if (!t) return;

    if (BUILTIN_IDS.has(t.value)) { consume(); return; }

    if (t.category === 'LITERAL' || t.value === 'true' || t.value === 'false') { consume(); return; }
    if (t.type === 'IDENTIFIER') {
      const idTok = consume();
      // Hyphenated identifier: my-var → lexer splits as [my][-][var]
      // If '-' immediately follows at adjacent column (no space), it's a
      // lexical error — NOT subtraction.
      if (!isEOF() && cur().value === '-' && peek() && peek().type === 'IDENTIFIER') {
        const hyphen = cur();
        if (hyphen.line === idTok.line && hyphen.col === idTok.col + idTok.value.length) {
          const restTok = peek();
          const bad  = idTok.value + '-' + (restTok ? restTok.value : '');
          const good = idTok.value + '_' + (restTok ? restTok.value : '');
          addError(idTok.line, idTok.col,
            `Invalid identifier '${bad}' — hyphens not allowed; use underscore (e.g. '${good}')`);
          consume(); // consume '-'
          consume(); // consume trailing word
        }
      }
      return;
    }
    if (t.value === '(') {
      const openParen = consume();
      if (isEOF() || cur().value === ')') {
        addError(openParen.line, openParen.col, `Empty expression inside parentheses`);
        if (!isEOF() && cur().value === ')') consume();
        return;
      }
      parseExpr();
      if (!expect(')')) { syncTo(')', ';', '}'); if (!isEOF() && cur().value === ')') consume(); }
      return;
    }
    if (t.category === 'ERROR') {
      // Check if it's an unterminated string/char or a bad character
      const isUntermStr = t.value && (t.value[0] === '"' || t.value[0] === "'");
      if (isUntermStr) {
        const quote = t.value[0] === '"' ? '"' : "'";
        addError(t.line, t.col,
          `Unterminated string literal — missing closing ${quote} at end of string`);
      } else {
        addError(t.line, t.col,
          `Lexical error: invalid character '${t.value}' — not a valid W++ symbol`);
      }
      lastConsumedError = true; // suppress cascading "missing ;" after this
      consume();
      return;
    }
    if (DATATYPES.has(t.value)) {
      // A type keyword showing up inside an expression almost always
      // means a declaration was written somewhere it isn't allowed
      // (e.g. "if (int x = 0)" — W++ doesn't support declaring a
      // variable inside a condition). Report ONE clear error and
      // skip the whole "type name [= expr]" pattern as a unit, up to
      // the point where the surrounding construct expects to resume
      // (',', ')', ';', '}'). Without this, the leftover identifier,
      // '=', and value would each trigger their own unrelated error.
      addError(t.line, t.col,
        `Unexpected type '${t.value}' inside an expression — variable declarations are not allowed here (e.g. inside 'if'/'while' conditions)`);
      consume(); // the type keyword
      if (!isEOF() && cur().type === 'IDENTIFIER') consume(); // the name
      if (!isEOF() && cur().value === '=') {
        consume();
        while (!isEOF() && ![',', ')', ';', '}'].includes(cur().value)) consume();
      }
      return;
    }
    if (t.category === 'KEYWORD' && !['true', 'false', 'null'].includes(t.value)) {
      addError(t.line, t.col,
        `Unexpected keyword '${t.value}' in expression — did you forget an identifier?`);
      consume(); return;
    }
    if (![';', '}', '{', ')', ',', ']'].includes(t.value)) {
      addError(t.line, t.col, `Unexpected '${t.value}' in expression`);
      consume();
      // Recovery: a stray/invalid token (e.g. a misplaced operator
      // like the '*' in "5 + * 3") was just reported and skipped.
      // If there's a legitimate operand sitting right after it,
      // consume that too so the rest of the expression-parsing chain
      // doesn't see it as "left over" and misreport a second,
      // unrelated error (like a phantom "Missing ';'").
      if (!isEOF() &&
          ![';', '}', '{', ')', ',', ']'].includes(cur().value) &&
          !['+', '-', '*', '/', '%', '<', '>', '<=', '>=', '==', '!=',
            '&&', '||', '=', '?', ':'].includes(cur().value)) {
        parsePrimary();
      }
    }
  }

  parseProgram();
  return errors.sort((a, b) => a.line - b.line || a.col - b.col);
}

// ================================================================
// 2.  AST BUILDER
//     Mirrors the syntax grammar above (multiple functions, arrays).
// ================================================================

function buildASTHtml(source, tokens) {
  const toks = tokens.filter(t => t.category !== 'COMMENT');
  let pos = 0;
  let lastConsumedError = false; // set true when ERROR token consumed in parsePrimary

  function cur()     { return toks[pos]   || null; }
  function peek(n=1) { return toks[pos+n] || null; }
  function consume() { return toks[pos++] || null; }
  function isEOF()   { return pos >= toks.length; }

  function nodeHtml(type, value, children, extraClass) {
    const childHtml = children && children.length
      ? `<div class="ast-children">${children.join('')}</div>` : '';
    const tog = children && children.length ? `<span class="ast-tog">▾</span>` : '';
    const val = value ? ` <span class="ast-v">${escapeHtml(value)}</span>` : '';
    return `<div class="ast-node">
      <span class="ast-lbl" onclick="toggleAST(this)">${tog}<span class="ast-t ${extraClass||''}">${escapeHtml(type)}</span>${val}</span>
      ${childHtml}
    </div>`;
  }

  function leafHtml(label, value) {
    return `<div class="ast-node ast-leaf">
      <span class="ast-t">${escapeHtml(label)}</span>
      <span class="ast-v">${escapeHtml(String(value))}</span>
    </div>`;
  }

  function looksLikeFunctionHeader() {
    if (!cur() || !DATATYPES.has(cur().value)) return false;
    const nameTok = peek();
    if (!nameTok) return false;
    const isNameOk = nameTok.type === 'IDENTIFIER' || nameTok.value === 'main';
    return isNameOk && peek(2) && peek(2).value === '(';
  }

  function parseProgAST() {
    const children = [];
    while (!isEOF()) {
      if (looksLikeFunctionHeader()) { children.push(parseFunctionAST()); continue; }
      consume();
    }
    return nodeHtml('Program', '', children);
  }

  function parseFunctionAST() {
    const retType = consume().value;
    const name = consume().value;
    let params = '';
    if (!isEOF() && cur().value === '(') {
      consume();
      while (!isEOF() && cur().value !== ')') { params += cur().value + ' '; consume(); }
      if (!isEOF()) consume();
    }
    const children = [];
    if (params.trim()) children.push(leafHtml('params', params.trim()));
    if (!isEOF() && cur().value === '{') children.push(parseBlockAST());
    return nodeHtml('FunctionDecl', `${retType} ${name}(${params.trim()})`, children);
  }

  function parseBlockAST() {
    const children = [];
    if (!isEOF()) consume();
    while (!isEOF() && cur().value !== '}') {
      const before = pos;
      children.push(parseStmtAST());
      if (pos === before) { consume(); break; }
    }
    if (!isEOF()) consume();
    return nodeHtml('Block', '', children);
  }

  function parseStmtAST() {
    const t = cur();
    if (!t) return '';
    if (t.value === '{') return parseBlockAST();
    if (DATATYPES.has(t.value)) return parseVarDeclAST();
    if (t.value === 'if')    return parseIfAST();
    if (t.value === 'while') return parseWhileAST();
    if (t.value === 'for')   return parseForAST();
    if (t.value === 'do')    return parseDoWhileAST();
    if (t.value === 'return') {
      consume();
      let expr = '';
      while (!isEOF() && cur().value !== ';') { expr += cur().value + ' '; consume(); }
      if (!isEOF()) consume();
      return nodeHtml('ReturnStmt', expr.trim(), []);
    }
    if (t.value === 'print' || t.value === 'read') {
      const kw = consume().value;
      let expr = '';
      while (!isEOF() && cur().value !== ';') { expr += cur().value + ' '; consume(); }
      if (!isEOF()) consume();
      return nodeHtml(kw === 'print' ? 'PrintStmt' : 'ReadStmt', expr.trim(), []);
    }
    let val = '';
    while (!isEOF() && cur().value !== ';' && cur().value !== '}') { val += cur().value + ' '; consume(); }
    if (!isEOF() && cur().value === ';') consume();
    return nodeHtml('ExprStmt', val.trim(), []);
  }

  function parseVarDeclAST() {
    const type = consume().value;
    let name = '';
    if (!isEOF() && cur().type === 'IDENTIFIER') name = consume().value;
    let arrSize = '';
    if (!isEOF() && cur().value === '[') {
      consume();
      while (!isEOF() && cur().value !== ']') { arrSize += cur().value; consume(); }
      if (!isEOF()) consume();
    }
    let init = '';
    if (!isEOF() && cur().value === '=') {
      consume();
      let depth = 0;
      while (!isEOF() && !(depth === 0 && (cur().value === ';' || cur().value === ','))) {
        if (cur().value === '{') depth++;
        if (cur().value === '}') depth--;
        init += cur().value; consume();
      }
    }
    while (!isEOF() && cur().value === ',') { while (!isEOF() && cur().value !== ';') consume(); }
    if (!isEOF() && cur().value === ';') consume();
    const children = [leafHtml('type', type), leafHtml('name', name)];
    if (arrSize) children.push(leafHtml('arraySize', arrSize));
    if (init) children.push(leafHtml('init', init));
    return nodeHtml('VarDecl', arrSize ? `${type} ${name}[${arrSize}]` : `${type} ${name}`, children);
  }

  function parseIfAST() {
    consume();
    let cond = '';
    if (!isEOF() && cur().value === '(') {
      consume();
      while (!isEOF() && cur().value !== ')' && cur().value !== '{') { cond += cur().value; consume(); }
      if (!isEOF() && cur().value === ')') consume();
    }
    const children = [leafHtml('condition', cond)];
    if (!isEOF() && cur().value === '{') children.push(nodeHtml('then', '', [parseBlockAST()]));
    else { const before=pos; children.push(parseStmtAST()); if(pos===before) consume(); }
    if (!isEOF() && cur().value === 'else') {
      consume();
      if (!isEOF() && cur().value === 'if')      children.push(nodeHtml('else', '', [parseIfAST()]));
      else if (!isEOF() && cur().value === '{')  children.push(nodeHtml('else', '', [parseBlockAST()]));
      else { const before=pos; children.push(nodeHtml('else','',[parseStmtAST()])); if(pos===before)consume(); }
    }
    return nodeHtml('IfStmt', `cond: ${cond}`, children);
  }

  function parseWhileAST() {
    consume();
    let cond = '';
    if (!isEOF() && cur().value === '(') {
      consume();
      while (!isEOF() && cur().value !== ')') { cond += cur().value; consume(); }
      if (!isEOF()) consume();
    }
    const children = [leafHtml('condition', cond)];
    if (!isEOF() && cur().value === '{') children.push(parseBlockAST());
    else { const before=pos; children.push(parseStmtAST()); if(pos===before) consume(); }
    return nodeHtml('WhileStmt', `cond: ${cond}`, children);
  }

  function parseForAST() {
    consume();
    let header = '';
    if (!isEOF() && cur().value === '(') {
      consume();
      let depth = 1;
      while (!isEOF() && depth > 0) {
        if (cur().value === '(') depth++;
        else if (cur().value === ')') { depth--; if(depth===0){consume();break;} }
        header += cur().value; consume();
      }
    }
    const children = [leafHtml('header', header)];
    if (!isEOF() && cur().value === '{') children.push(parseBlockAST());
    else { const before=pos; children.push(parseStmtAST()); if(pos===before) consume(); }
    return nodeHtml('ForStmt', header, children);
  }

  function parseDoWhileAST() {
    consume();
    const children = [];
    if (!isEOF() && cur().value === '{') children.push(parseBlockAST());
    let cond = '';
    if (!isEOF() && cur().value === 'while') {
      consume();
      if (!isEOF() && cur().value === '(') {
        consume();
        while (!isEOF() && cur().value !== ')') { cond += cur().value; consume(); }
        if (!isEOF()) consume();
      }
    }
    if (!isEOF() && cur().value === ';') consume();
    children.push(leafHtml('condition', cond));
    return nodeHtml('DoWhileStmt', `cond: ${cond}`, children);
  }

  return parseProgAST();
}

// ================================================================
// 3.  PARSER + SEMANTIC RESULT RENDERER
//     (Calls detectErrors() from this file and detectSemanticErrors()
//      from semantic.js — both must be loaded on the page.)
// ================================================================

function parseAndAnalyze() {
  const src    = document.getElementById('parserInput').value;
  const lines  = src.split('\n');
  const tokens = tokenize(src);
  const syntaxErrors   = detectErrors(src, tokens);
  const semanticErrors = detectSemanticErrors(src, tokens);

  const errors = syntaxErrors.concat(semanticErrors)
    .sort((a, b) => a.line - b.line || a.col - b.col);

  const errorLineSet = new Set(errors.map(e => e.line));
  document.getElementById('parserLineNums').innerHTML =
    lines.map((_, i) =>
      `<span class="${errorLineSet.has(i+1) ? 'err-ln' : ''}">${i+1}</span>`
    ).join('');

  const errContent = document.getElementById('errContent');
  const errEmpty   = document.getElementById('errEmpty');
  errEmpty.style.display   = 'none';
  errContent.style.display = 'block';

  if (errors.length === 0) {
    errContent.innerHTML = `
      <div class="no-errors-box">
        <div class="no-errors-icon">✓</div>
        <div class="no-errors-title">Syntax &amp; Semantics OK</div>
        <div class="no-errors-sub" style="font-size:0.72rem;color:var(--text-muted);margin-top:0.3rem">
          No errors detected — ${tokens.filter(t => t.category !== 'COMMENT').length} tokens parsed
        </div>
      </div>`;
  } else {
    const synErrs = syntaxErrors.sort((a,b) => a.line - b.line || a.col - b.col);
    const semErrs = semanticErrors.sort((a,b) => a.line - b.line || a.col - b.col);

    function renderErrList(list, startIdx) {
      return list.map((e, idx) => `
        <div class="diag-item" onclick="jumpToLine(${e.line})">
          <div class="diag-icon">✗</div>
          <div class="diag-body" style="flex:1;min-width:0">
            <div class="diag-msg">[E${String(startIdx+idx+1).padStart(3,'0')}] ${escapeHtml(e.msg)}</div>
            <div class="diag-loc">
              <span class="diag-loc-badge">Line ${e.line}</span>
              <span class="diag-loc-badge">Col ${e.col}</span>
            </div>
            <div class="diag-snippet">${escapeHtml(e.snippet || lines[e.line-1] || '')}
<span class="diag-pointer">${' '.repeat(Math.max(0,(e.col||1)-1))}^</span></div>
          </div>
        </div>`).join('');
    }

    let html = `
      <div style="padding:0.5rem 0.75rem;font-size:0.65rem;color:var(--text-muted);border-bottom:1px solid var(--border);
                  display:flex;justify-content:space-between;align-items:center;">
        <span style="color:var(--err-text);font-weight:700">${errors.length} Error(s) Found</span>
        <span>Click an error to jump to that line</span>
      </div>
      <div class="diag-list">`;

    if (synErrs.length > 0) {
      html += `<div style="padding:0.35rem 0.75rem;font-size:0.62rem;font-weight:700;
                color:var(--accent5);background:rgba(255,160,50,0.07);
                border-bottom:1px solid var(--border);letter-spacing:0.04em;">
                ⚠ SYNTAX ERRORS (${synErrs.length})</div>`;
      html += renderErrList(synErrs, 0);
    }

    if (semErrs.length > 0) {
      html += `<div style="padding:0.35rem 0.75rem;font-size:0.62rem;font-weight:700;
                color:#e06c75;background:rgba(224,108,117,0.07);
                border-bottom:1px solid var(--border);border-top:1px solid var(--border);
                letter-spacing:0.04em;">
                🔴 SEMANTIC ERRORS (${semErrs.length})</div>`;
      html += renderErrList(semErrs, synErrs.length);
    }

    html += `</div>`;
    errContent.innerHTML = html;
  }

  // AST TAB
  const astContent = document.getElementById('astContent');
  const astEmpty   = document.getElementById('astEmpty');
  astEmpty.style.display   = 'none';
  astContent.style.display = 'block';

  if (errors.length === 0) {
    astContent.innerHTML = buildASTHtml(src, tokens);
  } else {
    astContent.innerHTML = `
      <div style="padding:0.5rem 0.75rem;font-size:0.65rem;color:var(--accent5);border-bottom:1px solid var(--border)">
        ⚠ AST may be incomplete due to ${errors.length} error(s)
      </div>
      ${buildASTHtml(src, tokens)}`;
  }

  // TOKENS TAB
  const tokContent = document.getElementById('tokContent');
  const tokEmpty   = document.getElementById('tokEmpty');
  tokEmpty.style.display   = 'none';
  tokContent.style.display = 'block';

  const filtered = tokens.filter(t => t.category !== 'COMMENT');
  tokContent.innerHTML = `
    <table class="data-table">
      <thead>
        <tr><th>#</th><th>Value</th><th>Type</th><th>Category</th><th>Line</th><th>Col</th></tr>
      </thead>
      <tbody>
        ${filtered.slice(0, 100).map((t, i) => `
          <tr>
            <td class="center" style="color:var(--text-dim)">${i+1}</td>
            <td><code>${escapeHtml(t.value)}</code></td>
            <td><span class="badge badge-${t.category.toLowerCase()}">${t.type}</span></td>
            <td style="font-size:0.65rem;color:var(--text-muted)">${t.category}</td>
            <td class="center">${t.line}</td>
            <td class="center">${t.col}</td>
          </tr>`).join('')}
      </tbody>
    </table>
    <p style="margin-top:10px;font-size:0.72rem;color:var(--text-muted)">
      <strong>${filtered.length}</strong> tokens (excluding comments)
      ${filtered.length > 100 ? ' · showing first 100' : ''}
    </p>`;

  // STATUS BAR
  const status = document.getElementById('parserStatus');
  if (errors.length === 0) {
    status.innerHTML = `<span class="ok">✓ Parse successful — no errors</span>
      <span class="dot">·</span><span>${filtered.length} tokens</span>
      <span class="dot">·</span><span>${lines.length} lines</span>`;
  } else {
    const synCount = syntaxErrors.length;
    const semCount = semanticErrors.length;
    status.innerHTML = `<span class="err">✗ ${errors.length} error(s)</span>
      <span class="dot">·</span>
      <span style="color:var(--accent5)">${synCount} syntax</span>
      <span class="dot">·</span>
      <span style="color:#e06c75">${semCount} semantic</span>
      <span class="dot">·</span><span>${filtered.length} tokens</span>
      <span class="dot">·</span><span>${lines.length} lines</span>`;
  }
}

// ================================================================
// 4.  UTILITY
// ================================================================

function toggleAST(el) {
  const children = el.parentElement.querySelector('.ast-children');
  if (!children) return;
  const tog = el.querySelector('.ast-tog');
  const collapsed = children.classList.toggle('col');
  if (tog) tog.textContent = collapsed ? '▸' : '▾';
}

function jumpToLine(lineNum) {
  const ta    = document.getElementById('parserInput');
  const lines = ta.value.split('\n');
  let pos = 0;
  for (let i = 0; i < lineNum - 1 && i < lines.length; i++) pos += lines[i].length + 1;
  ta.focus();
  ta.setSelectionRange(pos, pos + (lines[lineNum-1]||'').length);
  ta.scrollTop = (lineNum - 1) * 20;
}

function clearParser() {
  document.getElementById('parserInput').value = '';
  const paneHeader = document.querySelector('.pane-header');
  if (paneHeader) paneHeader.innerHTML = `<b>SOURCE.wpp</b> <span>W++ code editor</span>`;
  document.getElementById('errEmpty').style.display   = 'block';
  document.getElementById('errContent').style.display = 'none';
  document.getElementById('astEmpty').style.display   = 'block';
  document.getElementById('astContent').style.display = 'none';
  document.getElementById('tokEmpty').style.display   = 'block';
  document.getElementById('tokContent').style.display = 'none';
  updateLineNumbers();
  document.getElementById('parserStatus').innerHTML = '<span>Ready</span>';
}

function updateLineNumbers() {
  const lines = document.getElementById('parserInput').value.split('\n');
  document.getElementById('parserLineNums').innerHTML =
    lines.map((_, i) => `<span>${i+1}</span>`).join('');
}

function initScrollSync() {
  const textarea    = document.getElementById('parserInput');
  const lineNumbers = document.getElementById('parserLineNums');
  if (textarea && lineNumbers) {
    textarea.addEventListener('scroll', function () {
      lineNumbers.scrollTop = this.scrollTop;
    });
  }
}

// ================================================================
// 5.  EVENT LISTENERS  &  INIT
// ================================================================

document.getElementById('parserHomeBtn').onclick   = () => showPage('homePage');
document.getElementById('parseBtn').onclick        = parseAndAnalyze;
document.getElementById('clearParserBtn').onclick  = clearParser;

const parserFileInput = document.getElementById('parserFileInput');
const parserUploadBtn = document.getElementById('parserUploadBtn');
parserUploadBtn.onclick = () => parserFileInput.click();

parserFileInput.onchange = (e) => {
  const file = e.target.files[0];
  if (!file) return;
  if (!file.name.toLowerCase().endsWith('.wpp')) {
    alert('Only .wpp files are accepted.');
    parserFileInput.value = '';
    return;
  }
  const reader = new FileReader();
  reader.onload = (ev) => {
    document.getElementById('parserInput').value = ev.target.result;
    const paneHeader = document.querySelector('.pane-header');
    if (paneHeader) paneHeader.innerHTML = `<b>${escapeHtml(file.name)}</b> <span>W++ code editor</span>`;
    updateLineNumbers();
    parseAndAnalyze();
    parserFileInput.value = '';
  };
  reader.readAsText(file);
};

document.getElementById('sampleValidBtn').onclick = () => {
  document.getElementById('parserInput').value = SAMPLES.valid;
  updateLineNumbers();
  parseAndAnalyze();
};

const sampleErrorBtn = document.getElementById('sampleErrorBtn');
if (sampleErrorBtn) {
  sampleErrorBtn.onclick = () => {
    document.getElementById('parserInput').value = SAMPLES.error || `int sum(int a, int b)
{
    return a + b;
}
int main() {
    int x = 10;
    float y = 5.5;
    int x = 20;          // Semantic Error: Redeclaration of x
    z = 30;              // Semantic Error: Undeclared variable
    int a = "Hello";     // Semantic Error: Type mismatch
    if (x > y {          // Syntax Error: Missing )
        print x;
    }                    // Correct block
    int b = ;            // Syntax Error: Missing expression
    float c = x + "abc"; // Semantic Error: Invalid operation
    int arr[5];
    arr[10] = 100;
    int result;
    result = sum(5);     // Semantic Error: wrong arg count
    return 0;
}`;
    updateLineNumbers();
    parseAndAnalyze();
  };
}

document.querySelectorAll('.ptab').forEach(tab => {
  tab.onclick = function () {
    document.querySelectorAll('.ptab').forEach(t => t.classList.remove('active'));
    document.querySelectorAll('.ptab-content').forEach(c => c.classList.remove('active'));
    this.classList.add('active');
    document.getElementById(`ptab-${this.dataset.tab}`).classList.add('active');
  };
});

document.getElementById('parserInput').addEventListener('keydown', e => {
  if (e.ctrlKey && e.key === 'Enter') { e.preventDefault(); parseAndAnalyze(); }
});

window.toggleAST  = toggleAST;
window.jumpToLine = jumpToLine;

updateLineNumbers();
document.getElementById('parserInput').addEventListener('input', updateLineNumbers);
setTimeout(initScrollSync, 100);