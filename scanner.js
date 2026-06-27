/* ================================================================
   W++ COMPILER  —  scanner.js
   Lexical Scanner  (Tokenizer + Analysis + Renderer)
   ================================================================ */

'use strict';

// ================================================================
// 1.  KEYWORDS  &  TOKEN DEFINITIONS
// ================================================================

const KEYWORDS = new Set([
  'int','float','double','char','string','bool','void',
  'long','short','unsigned','signed',
  'for','while','do',
  'if','else','return','break','continue','switch','case','default',
  'print','read','true','false','null','main'
]);

const DATATYPES = new Set([
  'int','float','double','char','string','bool','void','long','short','unsigned','signed'
]);

// ================================================================
// 2.  LEXER  (tokenizer)
// ================================================================

function tokenize(source) {
  const tokens = [];
  let i = 0, line = 1, col = 1;

  function startTok() { return { line, col }; }
  function push(tok)  { tokens.push(tok); }

  while (i < source.length) {
    const ch = source[i];

    if (ch === '\r') { i++; continue; }
    if (ch === '\n') { line++; col = 1; i++; continue; }
    if (ch === ' ' || ch === '\t') { col++; i++; continue; }

    const pos = startTok();

    // Single-line comment
    if (ch === '/' && source[i+1] === '/') {
      let val = '';
      while (i < source.length && source[i] !== '\n') { val += source[i++]; }
      push({ type:'COMMENT', category:'COMMENT', value: val, line: pos.line, col: pos.col });
      continue;
    }

    // Multi-line comment
    if (ch === '/' && source[i+1] === '*') {
      let val = '/*'; i += 2; col += 2;
      let closed = false;
      while (i < source.length) {
        if (source[i] === '*' && source[i+1] === '/') {
          val += '*/'; i += 2; col += 2; closed = true; break;
        }
        if (source[i] === '\n') { line++; col = 1; } else { col++; }
        val += source[i++];
      }
      if (closed) {
        push({ type:'COMMENT', category:'COMMENT', value: val, line: pos.line, col: pos.col });
      }
      continue;
    }

    // String literal
    if (ch === '"') {
      let val = '"'; i++; col++;
      let closed = false;
      while (i < source.length) {
        if (source[i] === '\\') {
          // escape sequence — consume both chars (even at end of line)
          const esc = source[i+1] || '';
          val += source[i] + esc;
          if (source[i+1] === '\n') { line++; col = 1; i += 2; }
          else { i += 2; col += 2; }
        } else if (source[i] === '"') {
          val += '"'; i++; col++; closed = true; break;
        } else if (source[i] === '\n') {
          // newline without closing quote = unterminated
          break;
        } else {
          val += source[i++]; col++;
        }
      }
      if (closed) {
        push({ type:'STRING', category:'LITERAL', value: val, line: pos.line, col: pos.col });
      } else {
        // Unterminated string literal — emit a clear lexical error token
        push({ type:'LEXICAL_ERROR', category:'ERROR', value: val,
               line: pos.line, col: pos.col,
               msg: `Unterminated string literal — missing closing '"'` });
      }
      continue;
    }

    // Char literal / single-quoted string
    if (ch === "'") {
      let val = "'"; i++; col++;
      let closed = false;
      if (i < source.length && source[i] === '\\') {
        // escape sequence
        const esc = source[i+1] || '';
        val += '\\' + esc; i += 2; col += 2;
      } else {
        // consume all chars until closing ' or newline
        while (i < source.length && source[i] !== "'" && source[i] !== '\n') {
          val += source[i++]; col++;
        }
      }
      if (i < source.length && source[i] === "'") {
        val += "'"; i++; col++; closed = true;
        // single char (3 chars total like 'A') -> CHAR, else treat as string-like literal
        const inner = val.slice(1, -1);
        if (inner.length === 1 || (inner.length === 2 && inner[0] === '\\')) {
          push({ type:'CHAR', category:'LITERAL', value: val, line: pos.line, col: pos.col });
        } else {
          push({ type:'STRING', category:'LITERAL', value: val, line: pos.line, col: pos.col });
        }
      }
      if (!closed) {
        // Unterminated single-quoted literal — emit lexical error
        push({ type:'LEXICAL_ERROR', category:'ERROR', value: val,
               line: pos.line, col: pos.col,
               msg: `Unterminated string literal — missing closing "'"` });
      }
      continue;
    }

    // Number literal
    if (/[0-9]/.test(ch)) {
      let val = '';
      while (i < source.length && /[0-9]/.test(source[i])) { val += source[i++]; col++; }
      if (source[i] === '.' && /[0-9]/.test(source[i+1])) {
        val += '.'; i++; col++;
        while (i < source.length && /[0-9]/.test(source[i])) { val += source[i++]; col++; }
        push({ type:'LITERAL_FLOAT', category:'LITERAL', value: val, line: pos.line, col: pos.col });
      } else {
        if (/[a-zA-Z_]/.test(source[i])) {
          // invalid identifier starting with digit (e.g. 2num, 3price)
          while (i < source.length && /[a-zA-Z0-9_]/.test(source[i])) { val += source[i++]; col++; }
          push({ type:'INVALID_IDENTIFIER', category:'ERROR', value: val, line: pos.line, col: pos.col,
                 msg:'Identifier cannot start with a digit' });
        } else {
          push({ type:'LITERAL_INTEGER', category:'LITERAL', value: val, line: pos.line, col: pos.col });
        }
      }
      continue;
    }

    // Identifier / Keyword
    if (/[a-zA-Z_]/.test(ch)) {
      let val = '';
      while (i < source.length && /[a-zA-Z0-9_]/.test(source[i])) { val += source[i++]; col++; }
      if (KEYWORDS.has(val)) {
        push({ type:'KEYWORD_' + val.toUpperCase(), category:'KEYWORD', value: val, line: pos.line, col: pos.col });
      } else {
        push({ type:'IDENTIFIER', category:'IDENTIFIER', value: val, line: pos.line, col: pos.col });
      }
      continue;
    }

    // Two-character operators
    const two = source.substring(i, i+2);
    const twoMap = {
      '++':'OPERATOR_INC','--':'OPERATOR_DEC','<=':'OPERATOR_LE','>=':'OPERATOR_GE',
      '==':'OPERATOR_EQ','!=':'OPERATOR_NE','&&':'OPERATOR_AND','||':'OPERATOR_OR',
      '+=':'OPERATOR_ADDASSIGN','-=':'OPERATOR_SUBASSIGN','*=':'OPERATOR_MULASSIGN',
      '/=':'OPERATOR_DIVASSIGN','%=':'OPERATOR_MODASSIGN','->':'OPERATOR_ARROW'
    };
    if (twoMap[two]) {
      push({ type:twoMap[two], category:'OPERATOR', value:two, line: pos.line, col: pos.col });
      i += 2; col += 2; continue;
    }

    // Single-character operators
    const oneMap = {
      '=':'OPERATOR_ASSIGN','+':'OPERATOR_PLUS','-':'OPERATOR_MINUS',
      '*':'OPERATOR_MULT','/':'OPERATOR_DIV','%':'OPERATOR_MOD',
      '<':'OPERATOR_LT','>':'OPERATOR_GT','!':'OPERATOR_NOT',
      '&':'OPERATOR_BITAND','|':'OPERATOR_BITOR','^':'OPERATOR_BITXOR',
      '~':'OPERATOR_BITNOT'
    };
    if (oneMap[ch]) {
      push({ type:oneMap[ch], category:'OPERATOR', value:ch, line: pos.line, col: pos.col });
      i++; col++; continue;
    }

    // Separators
    const sepMap = {
      ';':'SEPARATOR_SEMICOLON',',':'SEPARATOR_COMMA',
      '(':'SEPARATOR_LPAREN',')':'SEPARATOR_RPAREN',
      '{':'SEPARATOR_LBRACE','}':'SEPARATOR_RBRACE',
      '[':'SEPARATOR_LBRACKET',']':'SEPARATOR_RBRACKET',
      '.':'SEPARATOR_DOT',':':'SEPARATOR_COLON','?':'SEPARATOR_QUESTION'
    };
    if (sepMap[ch]) {
      push({ type:sepMap[ch], category:'SEPARATOR', value:ch, line: pos.line, col: pos.col });
      i++; col++; continue;
    }

    // Unknown / invalid character — emit ERROR token so parser
    // reports a clear lexical error instead of cascading 'missing ;' errors.
    push({
      type: 'LEXICAL_ERROR',
      category: 'ERROR',
      value: ch,
      line: pos.line,
      col: pos.col,
      msg: 'Invalid character — not a valid W++ symbol'
    });
    i++; col++;
  }

  return tokens;
}

// ================================================================
// 3.  SCANNER ANALYSIS ENGINE
// ================================================================

function analyzeTokens(tokens, sourceLines) {
  // Countable = everything except whitespace and comments
  const countable = tokens.filter(t => t.category !== 'WHITESPACE' && t.category !== 'COMMENT');
  const totalTokens = countable.length;

  // Token type map
  const typeMap = {};
  for (const tok of countable) {
    if (!typeMap[tok.type]) typeMap[tok.type] = { type: tok.type, category: tok.category, lines: new Set(), count: 0 };
    typeMap[tok.type].count++;
    typeMap[tok.type].lines.add(tok.line);
  }

  // Line token count
  const lineTokenCount = {};
  for (const tok of countable) {
    lineTokenCount[tok.line] = (lineTokenCount[tok.line] || 0) + 1;
  }

  // Identifier map
  const identMap = {};
  for (const tok of tokens.filter(t => t.type === 'IDENTIFIER')) {
    if (!identMap[tok.value]) identMap[tok.value] = { lines: new Set(), count: 0 };
    identMap[tok.value].count++;
    identMap[tok.value].lines.add(tok.line);
  }

  // Literal map
  const litMap = {};
  for (const tok of tokens.filter(t => t.category === 'LITERAL')) {
    const key = tok.value + '___' + tok.type;
    if (!litMap[key]) litMap[key] = { value: tok.value, type: tok.type, lines: new Set(), count: 0 };
    litMap[key].count++;
    litMap[key].lines.add(tok.line);
  }

  // Category map
  const catMap = {};
  for (const tok of tokens) {
    if (tok.category !== 'WHITESPACE') catMap[tok.category] = (catMap[tok.category] || 0) + 1;
  }

  const typeSummary = Object.values(typeMap).sort((a, b) => b.count - a.count);
  const mostFreq    = typeSummary[0];
  const leastFreq   = typeSummary[typeSummary.length - 1];

  const lineArr         = Object.keys(lineTokenCount).map(Number).sort((a, b) => a - b);
  const maxTokenCount   = lineArr.length > 0 ? Math.max(...lineArr.map(l => lineTokenCount[l])) : 0;
  const minTokenCount   = lineArr.length > 0 ? Math.min(...lineArr.map(l => lineTokenCount[l])) : 0;
  const maxTokensLines  = lineArr.filter(l => lineTokenCount[l] === maxTokenCount);
  const minTokensLines  = lineArr.filter(l => lineTokenCount[l] === minTokenCount);
  const linesWithCode   = new Set(countable.map(t => t.line));

  return {
    tokens, totalTokens, typeSummary, identMap, litMap, catMap,
    linesWithCode, lineTokenCount, lineArr,
    mostFreq, leastFreq, maxTokenCount, minTokenCount, maxTokensLines, minTokensLines,
    avgPerLine: totalTokens / (linesWithCode.size || 1),
    totalLines: sourceLines.length,
    uniqueTypes: typeSummary.length
  };
}

// ================================================================
// 4.  HELPER FUNCTIONS
// ================================================================

function setLines(lineSet) {
  return [...lineSet].sort((a, b) => a - b).join(', ');
}

function categoryColor(cat) {
  const map = {
    KEYWORD:    'var(--keyword)',
    IDENTIFIER: 'var(--identifier)',
    LITERAL:    'var(--literal)',
    OPERATOR:   'var(--operator)',
    SEPARATOR:  'var(--separator)',
    COMMENT:    'var(--comment)',
    UNKNOWN:    'var(--accent5)'
  };
  return map[cat] || 'var(--text-muted)';
}

function badgeClass(cat) { return 'badge badge-' + cat.toLowerCase(); }

function escapeHtml(str) {
  return String(str)
    .replace(/&/g, '&amp;')
    .replace(/</g,  '&lt;')
    .replace(/>/g,  '&gt;')
    .replace(/"/g,  '&quot;');
}

function togglePanelResult(panelId) {
  document.getElementById(panelId).classList.toggle('collapsed');
}

// ================================================================
// 5.  SCANNER RESULT RENDERER  (6-panel report)
// ================================================================

function renderScannerResult(tokens, sourceLines) {
  const data = analyzeTokens(tokens, sourceLines);
  const {
    totalTokens, typeSummary, identMap, litMap, catMap,
    linesWithCode, lineTokenCount, lineArr,
    mostFreq, leastFreq, maxTokenCount, minTokenCount, maxTokensLines, minTokensLines,
    avgPerLine, totalLines, uniqueTypes
  } = data;

  const commentFoundCount = tokens.filter(t => t.category === 'COMMENT').length;

  document.getElementById('reportContainer').innerHTML = `

    <!-- STATS GRID -->
    <div class="stats-grid">
      <div class="stat-card">
        <div class="stat-label">Total Tokens</div>
        <div class="stat-value">${totalTokens}</div>
        <div class="stat-sub">countable tokens</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Unique Types</div>
        <div class="stat-value">${uniqueTypes}</div>
        <div class="stat-sub">distinct token types</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Lines Analyzed</div>
        <div class="stat-value">${totalLines}</div>
        <div class="stat-sub">total lines</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Avg / Line</div>
        <div class="stat-value">${avgPerLine.toFixed(1)}</div>
        <div class="stat-sub">tokens per code line</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Keywords</div>
        <div class="stat-value">${catMap['KEYWORD'] || 0}</div>
        <div class="stat-sub">reserved words</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Identifiers</div>
        <div class="stat-value">${catMap['IDENTIFIER'] || 0}</div>
        <div class="stat-sub">unique names</div>
      </div>
    </div>

    <!-- PANEL 1: Token Type Summary -->
    <div class="report-panel" id="panel1Scan">
      <div class="report-panel-header" onclick="togglePanelResult('panel1Scan')">
        <div class="panel-title"><span class="panel-num">1</span> Token Type Summary</div>
        <span class="collapse-btn">▼</span>
      </div>
      <div class="panel-body">
        <table class="data-table">
          <thead>
            <tr>
              <th>Category</th>
              <th>Token Type</th>
              <th class="center">Qty</th>
              <th class="center">%</th>
              <th>Lines</th>
            </tr>
          </thead>
          <tbody>
            ${typeSummary.map(t => `<tr>
              <td><span class="${badgeClass(t.category)}">${t.category}</span></td>
              <td style="color:${categoryColor(t.category)};font-weight:600">${t.type}</td>
              <td class="center" style="font-weight:700">${t.count}</td>
              <td class="center">${(t.count / totalTokens * 100).toFixed(2)}%</td>
              <td style="color:var(--text-muted);font-size:0.68rem">${setLines(t.lines)}</td>
            </tr>`).join('')}
          </tbody>
        </table>
      </div>
    </div>

    <!-- PANEL 2: Line-wise Token Distribution -->
    <div class="report-panel" id="panel2Scan">
      <div class="report-panel-header" onclick="togglePanelResult('panel2Scan')">
        <div class="panel-title"><span class="panel-num">2</span> Line-wise Token Distribution</div>
        <span class="collapse-btn">▼</span>
      </div>
      <div class="panel-body">
        <table class="data-table">
          <thead>
            <tr>
              <th class="center">Line #</th>
              <th class="center">Token Count</th>
            </tr>
          </thead>
          <tbody>
            ${lineArr.map(l => `<tr>
              <td class="center" style="color:var(--accent)">${l}</td>
              <td class="center" style="font-weight:700">${lineTokenCount[l]}</td>
            </tr>`).join('')}
          </tbody>
        </table>
      </div>
    </div>

    <!-- PANEL 3: Identifier Statistics -->
    <div class="report-panel" id="panel3Scan">
      <div class="report-panel-header" onclick="togglePanelResult('panel3Scan')">
        <div class="panel-title"><span class="panel-num">3</span> Identifier Statistics</div>
        <span class="collapse-btn">▼</span>
      </div>
      <div class="panel-body">
        ${Object.entries(identMap).length
          ? `<table class="data-table">
              <thead>
                <tr>
                  <th>Identifier</th>
                  <th class="center">Frequency</th>
                  <th>Lines</th>
                </tr>
              </thead>
              <tbody>
                ${Object.entries(identMap)
                  .sort((a, b) => b[1].count - a[1].count)
                  .map(([name, d]) => `<tr>
                    <td style="color:var(--identifier);font-weight:600">${escapeHtml(name)}</td>
                    <td class="center" style="font-weight:700">${d.count}</td>
                    <td style="color:var(--text-muted);font-size:0.68rem">${setLines(d.lines)}</td>
                  </tr>`).join('')}
              </tbody>
            </table>`
          : '<p style="color:var(--text-muted);font-size:0.8rem">No identifiers found.</p>'}
      </div>
    </div>

    <!-- PANEL 4: Literal Statistics -->
    <div class="report-panel" id="panel4Scan">
      <div class="report-panel-header" onclick="togglePanelResult('panel4Scan')">
        <div class="panel-title"><span class="panel-num">4</span> Literal Statistics</div>
        <span class="collapse-btn">▼</span>
      </div>
      <div class="panel-body">
        ${Object.values(litMap).length
          ? `<table class="data-table">
              <thead>
                <tr>
                  <th>Literal Value</th>
                  <th>Type</th>
                  <th class="center">Frequency</th>
                  <th>Lines</th>
                </tr>
              </thead>
              <tbody>
                ${Object.values(litMap)
                  .sort((a, b) => b.count - a.count)
                  .map(d => {
                    let litColor = 'var(--literal)';
                    if (d.type === 'LITERAL_INTEGER') litColor = '#60a5fa';
                    else if (d.type === 'LITERAL_FLOAT') litColor = '#7cba8c';
                    else if (d.type === 'STRING')        litColor = '#c07aad';
                    else if (d.type === 'CHAR')          litColor = '#d4a84a';
                    return `<tr>
                      <td style="color:${litColor};font-weight:600">${escapeHtml(d.value)}</td>
                      <td style="font-size:0.72rem;color:${litColor}">${d.type.replace('LITERAL_', '')}</td>
                      <td class="center" style="font-weight:700">${d.count}</td>
                      <td style="color:var(--text-muted);font-size:0.68rem">${setLines(d.lines)}</td>
                    </tr>`;
                  }).join('')}
              </tbody>
            </table>`
          : '<p style="color:var(--text-muted);font-size:0.8rem">No literals found.</p>'}
      </div>
    </div>

    <!-- PANEL 5: Overall Summary -->
    <div class="report-panel" id="panel5Scan">
      <div class="report-panel-header" onclick="togglePanelResult('panel5Scan')">
        <div class="panel-title"><span class="panel-num">5</span> Overall Summary</div>
        <span class="collapse-btn">▼</span>
      </div>
      <div class="panel-body">
        <div class="summary-highlight">
          <div class="highlight-item">
            <div class="hl-label">Total Tokens</div>
            <div class="hl-val">${totalTokens}</div>
          </div>
          <div class="highlight-item">
            <div class="hl-label">Unique Token Types</div>
            <div class="hl-val">${uniqueTypes}</div>
          </div>
          <div class="highlight-item">
            <div class="hl-label">Lines with Code</div>
            <div class="hl-val">${linesWithCode.size}</div>
          </div>
          <div class="highlight-item">
            <div class="hl-label">Empty / Ignored Lines</div>
            <div class="hl-val">${totalLines - linesWithCode.size}</div>
          </div>
          <div class="highlight-item">
            <div class="hl-label">Most Frequent Token</div>
            <div class="hl-val" style="font-size:0.78rem">
              ${mostFreq ? mostFreq.type : '-'}
              (${mostFreq ? mostFreq.count : 0} times,
               ${mostFreq ? (mostFreq.count / totalTokens * 100).toFixed(2) : '0'}%)
            </div>
          </div>
          <div class="highlight-item">
            <div class="hl-label">Least Frequent Token</div>
            <div class="hl-val" style="font-size:0.78rem">
              ${leastFreq ? leastFreq.type : '-'}
              (${leastFreq ? leastFreq.count : 0} times)
            </div>
          </div>
          <div class="highlight-item">
            <div class="hl-label">Average Tokens / Line</div>
            <div class="hl-val">${avgPerLine.toFixed(2)}</div>
          </div>
          <div class="highlight-item">
            <div class="hl-label">Max Tokens in Single Line</div>
            <div class="hl-val">${maxTokenCount} (Line: ${maxTokensLines.join(', ')})</div>
          </div>
          <div class="highlight-item">
            <div class="hl-label">Min Tokens in Single Line</div>
            <div class="hl-val">${minTokenCount} (Line: ${minTokensLines.join(', ')})</div>
          </div>
        </div>
      </div>
    </div>

    <!-- PANEL 6: Token Category Breakdown -->
    <div class="report-panel" id="panel6Scan">
      <div class="report-panel-header" onclick="togglePanelResult('panel6Scan')">
        <div class="panel-title"><span class="panel-num">6</span> Token Category Breakdown</div>
        <span class="collapse-btn">▼</span>
      </div>
      <div class="panel-body">
        <table class="data-table">
          <thead>
            <tr>
              <th>Category</th>
              <th class="center">Total</th>
              <th class="center">Percentage</th>
            </tr>
          </thead>
          <tbody>
            ${['KEYWORD','IDENTIFIER','LITERAL','OPERATOR','SEPARATOR','COMMENT'].map(c => {
              const cnt = c === 'COMMENT' ? commentFoundCount : (catMap[c] || 0);
              const totalForBreakdown = tokens.filter(t => t.category !== 'WHITESPACE').length;
              const pct = totalForBreakdown > 0 ? (cnt / totalForBreakdown * 100).toFixed(2) : '0';
              return `<tr>
                <td style="color:${categoryColor(c)};font-weight:600">${c}</td>
                <td class="center" style="font-weight:700">${cnt}</td>
                <td class="center">${pct}%</td>
              </tr>`;
            }).join('')}
          </tbody>
        </table>
      </div>
    </div>
  `;
}

// ================================================================
// 6.  SAMPLE PROGRAMS
// ================================================================

const SAMPLES = {
  valid: `// W++ Token Analyzer Test Program
// This program demonstrates all token types
int main() {
    // Variable declarations
    int age = 25;
    float temperature = 36.6;
    double pi = 3.14159265359;
    char grade = 'A';
    string name = "John Doe";
    // Multiple declarations
    int x = 10, y = 20, z = 30;
    float a = 1.5, b = 2.5, c = 3.5;
    // Arithmetic operations
    int sum = x + y + z;
    float product = a * b * c;
    double division = pi / 2.0;
    int remainder = 100 % 7;
    // Conditional logic
    if (age >= 18 && age <= 60) {
        print "Adult age range";
        string status = "Working";
    } else if (age > 60) {
        print "Senior citizen";
        string status = "Retired";
    } else {
        print "Minor";
        string status = "Student";
    }
    // While loop
    int counter = 0;
    while (counter < 10) {
        counter = counter + 1;
        print "Counter value: ";
        print counter;
    }
    // For loop (if supported)
    for (int i = 0; i < 5; i = i + 1) {
        print "Iteration: ";
        print i;
    }
    // Logical operations
    bool flag = true;
    bool result = (x > y) && (a < b) || !flag;
    // Character operations
    char newline = '\\n';
    char tab = '\\t';
    char backslash = '\\\\';
    char quote = '\\'';
    // String concatenation
    string greeting = "Hello, " + name + "!";
    string path = "C:\\\\Program Files\\\\W++";
    
    return 0;
}`
};

// ================================================================
// 7.  EVENT LISTENERS  &  INIT
// ================================================================

let currentFileContent = null;
let currentFilename    = '';
let scannerSourceMode  = 'upload'; // 'upload' | 'editor'

// Page navigation
document.getElementById('startScannerBtn').onclick = () => showPage('scannerInputPage');
document.getElementById('startParserBtn').onclick  = () => showPage('parserPage');
document.getElementById('scannerBackBtn').onclick  = () => { resetUploadState(); showPage('homePage'); };
document.getElementById('resultHomeBtn').onclick   = () => { resetUploadState(); showPage('homePage'); };
document.getElementById('backToEditorBtn').onclick = () => showPage('scannerInputPage');

// Scanner tab switching
window.switchScannerTab = function(tab) {
  scannerSourceMode = tab;
  document.getElementById('stabUpload').classList.toggle('active', tab === 'upload');
  document.getElementById('stabEditor').classList.toggle('active', tab === 'editor');
  document.getElementById('scannerUploadPanel').classList.toggle('active', tab === 'upload');
  document.getElementById('scannerEditorPanel').classList.toggle('active', tab === 'editor');
};

// Scanner: run from code editor
document.getElementById('scanEditorRunBtn').onclick = () => {
  const src = document.getElementById('scanEditorInput').value.trim();
  if (!src) {
    document.getElementById('scanStatusText').textContent = '⚠ Please write some W++ code first.';
    document.getElementById('scanEditorStatus').querySelector('.scan-status-dot').style.background = 'var(--accent5)';
    return;
  }
  currentFileContent = src;
  currentFilename    = 'editor_code.wpp';
  updateFileNameButton('editor_code.wpp');
  const tokens    = tokenize(src);
  const lines     = src.split('\n');
  const totalToks = tokens.filter(t => t.category !== 'WHITESPACE' && t.category !== 'COMMENT').length;
  const dot        = document.getElementById('scanEditorStatus').querySelector('.scan-status-dot');
  const statusText = document.getElementById('scanStatusText');
  dot.style.background = 'var(--ok-text)';
  statusText.textContent = `✓ Scan complete · ${totalToks} tokens · ${lines.length} lines`;
  renderScannerResult(tokens, lines);
  showPage('resultPage');
};

// Scanner: line numbers for editor
function updateScanLineNumbers() {
  const lines = document.getElementById('scanEditorInput').value.split('\n');
  document.getElementById('scanLineNums').innerHTML =
    lines.map((_, i) => `<span>${i + 1}</span>`).join('');
}
document.getElementById('scanEditorInput').addEventListener('input', updateScanLineNumbers);
document.getElementById('scanEditorInput').addEventListener('scroll', function () {
  document.getElementById('scanLineNums').scrollTop = this.scrollTop;
});

// Current file name button
const currentFileBtn = document.getElementById('currentFileBtn');
if (currentFileBtn) {
  currentFileBtn.onclick = function () {
    if (currentFileContent) showFileContentModal(currentFileContent, currentFilename);
    else alert('No file loaded yet. Please upload a .wpp file first.');
  };
}

function updateFileNameButton(filename) {
  const btn = document.getElementById('currentFileBtn');
  if (btn) { btn.innerHTML = `📄 ${escapeHtml(filename)}`; btn.title = filename; }
}

function resetUploadState() {
  const fi = document.getElementById('fileUploadInput');
  if (fi) fi.value = '';
  const fd = document.getElementById('fileInfo');
  if (fd) fd.innerHTML = '';
  currentFileContent = null;
  currentFilename    = '';
  updateFileNameButton('No file loaded');
  const rc = document.getElementById('reportContainer');
  if (rc) rc.innerHTML = '';
}

// Scanner: File upload
const fileInput  = document.getElementById('fileUploadInput');
const uploadArea = document.getElementById('uploadArea');

function handleScannerFile(file) {
  if (!file) return;
  if (!file.name.toLowerCase().endsWith('.wpp')) {
    document.getElementById('fileInfo').innerHTML =
      '<span style="color:var(--accent5)">❌ Only .wpp files accepted. Please upload a .wpp file.</span>';
    return;
  }
  document.getElementById('fileInfo').innerHTML =
    `<span style="color:var(--accent2)">⏳ Reading ${escapeHtml(file.name)}…</span>`;

  const reader = new FileReader();
  reader.onload = (ev) => {
    currentFileContent = ev.target.result;
    currentFilename    = file.name;
    updateFileNameButton(file.name);
    document.getElementById('fileInfo').innerHTML =
      `<span style="color:var(--ok-text)">✅ ${escapeHtml(file.name)} loaded successfully!</span>`;
    const tokens = tokenize(currentFileContent);
    const lines  = currentFileContent.split('\n');
    renderScannerResult(tokens, lines);
    setTimeout(() => showPage('resultPage'), 300);
    fileInput.value = '';
  };
  reader.onerror = () => {
    document.getElementById('fileInfo').innerHTML =
      '<span style="color:var(--accent5)">❌ Failed to read file. Please try again.</span>';
  };
  reader.readAsText(file);
}

fileInput.onchange = (e) => handleScannerFile(e.target.files[0]);

uploadArea.onclick = (e) => {
  if (e.target !== fileInput) fileInput.click();
};

document.getElementById('changeFileBtn').onclick = () => {
  if (scannerSourceMode === 'upload') fileInput.click();
  else showPage('scannerInputPage');
};

uploadArea.addEventListener('dragover', e => {
  e.preventDefault(); e.stopPropagation();
  uploadArea.style.borderColor = 'var(--accent)';
  uploadArea.style.background  = 'rgba(212,163,115,0.10)';
});
uploadArea.addEventListener('dragleave', e => {
  e.preventDefault();
  uploadArea.style.borderColor = '';
  uploadArea.style.background  = '';
});
uploadArea.addEventListener('drop', e => {
  e.preventDefault(); e.stopPropagation();
  uploadArea.style.borderColor = '';
  uploadArea.style.background  = '';
  const file = e.dataTransfer.files[0];
  if (file) handleScannerFile(file);
});

// Scanner: Sample & Clear buttons
document.getElementById('scanSampleBtn').onclick = () => {
  document.getElementById('scanEditorInput').value = SAMPLES.valid;
  updateScanLineNumbers();
  document.getElementById('scanEditorStatus').querySelector('.scan-status-dot').style.background = 'var(--accent3)';
  document.getElementById('scanStatusText').textContent = 'Sample loaded — press Scan or Ctrl+Enter';
};

document.getElementById('scanClearBtn').onclick = () => {
  document.getElementById('scanEditorInput').value = '';
  updateScanLineNumbers();
  document.getElementById('scanStatusText').textContent = 'Ready — write some W++ code and press Scan';
  document.getElementById('scanEditorStatus').querySelector('.scan-status-dot').style.background = 'var(--accent3)';
};

// Keyboard shortcut Ctrl+Enter for scanner editor
document.getElementById('scanEditorInput').addEventListener('keydown', e => {
  if (e.ctrlKey && e.key === 'Enter') {
    e.preventDefault();
    document.getElementById('scanEditorRunBtn').click();
  }
});

// File content modal
function showFileContentModal(content, filename) {
  const existing = document.getElementById('fileContentModal');
  if (existing) existing.remove();
  const modal = document.createElement('div');
  modal.id = 'fileContentModal';
  modal.style.cssText = `
    position:fixed;top:0;left:0;width:100%;height:100%;
    background:rgba(0,0,0,0.6);display:flex;align-items:center;
    justify-content:center;z-index:1000;`;
  modal.innerHTML = `
    <div style="background:var(--surface);border-radius:16px;width:70%;max-width:800px;
                max-height:80%;display:flex;flex-direction:column;box-shadow:0 20px 40px rgba(0,0,0,0.3);">
      <div style="padding:1rem 1.5rem;border-bottom:1px solid var(--border);
                  display:flex;justify-content:space-between;align-items:center;">
        <h3 style="color:var(--accent4)">📄 ${escapeHtml(filename)}</h3>
        <button id="closeModalBtn" style="background:transparent;border:none;font-size:1.5rem;cursor:pointer;color:var(--text-muted)">✕</button>
      </div>
      <div style="padding:1.5rem;overflow:auto;flex:1;">
        <pre style="background:var(--surface2);padding:1rem;border-radius:8px;
                    font-family:'JetBrains Mono',monospace;font-size:0.75rem;
                    white-space:pre-wrap;word-wrap:break-word;margin:0;">${escapeHtml(content)}</pre>
      </div>
      <div style="padding:1rem;border-top:1px solid var(--border);text-align:right;">
        <button id="closeModalFooterBtn" style="background:var(--accent);border:none;padding:0.5rem 1.5rem;
                border-radius:20px;color:white;cursor:pointer;">Close</button>
      </div>
    </div>`;
  document.body.appendChild(modal);
  const close = () => modal.remove();
  document.getElementById('closeModalBtn').onclick = close;
  document.getElementById('closeModalFooterBtn').onclick = close;
  modal.onclick = e => { if (e.target === modal) close(); };
}

// Page switcher (shared with parser.js)
function showPage(pageId) {
  ['homePage','scannerInputPage','resultPage','parserPage'].forEach(id => {
    document.getElementById(id).classList.remove('active');
  });
  document.getElementById(pageId).classList.add('active');
  if (pageId === 'scannerInputPage') setTimeout(updateScanLineNumbers, 50);
}

// Expose globals
window.togglePanelResult = togglePanelResult;
window.switchScannerTab  = switchScannerTab;

// Init
updateScanLineNumbers();
document.getElementById('scanStatusText').textContent = 'Ready — write W++ code and press Scan  (Ctrl+Enter)';