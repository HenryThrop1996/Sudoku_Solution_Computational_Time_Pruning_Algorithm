// Node smoke test for the solver, guardrails and generators inside sudoku-lab.html:  node tools/test-app.js
const fs = require('fs'), vm = require('vm'), path = require('path');
const html = fs.readFileSync(path.join(__dirname, '..', 'sudoku-lab.html'), 'utf8');
const js = html.slice(html.indexOf('<script>') + 8, html.lastIndexOf('</script>'));
const mod = { exports: {} };
vm.runInNewContext(js, { module: mod, performance, console, Math, Int32Array, Uint8Array, Array, Set, Error, parseInt, isFinite, Date });
const A = mod.exports;
function solve(p, limit, record) { const g = A.makeGeom(p.m, p.n); const s = new A.Search(g, p.clues, limit, record); const t0 = performance.now(); s.run(1e9); return { s, g, ms: performance.now() - t0 }; }
for (const p of A.PRESETS) {
  const { s, g, ms } = solve(p, 50, false);
  const gr = A.guardrails(g, p.clues);
  console.log(p.id.padEnd(4), 'solutions', s.solutions.length, 'exhausted', s.exhausted, 'calls', s.nodes, 'forced', s.forced, 'splits', s.splits, 'alts', s.alts, 'contras', s.contras, 'ms', ms.toFixed(2), 'guardrail blocked', gr.blocked, 'clues', gr.count);
}
// guardrails on constructed cases
const g6 = A.makeGeom(2, 3);
const c = new Int32Array(36); c[0] = 1; c[7] = 2; c[14] = 3; c[21] = 4;
console.log('4 clues:', A.guardrails(g6, c).findings.map(f => f.name).join(', '));
const sol = A.makeSolved(g6, A.makeRng(7)); const d = Int32Array.from(sol); for (let i = 0; i < 12; i++) d[i] = 0;
console.log('empty band:', A.guardrails(g6, d).findings.map(f => f.name).join(', '), '| solutions', (() => { const s = new A.Search(g6, d, 50, false); s.run(1e9); return s.solutions.length; })());
const e = Int32Array.from(sol); for (let r = 0; r < 6; r++) { e[r * 6 + 3] = 0; e[r * 6 + 5] = 0; }
console.log('two empty columns in a stack:', A.guardrails(g6, e).findings.map(f => f.name).join(', '), '| solutions', (() => { const s = new A.Search(g6, e, 50, false); s.run(1e9); return s.solutions.length; })());
const gl = A.makeGeom(1, 19); const sl = A.makeSolved(gl, A.makeRng(3)); const l1 = Int32Array.from(sl); for (let cc = 0; cc < 19; cc++) l1[5 * 19 + cc] = 0;
console.log('Latin 19, one empty row:', A.guardrails(gl, l1).findings.map(f => f.name).join(', '), '| solutions', (() => { const s = new A.Search(gl, l1, 50, false); s.run(1e9); return s.solutions.length; })());
// generators, all sizes
for (const [m, n] of A.SIZES) {
  const g = A.makeGeom(m, n), rnd = A.makeRng(11), s0 = A.makeSolved(g, rnd);
  const full = new A.Search(g, s0, 2, false); full.run(1e9);
  const t0 = performance.now(); const f = A.deductionForced(g, s0, rnd); const tg = performance.now() - t0;
  const sf = new A.Search(g, f, 2, false); sf.run(1e9);
  console.log(`${g.N}x${g.N}: solved grid valid ${full.ok && full.solutions.length === 1}; forced puzzle ${A.guardrails(g, f).count} clues, solutions ${sf.solutions.length}, splits ${sf.splits}, calls ${sf.nodes}, generated in ${tg.toFixed(0)} ms`);
}
// certificate export for the 9x9 puzzle
{ const p = A.PRESETS[4]; const { s } = solve(p, 2, true);
  const term = A.leanCert(s.rec); console.log('9x9 exported certificate:', term.length, 'characters,', JSON.stringify(s.certCounts())); }
