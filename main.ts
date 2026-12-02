// Nonogram solver: exact line DP + propagation + probing + DFS (deterministic work budget, no clock).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const U = 0, F = 1, E = 2;
// solveLine: exact DP intersection for one line. out=agreed cells. false=contradiction.
function S(L, c, o) {
  const n = L.length, k = c.length;
  const eb = new Int32Array(n + 1), fb = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) { eb[i + 1] = eb[i] + (L[i] === E ? 1 : 0); fb[i + 1] = fb[i] + (L[i] === F ? 1 : 0); }
  const nE = (a, b) => eb[b] - eb[a] === 0, nF = (a, b) => fb[b] - fb[a] === 0;
  const W = n + 1, f = new Uint8Array((k + 1) * W);
  for (let i = 0; i <= n; i++) f[i] = nF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const l = c[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = f[j * W + i - 1] === 1 && L[i - 1] !== F;
      const s = i - l;
      if (!v && s >= 0 && nE(s, i)) v = j === 1 ? f[s] === 1 : s >= 1 && L[s - 1] !== F && f[(j - 1) * W + s - 1] === 1;
      f[j * W + i] = v ? 1 : 0;
    }
  }
  if (f[k * W + n] !== 1) return false;
  const W2 = n + 2, b = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= n; i++) b[k * W2 + i] = nF(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const l = c[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = L[i] !== F && b[j * W2 + i + 1] === 1;
      const e = i + l;
      if (!v && e <= n && nE(i, e)) v = j === k - 1 ? b[k * W2 + e] === 1 : e < n && L[e] !== F && b[(j + 1) * W2 + e + 1] === 1;
      b[j * W2 + i] = v ? 1 : 0;
    }
  }
  const ce = new Uint8Array(n), fm = new Int32Array(n + 1);
  for (let x = 0; x < n; x++) if (L[x] !== F) for (let j = 0; j <= k; j++) if (f[j * W + x] === 1 && b[j * W2 + x + 1] === 1) { ce[x] = 1; break; }
  for (let j = 0; j < k; j++) {
    const l = c[j];
    for (let s = 0; s + l <= n; s++) {
      if (!nE(s, s + l)) continue;
      const lf = j === 0 ? f[s] === 1 : s >= 1 && L[s - 1] !== F && f[j * W + s - 1] === 1;
      if (!lf) continue;
      const e = s + l;
      if (j === k - 1 ? b[k * W2 + e] !== 1 : e >= n || L[e] === F || b[(j + 1) * W2 + e + 1] !== 1) continue;
      fm[s]++; fm[e]--;
    }
  }
  let r = 0;
  for (let x = 0; x < n; x++) {
    r += fm[x];
    const fl = r > 0, em = ce[x] === 1;
    if (!fl && !em) return false;
    o[x] = fl && em ? U : fl ? F : E;
  }
  return true;
}
// Propagation to fixed point. Returns status + work (line solves).
function P(p, g, B = Infinity, dr = null, dc = null) {
  const { width: W, height: H, rows, cols } = p;
  const rd = dr ?? new Uint8Array(H).fill(1), cd = dc ?? new Uint8Array(W).fill(1);
  const rb = new Int8Array(W), ro = new Int8Array(W), cb = new Int8Array(H), co = new Int8Array(H);
  let w = 0;
  for (let m = true; m;) {
    m = false;
    for (let y = 0; y < H; y++) {
      if (!rd[y]) continue;
      rd[y] = 0;
      let un = 0;
      for (let x = 0; x < W; x++) { rb[x] = g[y * W + x]; if (rb[x] === U) un++; }
      if (!un) continue;
      if (++w > B) return { s: 'stuck', w };
      if (!S(rb, rows[y], ro)) return { s: 'contra', w };
      for (let x = 0; x < W; x++) if (ro[x] !== rb[x]) { g[y * W + x] = ro[x]; cd[x] = 1; m = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!cd[x]) continue;
      cd[x] = 0;
      let un = 0;
      for (let y = 0; y < H; y++) { cb[y] = g[y * W + x]; if (cb[y] === U) un++; }
      if (!un) continue;
      if (++w > B) return { s: 'stuck', w };
      if (!S(cb, cols[x], co)) return { s: 'contra', w };
      for (let y = 0; y < H; y++) if (co[y] !== cb[y]) { g[y * W + x] = co[y]; rd[y] = 1; m = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return { s: 'stuck', w };
  return { s: 'solved', w };
}
// 1-lookahead probing.
function R(p, g, B) {
  let w = 0;
  let r = P(p, g, B);
  w += r.w;
  if (r.s !== 'stuck' || w > B) return { s: r.s, w };
  const { width: W, height: H } = p;
  const tr = (cell, v) => {
    const q = g.slice();
    q[cell] = v;
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
    const r = P(p, q, B - w, dr, dc);
    return { s: r.s, w: r.w, g: q };
  };
  for (let mv = true; mv;) {
    mv = false;
    for (let cell = 0; cell < g.length; cell++) {
      if (g[cell] !== U) continue;
      const a = tr(cell, F);
      w += a.w;
      if (a.s === 'solved') { g.set(a.g); return { s: 'solved', w }; }
      const b = tr(cell, E);
      w += b.w;
      if (w > B) return { s: 'stuck', w };
      if (b.s === 'solved' && a.s === 'contra') { g.set(b.g); return { s: 'solved', w }; }
      if (a.s === 'contra' && b.s === 'contra') return { s: 'contra', w };
      let ch = false;
      if (a.s === 'contra') { g.set(b.g); ch = true; }
      else if (b.s === 'contra') { g.set(a.g); ch = true; }
      else {
        for (let i = 0; i < g.length; i++) if (g[i] === U && a.g[i] !== U && a.g[i] === b.g[i]) { g[i] = a.g[i]; ch = true; }
        if (ch) {
          r = P(p, g, B - w);
          w += r.w;
          if (r.s !== 'stuck') return { s: r.s, w };
        }
      }
      if (ch) mv = true;
    }
  }
  return { s: 'stuck', w };
}
// DFS with probing at each node.
function D(p, B) {
  let w = 0, out = false, sol = null;
  const st = (g) => { const r = R(p, g, B - w); w += r.w; if (w > B) out = true; return r.s; };
  const { width: W, height: H } = p;
  const vs = (g) => {
    if (out || sol) return;
    const s = st(g);
    if (out || s === 'contra') return;
    if (s === 'solved') { sol = g; return; }
    let best = -1, bc = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0, f = -1;
      for (let x = 0; x < W; x++) if (g[y * W + x] === U) { n++; if (f < 0) f = y * W + x; }
      if (n > 0 && n < bc) { bc = n; best = f; }
    }
    for (let x = 0; x < W; x++) {
      let n = 0, f = -1;
      for (let y = 0; y < H; y++) if (g[y * W + x] === U) { n++; if (f < 0) f = y * W + x; }
      if (n > 0 && n < bc) { bc = n; best = f; }
    }
    if (best < 0) return;
    for (const v of [F, E]) {
      const q = g.slice();
      q[best] = v;
      vs(q);
      if (out || sol) return;
    }
  };
  vs(new Int8Array(W * H));
  return sol;
}
function BF(p) { const s = Math.max(p.width, p.height); return s <= 30 ? 5000 : s <= 50 ? 200000 : 40000; }
for (const id of readdirSync(I).sort()) {
  const ls = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const [width, height] = ls[0].split(' ').map(Number);
  const cl = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const p = { width, height, rows: ls.slice(1, 1 + height).map(cl), cols: ls.slice(1 + height, 1 + height + width).map(cl) };
  const sol = D(p, BF(p)) ?? new Int8Array(width * height);
  const ro = [];
  for (let y = 0; y < height; y++) {
    let s = '';
    for (let x = 0; x < width; x++) s += sol[y * width + x] === F ? '#' : '.';
    ro.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), ro.join('\n') + '\n');
}
