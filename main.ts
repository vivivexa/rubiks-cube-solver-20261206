// Two-phase Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261206.
//
// Strategy: Kociemba two-phase search strengthened for a fixed node budget.
// Phase 1 enumerates subgroup (G1) endpoints by increasing depth and prices
// each endpoint with an exact phase-2 solver (IDA* over pair pruning tables
// plus a meet-in-the-middle table built at startup). The same search runs
// over many symmetry views of the cube (48 cube symmetries x inverse), and a
// deterministic node pool is shared across the ten cubes by expected score
// gain. Budgets count search nodes, never the clock, so two runs on the same
// input write the same bytes. Every accepted solution is replayed on the
// cubie model and only kept when it really solves its cube.
//
// Geometry: x = R direction, y = U direction, z = F direction. Facelets are
// Kociemba order (U, R, F, D, L, B; nine each, row by row from outside).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const POOL = 3500000;
const MITM_DEPTH = 8;
const DEBUG = false;
const log = (...a: unknown[]) => { if (DEBUG) console.error(...a); };

// ---------------------------------------------------------------- geometry
const FACES = 'URFDLB';
// face -> [axis (0=x,1=y,2=z), normal sign]
const FACE_AXIS: [number, number][] = [[1, 1], [0, 1], [2, 1], [1, -1], [0, -1], [2, -1]];
const CORNER_POS = [
  [1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1],
  [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1],
];
const EDGE_POS = [
  [1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1],
  [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1],
  [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1],
];

// Rotate vector v by +90 degrees (right-hand rule) around a positive axis.
function rot90(v: number[], axis: number): number[] {
  if (axis === 0) return [v[0], -v[2], v[1]];
  if (axis === 1) return [v[2], v[1], -v[0]];
  return [-v[1], v[0], v[2]];
}
function rotVec(v: number[], axis: number, turns: number): number[] {
  let r = v;
  for (let i = 0; i < ((turns % 4) + 4) % 4; i++) r = rot90(r, axis);
  return r;
}

// Facelet i -> position + normal, and the inverse map.
const FACELET_POS: number[][] = [];
const FACELET_NORM: number[][] = [];
const FACELET_INDEX = new Map<string, number>();
{
  const key = (p: number[], n: number[]) => p.join(',') + '|' + n.join(',');
  for (let f = 0; f < 6; f++) {
    const [axis, sign] = FACE_AXIS[f];
    const n = [0, 0, 0]; n[axis] = sign;
    for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
      const p = [0, 0, 0]; p[axis] = sign;
      if (f === 0) { p[0] = c - 1; p[2] = r - 1; }        // U: F at bottom
      else if (f === 3) { p[0] = c - 1; p[2] = 1 - r; }   // D: F at top, net left = L side
      else if (f === 1) { p[1] = 1 - r; p[2] = 1 - c; }   // R
      else if (f === 2) { p[1] = 1 - r; p[0] = c - 1; }   // F
      else if (f === 4) { p[1] = 1 - r; p[2] = c - 1; }   // L
      else { p[1] = 1 - r; p[0] = 1 - c; }                // B
      FACELET_INDEX.set(key(p, n), FACELET_POS.length);
      FACELET_POS.push(p); FACELET_NORM.push(n);
    }
  }
}
const faceletAt = (p: number[], n: number[]) => FACELET_INDEX.get(p.join(',') + '|' + n.join(','))!;

// Facelet move permutations: move m = face*3 + powerIdx (0 = quarter CW seen
// from outside the face, 1 = half, 2 = quarter CCW). perm[m][i] is where the
// sticker at facelet i moves to.
const FACELET_MOVE: Int8Array[] = [];
for (let face = 0; face < 6; face++) {
  const [axis, sign] = FACE_AXIS[face];
  // Clockwise seen from outside = -90 deg around the outward normal.
  const cwTurns = sign > 0 ? 3 : 1; // in +90 (right-hand) units around +axis
  for (const turns of [cwTurns, 2, (cwTurns + 2) % 4]) {
    const perm = new Int8Array(54);
    for (let i = 0; i < 54; i++) {
      const p = FACELET_POS[i];
      if (p[axis] !== sign) { perm[i] = i; continue; }
      perm[i] = faceletAt(rotVec(p, axis, turns), rotVec(FACELET_NORM[i], axis, turns));
    }
    FACELET_MOVE.push(perm);
  }
}

// Corner/edge facelet triples in Kociemba orientation order (primary first).
function cornerFacelets(i: number): number[] {
  const p = CORNER_POS[i];
  const yN = [0, p[1], 0], xN = [p[0], 0, 0], zN = [0, 0, p[2]];
  const secondIsX = p[0] * p[2] * p[1] > 0;
  const order = secondIsX ? [yN, xN, zN] : [yN, zN, xN];
  return order.map((n) => faceletAt(p, n));
}
function edgeFacelets(i: number): number[] {
  const p = EDGE_POS[i];
  const normals: number[][] = [];
  if (p[1] !== 0) normals.push([0, p[1], 0]);
  if (p[2] !== 0) normals.push([0, 0, p[2]]);
  if (p[0] !== 0) normals.push([p[0], 0, 0]);
  return normals.map((n) => faceletAt(p, n));
}
const CORNER_FL = CORNER_POS.map((_, i) => cornerFacelets(i));
const EDGE_FL = EDGE_POS.map((_, i) => edgeFacelets(i));
const faceOfNormal = (n: number[]) => FACES[FACE_AXIS.findIndex(([a, s]) => n[a] === s && n.every((v, k) => k === a || v === 0))];
const CORNER_COLORS = CORNER_FL.map((fl) => fl.map((i) => faceOfNormal(FACELET_NORM[i])).join(''));
const EDGE_COLORS = EDGE_FL.map((fl) => fl.map((i) => faceOfNormal(FACELET_NORM[i])).join(''));
const CORNER_BY_COLORS = new Map(CORNER_COLORS.map((s, i) => [s, i]));
const EDGE_BY_COLORS = new Map(EDGE_COLORS.map((s, i) => [s, i]));

// ------------------------------------------------------------------- cubie
type Cubie = { cp: Int8Array; co: Int8Array; ep: Int8Array; eo: Int8Array };
const solvedCubie = (): Cubie => ({
  cp: Int8Array.from([0, 1, 2, 3, 4, 5, 6, 7]), co: new Int8Array(8),
  ep: Int8Array.from([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), eo: new Int8Array(12),
});
function cubieToFacelets(c: Cubie): string {
  const out = new Array<string>(54);
  for (let f = 0; f < 6; f++) out[9 * f + 4] = FACES[f];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FL[i][(n + c.co[i]) % 3]] = CORNER_COLORS[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FL[i][(n + c.eo[i]) % 2]] = EDGE_COLORS[c.ep[i]][n];
  return out.join('');
}
function cubieFromFacelets(s: string): Cubie | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  const c = solvedCubie();
  const seenC = new Set<number>(), seenE = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FL[i][ori]] !== 'U' && s[CORNER_FL[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const key = s[CORNER_FL[i][ori]] + s[CORNER_FL[i][(ori + 1) % 3]] + s[CORNER_FL[i][(ori + 2) % 3]];
    const j = CORNER_BY_COLORS.get(key);
    if (j === undefined || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FL[i][0]], b = s[EDGE_FL[i][1]];
    let j = EDGE_BY_COLORS.get(a + b), o = 0;
    if (j === undefined) { j = EDGE_BY_COLORS.get(b + a); o = 1; }
    if (j === undefined || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return cubieToFacelets(c) === s ? c : null;
}
// Cubie move tables derived by applying each facelet move to the solved cube.
const MOVE_CP: Int8Array[] = [], MOVE_CO: Int8Array[] = [], MOVE_EP: Int8Array[] = [], MOVE_EO: Int8Array[] = [];
{
  const solved = cubieToFacelets(solvedCubie());
  for (let m = 0; m < 18; m++) {
    const fl = new Array<string>(54);
    for (let i = 0; i < 54; i++) fl[FACELET_MOVE[m][i]] = solved[i];
    const c = cubieFromFacelets(fl.join(''))!;
    MOVE_CP.push(c.cp); MOVE_CO.push(c.co); MOVE_EP.push(c.ep); MOVE_EO.push(c.eo);
  }
}
function applyMove(c: Cubie, m: number): void {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let to = 0; to < 8; to++) { const from = MOVE_CP[m][to]; cp[to] = c.cp[from]; co[to] = (c.co[from] + MOVE_CO[m][to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = MOVE_EP[m][to]; ep[to] = c.ep[from]; eo[to] = (c.eo[from] + MOVE_EO[m][to]) & 1; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
}
const cloneCubie = (c: Cubie): Cubie => ({ cp: Int8Array.from(c.cp), co: Int8Array.from(c.co), ep: Int8Array.from(c.ep), eo: Int8Array.from(c.eo) });
function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function inverseCubie(c: Cubie): Cubie {
  const inv = solvedCubie();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}
const moveName = (m: number) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const invMove = (m: number) => ((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3));
function simplify(moves: number[]): number[] {
  const stack: [number, number][] = [];
  for (const m of moves) {
    const face = (m / 3) | 0, power = (m % 3) + 1;
    if (stack.length && stack[stack.length - 1][0] === face) {
      const sum = (stack[stack.length - 1][1] + power) % 4;
      stack.pop();
      if (sum !== 0) stack.push([face, sum]);
    } else stack.push([face, power]);
  }
  return stack.map(([f, p]) => f * 3 + (p - 1));
}
function verifySolution(cube: Cubie, moves: number[]): boolean {
  const c = cloneCubie(cube);
  for (const m of moves) applyMove(c, m);
  return isSolved(c);
}
// ------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM: number[][] = [];
for (let n = 0; n <= 12; n++) { BINOM.push([]); for (let k = 0; k <= 12; k++) BINOM[n][k] = k > n ? 0 : (k === 0 || k === n ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]); }

function twistOf(co: Int8Array): number { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function flipOf(eo: Int8Array): number { let t = 0; for (let i = 10; i >= 0; i--) t = t * 2 + eo[i]; return t; }
function sliceOf(ep: Int8Array): number {
  const pos: number[] = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  const rank = BINOM[pos[3]][4] + BINOM[pos[2]][3] + BINOM[pos[1]][2] + BINOM[pos[0]][1];
  return 494 - rank;
}
function slicePositions(slice: number): number[] {
  let rank = 494 - slice;
  const pos = [0, 0, 0, 0];
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (BINOM[p + 1][k] <= rank) p++;
    pos[k - 1] = p;
    rank -= BINOM[p][k];
  }
  return pos;
}
function permRank(p: ArrayLike<number>, n: number): number {
  let rank = 0;
  let mask = (1 << n) - 1;
  for (let i = 0; i < n; i++) {
    const v = p[i];
    let smaller = 0;
    let bits = mask & ((1 << v) - 1);
    while (bits) { bits &= bits - 1; smaller++; }
    rank += smaller * FACT[n - 1 - i];
    mask &= ~(1 << v);
  }
  return rank;
}
function permUnrank(rank: number, n: number, out: Int8Array): void {
  const avail = Array.from({ length: n }, (_, i) => i);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const k = Math.floor(rank / f); rank -= k * f; out[i] = avail.splice(k, 1)[0]; }
}
const cpOf = (c: Cubie) => permRank(c.cp, 8);
function epUDOf(ep: Int8Array): number { return permRank(ep.subarray(0, 8), 8); }
function epSOf(ep: Int8Array): number { return permRank([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4); }

// Representative states for coordinate move tables.
function cubieFromTwist(t: number): Cubie {
  const c = solvedCubie(); let sum = 0;
  for (let i = 0; i < 7; i++) { c.co[i] = t % 3; sum += c.co[i]; t = Math.floor(t / 3); }
  c.co[7] = (3 - (sum % 3)) % 3; return c;
}
function cubieFromFlip(t: number): Cubie {
  const c = solvedCubie(); let sum = 0;
  for (let i = 0; i < 11; i++) { c.eo[i] = t & 1; sum += c.eo[i]; t >>= 1; }
  c.eo[11] = sum & 1; return c;
}
function cubieFromSlice(s: number): Cubie {
  const c = solvedCubie(); let rank = 494 - s;
  const pos: number[] = [];
  for (let k = 4; k >= 1; k--) { let n = k - 1; while (BINOM[n + 1][k] <= rank) n++; pos.unshift(n); rank -= BINOM[n][k]; }
  const ep = new Int8Array(12); let ud = 0, sl = 8;
  for (let i = 0; i < 12; i++) ep[i] = pos.includes(i) ? sl++ : ud++;
  c.ep = ep; return c;
}
function cubieFromCp(r: number): Cubie { const c = solvedCubie(); permUnrank(r, 8, c.cp); return c; }
function cubieFromG1(cp: number, epUD: number, epS: number): Cubie {
  const c = solvedCubie();
  permUnrank(cp, 8, c.cp);
  const ud = new Int8Array(8); permUnrank(epUD, 8, ud);
  const sl = new Int8Array(4); permUnrank(epS, 4, sl);
  for (let i = 0; i < 8; i++) c.ep[i] = ud[i];
  for (let i = 0; i < 4; i++) c.ep[8 + i] = sl[i] + 8;
  return c;
}

// Phase-2 moves: U, U2, U', D, D2, D', R2, L2, F2, B2 (move indices).
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P2_FACE = P2_MOVES.map((m) => (m / 3) | 0);

// Coordinate move tables.
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
const cpMove = new Uint16Array(40320 * 18);
const cpMove2 = new Uint16Array(40320 * 10);
const epUDMove2 = new Uint16Array(40320 * 10);
const epSMove2 = new Uint8Array(24 * 10);
{
  // Scratch-based table builds (no per-cell cubie clones).
  const coS = new Int8Array(8), coN = new Int8Array(8), eoS = new Int8Array(12), eoN = new Int8Array(12);
  const epS = new Int8Array(12), epN = new Int8Array(12), cpS = new Int8Array(8), cpN = new Int8Array(8);
  for (let t = 0; t < 2187; t++) {
    const base = cubieFromTwist(t); coS.set(base.co);
    for (let m = 0; m < 18; m++) { for (let to = 0; to < 8; to++) coN[to] = (coS[MOVE_CP[m][to]] + MOVE_CO[m][to]) % 3; twistMove[t * 18 + m] = twistOf(coN); }
  }
  for (let t = 0; t < 2048; t++) {
    const base = cubieFromFlip(t); eoS.set(base.eo);
    for (let m = 0; m < 18; m++) { for (let to = 0; to < 12; to++) eoN[to] = (eoS[MOVE_EP[m][to]] + MOVE_EO[m][to]) & 1; flipMove[t * 18 + m] = flipOf(eoN); }
  }
  for (let s = 0; s < 495; s++) {
    const base = cubieFromSlice(s); epS.set(base.ep);
    for (let m = 0; m < 18; m++) { for (let to = 0; to < 12; to++) epN[to] = epS[MOVE_EP[m][to]]; sliceMove[s * 18 + m] = sliceOf(epN); }
  }
  for (let r = 0; r < 40320; r++) {
    permUnrank(r, 8, cpS);
    for (let m = 0; m < 18; m++) { for (let to = 0; to < 8; to++) cpN[to] = cpS[MOVE_CP[m][to]]; cpMove[r * 18 + m] = permRank(cpN, 8); }
    for (let k = 0; k < 10; k++) cpMove2[r * 10 + k] = cpMove[r * 18 + P2_MOVES[k]];
    permUnrank(r, 8, cpS);
    for (let i = 0; i < 8; i++) epS[i] = cpS[i];
    for (let i = 8; i < 12; i++) epS[i] = i;
    for (let k = 0; k < 10; k++) { const m = P2_MOVES[k]; for (let to = 0; to < 12; to++) epN[to] = epS[MOVE_EP[m][to]]; epUDMove2[r * 10 + k] = epUDOf(epN); }
  }
  for (let r = 0; r < 24; r++) {
    const base = cubieFromG1(0, 0, r); epS.set(base.ep);
    for (let k = 0; k < 10; k++) { const m = P2_MOVES[k]; for (let to = 0; to < 12; to++) epN[to] = epS[MOVE_EP[m][to]]; epSMove2[r * 10 + k] = epSOf(epN); }
  }
}
log('move tables built');
const EP_TMP = new Int8Array(12);
function epCoordOf(ep: Int8Array): number {
  let n = 0;
  for (let i = 0; i < 12; i++) if (ep[i] < 8) EP_TMP[n++] = ep[i];
  return permRank(EP_TMP, 8);
}
function epSOrderOf(ep: Int8Array): number {
  let n = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) EP_TMP[n++] = ep[i] - 8;
  return permRank(EP_TMP, 4);
}
// epSOrder transition table: (slice, epSOrder, move) -> epSOrder.
const epSOrdMove = new Uint8Array(495 * 24 * 18);
{
  const ep = new Int8Array(12), nep = new Int8Array(12), ord = new Int8Array(4);
  for (let slice = 0; slice < 495; slice++) {
    const pos = slicePositions(slice);
    for (let es = 0; es < 24; es++) {
      permUnrank(es, 4, ord);
      ep.fill(0);
      for (let i = 0; i < 4; i++) ep[pos[i]] = 8 + ord[i];
      for (let m = 0; m < 18; m++) {
        const perm = MOVE_EP[m];
        for (let to = 0; to < 12; to++) nep[to] = ep[perm[to]];
        epSOrdMove[(slice * 24 + es) * 18 + m] = epSOrderOf(nep);
      }
    }
  }
}
// epCoord transition memo: (slice, epCoord, move) -> epCoord, hash-cached.
const EC_SIZE = 1 << 22;
const EC_KEY = new Int32Array(EC_SIZE).fill(-1);
const EC_VAL = new Uint16Array(EC_SIZE);
const EC_EP = new Int8Array(12), EC_NEP = new Int8Array(12), EC_ORD = new Int8Array(8);
function epCoordMove(slice: number, epCoord: number, m: number): number {
  const key = (slice * 40320 + epCoord) * 18 + m;
  let slot = Math.imul(key, 2654435761) >>> 0 & (EC_SIZE - 1);
  while (EC_KEY[slot] !== -1 && EC_KEY[slot] !== key) slot = (slot + 1) & (EC_SIZE - 1);
  if (EC_KEY[slot] === key) return EC_VAL[slot];
  const pos = slicePositions(slice);
  const inSlice = new Set(pos);
  permUnrank(epCoord, 8, EC_ORD);
  let ui = 0;
  for (let i = 0; i < 12; i++) EC_EP[i] = inSlice.has(i) ? 8 : EC_ORD[ui++];
  const perm = MOVE_EP[m];
  for (let to = 0; to < 12; to++) EC_NEP[to] = EC_EP[perm[to]];
  const v = epCoordOf(EC_NEP);
  EC_KEY[slot] = key; EC_VAL[slot] = v;
  return v;
}


// ---------------------------------------------------------- pruning tables
function bfsPair(sizeA: number, sizeB: number, movesA: Uint16Array | Uint8Array, movesB: Uint16Array | Uint8Array, nMoves: number, capDepth = 255): Uint8Array {
  const total = sizeA * sizeB;
  const dist = new Uint8Array(total).fill(255);
  const scaledA = new Int32Array(sizeA * nMoves);
  for (let i = 0; i < scaledA.length; i++) scaledA[i] = movesA[i] * sizeB;
  dist[0] = 0;
  const queue = new Int32Array(total);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  let d = 0;
  while (head < tail) {
    d++;
    if (d > capDepth) break;
    const levelEnd = tail;
    for (; head < levelEnd; head++) {
      const s = queue[head];
      const a = (s / sizeB) | 0, b = s - a * sizeB;
      const aBase = a * nMoves, bBase = b * nMoves;
      for (let m = 0; m < nMoves; m++) {
        const ns = scaledA[aBase + m] + movesB[bBase + m];
        if (dist[ns] === 255) { dist[ns] = d; queue[tail++] = ns; }
      }
    }
  }
  if (capDepth < 255) for (let i = 0; i < total; i++) if (dist[i] === 255) dist[i] = capDepth;
  return dist;
}
const hTS = bfsPair(2187, 495, twistMove, sliceMove, 18);
const hFS = bfsPair(2048, 495, flipMove, sliceMove, 18);
const hTF = bfsPair(2187, 2048, twistMove, flipMove, 18);
const hCP = bfsPair(40320, 24, cpMove2, epSMove2, 10);
const hEP = bfsPair(40320, 24, epUDMove2, epSMove2, 10);
const hCPmin = new Uint8Array(40320);
for (let cp = 0; cp < 40320; cp++) { let mn = 99; for (let s = 0; s < 24; s++) { const v = hCP[cp * 24 + s]; if (v < mn) mn = v; } hCPmin[cp] = mn; }
// Total-distance lower bound: moves needed to solve corner permutation and
// slice positions together (a projection of the full cube distance).
const USE_HCS = false;
const hCS = USE_HCS ? bfsPair(40320, 495, cpMove, sliceMove, 18, 255) : new Uint8Array(0);
log('pruning tables built');
// Pattern database over (flip, slice, slice-edge order): a projection of
// the full cube distance, capped at depth 11.
const USE_PDB = false;
const PDB_CAP = 11;
const pdbFSE = USE_PDB ? new Uint8Array(2048 * 495 * 24).fill(PDB_CAP) : new Uint8Array(0);
if (USE_PDB) {
  const flipScaled = new Int32Array(2048 * 18);
  for (let i = 0; i < flipScaled.length; i++) flipScaled[i] = flipMove[i] * 11880;
  const sliceScaled = new Int32Array(495 * 18);
  for (let i = 0; i < sliceScaled.length; i++) sliceScaled[i] = sliceMove[i] * 24;
  pdbFSE[0] = 0;
  let frontier = new Int32Array(1024); frontier[0] = 0;
  let fCount = 1;
  for (let d = 1; d <= PDB_CAP; d++) {
    let next = new Int32Array(Math.max(1024, fCount * 4));
    let nCount = 0;
    for (let i = 0; i < fCount; i++) {
      const idx = frontier[i];
      const es = idx % 24;
      const tmp = (idx - es) / 24;
      const sl = tmp % 495;
      const fl = (tmp - sl) / 495;
      const flB = fl * 18, slB = sl * 18, esB = (sl * 24 + es) * 18;
      for (let m = 0; m < 18; m++) {
        const ns = flipScaled[flB + m] + sliceScaled[slB + m] + epSOrdMove[esB + m];
        if (pdbFSE[ns] === PDB_CAP) {
          pdbFSE[ns] = d;
          if (nCount === next.length) { const grown = new Int32Array(next.length * 2); grown.set(next); next = grown; }
          next[nCount++] = ns;
        }
      }
    }
    frontier = next; fCount = nCount;
  }
 
}
const h1 = (twist: number, flip: number, slice: number) => Math.max(hTS[twist * 495 + slice], hFS[flip * 495 + slice], hTF[twist * 2048 + flip]);
// Child heuristic tables: h-value of the child state per (coords, move),
// so child generation needs three lookups instead of move+heuristic pairs.
const hTSChild = new Uint8Array(2187 * 495 * 18);
for (let tw = 0; tw < 2187; tw++) for (let sl = 0; sl < 495; sl++) {
  const base = (tw * 495 + sl) * 18, twB = tw * 18, slB = sl * 18;
  for (let m = 0; m < 18; m++) hTSChild[base + m] = hTS[twistMove[twB + m] * 495 + sliceMove[slB + m]];
}
const hFSChild = new Uint8Array(2048 * 495 * 18);
for (let fl = 0; fl < 2048; fl++) for (let sl = 0; sl < 495; sl++) {
  const base = (fl * 495 + sl) * 18, flB = fl * 18, slB = sl * 18;
  for (let m = 0; m < 18; m++) hFSChild[base + m] = hFS[flipMove[flB + m] * 495 + sliceMove[slB + m]];
}
const h2 = (cp: number, epUD: number, epS: number) => Math.max(hCP[cp * 24 + epS], hEP[epUD * 24 + epS]);

// ------------------------------------------- meet-in-the-middle (phase 2)
const MITM_SIZE = 1 << 23;
const mitmKeys = new Float64Array(MITM_SIZE);
const mitmDist = new Int8Array(MITM_SIZE).fill(-1);
const mitmKey = (cp: number, epUD: number, epS: number) => (cp * 40320 + epUD) * 24 + epS;
function mitmSlot(key: number): number {
  const lo = key % 4294967296, hi = Math.floor(key / 4294967296);
  let h = (Math.imul(lo, 2654435761) ^ Math.imul(hi, 2246822519)) >>> 0;
  h &= MITM_SIZE - 1;
  while (mitmDist[h] !== -1 && mitmKeys[h] !== key) h = (h + 1) & (MITM_SIZE - 1);
  return h;
}
const mitmLookup = (cp: number, epUD: number, epS: number) => mitmDist[mitmSlot(mitmKey(cp, epUD, epS))];
{
  // BFS from the solved G1 state over all phase-2 moves; the hash table
  // itself dedupes states, so the frontier is just newly found keys.
  let frontier = new Float64Array(1024);
  let fCount = 0;
  const s0 = mitmSlot(0); mitmDist[s0] = 0; mitmKeys[s0] = 0;
  frontier[fCount++] = 0;
  for (let d = 1; d <= MITM_DEPTH; d++) {
    let next = new Float64Array(Math.max(1024, fCount * 4));
    let nCount = 0;
    for (let i = 0; i < fCount; i++) {
      const key = frontier[i];
      const epS = key % 24;
      const tmp = (key - epS) / 24;
      const epUD = tmp % 40320;
      const cp = (tmp - epUD) / 40320;
      const cpB = cp * 10, epB = epUD * 10, mpB = epS * 10;
      for (let k = 0; k < 10; k++) {
        const nKey = (cpMove2[cpB + k] * 40320 + epUDMove2[epB + k]) * 24 + epSMove2[mpB + k];
        const slot = mitmSlot(nKey);
        if (mitmDist[slot] === -1) {
          mitmDist[slot] = d; mitmKeys[slot] = nKey;
          if (nCount === next.length) { const grown = new Float64Array(next.length * 2); grown.set(next); next = grown; }
          next[nCount++] = nKey;
        }
      }
    }
    frontier = next; fCount = nCount;
    log('mitm depth', d, 'frontier', fCount);
  }
}
function mitmReconstruct(cp: number, epUD: number, epS: number): number[] {
  const moves: number[] = [];
  let d = mitmLookup(cp, epUD, epS);
  while (d > 0) {
    let advanced = false;
    for (let k = 0; k < 10; k++) {
      const ncp = cpMove2[cp * 10 + k], nep = epUDMove2[epUD * 10 + k], nmp = epSMove2[epS * 10 + k];
      if (mitmLookup(ncp, nep, nmp) === d - 1) { moves.push(P2_MOVES[k]); cp = ncp; epUD = nep; epS = nmp; d--; advanced = true; break; }
    }
    if (!advanced) break; // cannot happen for a table state
  }
  return moves;
}

// ------------------------------------------------------------------ search
let NODES = 0;
let LIMIT = 0;
let ABORT = false;

// Scratch child buffers for dfs2, indexed by depth (max phase-2 depth 20).
const CH_K = new Int8Array(20 * 10), CH_CP = new Uint16Array(20 * 10), CH_EP = new Uint16Array(20 * 10), CH_MP = new Uint8Array(20 * 10), CH_H = new Uint8Array(20 * 10);
function dfs2(depth: number, cp: number, epUD: number, epS: number, prevFace: number, bound: number, path: number[]): boolean {
  NODES++;
  if (NODES >= LIMIT) { ABORT = true; return false; }
  if (cp === 0 && epUD === 0 && epS === 0) return true;
  if (depth === bound) return false;
  const d = mitmDist[mitmSlot((cp * 40320 + epUD) * 24 + epS)];
  if (d >= 0) {
    if (depth + d <= bound) { for (const m of mitmReconstruct(cp, epUD, epS)) path.push(m); return true; }
    return false;
  }
  const hHere = Math.max(hCP[cp * 24 + epS], hEP[epUD * 24 + epS]);
  if (depth + hHere > bound) return false;
  const base = depth * 10;
  let n = 0;
  const cpB = cp * 10, epB = epUD * 10, mpB = epS * 10;
  for (let k = 0; k < 10; k++) {
    const face = P2_FACE[k];
    if (face === prevFace || prevFace === face + 3) continue;
    const ncp = cpMove2[cpB + k], nep = epUDMove2[epB + k], nmp = epSMove2[mpB + k];
    const nh = Math.max(hCP[ncp * 24 + nmp], hEP[nep * 24 + nmp]);
    if (depth + 1 + nh > bound) continue;
    // insertion sort by nh ascending
    let j = base + n;
    while (j > base && CH_H[j - 1] > nh) { CH_H[j] = CH_H[j - 1]; CH_K[j] = CH_K[j - 1]; CH_CP[j] = CH_CP[j - 1]; CH_EP[j] = CH_EP[j - 1]; CH_MP[j] = CH_MP[j - 1]; j--; }
    CH_H[j] = nh; CH_K[j] = k; CH_CP[j] = ncp; CH_EP[j] = nep; CH_MP[j] = nmp;
    n++;
  }
  for (let i = 0; i < n; i++) {
    const idx = base + i;
    path.push(P2_MOVES[CH_K[idx]]);
    if (dfs2(depth + 1, CH_CP[idx], CH_EP[idx], CH_MP[idx], P2_FACE[CH_K[idx]], bound, path)) return true;
    path.pop();
    if (ABORT) return false;
  }
  return false;
}
function phase2Solve(cp: number, epUD: number, epS: number, bound: number): number[] | null {
  const d0 = mitmLookup(cp, epUD, epS);
  if (d0 >= 0) return d0 <= bound ? mitmReconstruct(cp, epUD, epS) : null;
  const h0 = h2(cp, epUD, epS);
  if (h0 > bound) return null;
  for (let b = h0; b <= bound; b++) {
    const path: number[] = [];
    if (dfs2(0, cp, epUD, epS, -1, b, path)) return path;
    if (ABORT) return null;
  }
  return null;
}

// Symmetry views. A symmetry is a signed axis permutation; the view cube is
// the conjugate S C S^-1 (facelet form), so a solution in the view frame
// maps back move by move (reflections swap quarter-turn direction).
type Sym = { perm: number[]; sign: number[]; det: number };
const SYMS: Sym[] = [];
{
  const perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
  const parity = (p: number[]) => { let inv = 0; for (let i = 0; i < 3; i++) for (let j = i + 1; j < 3; j++) if (p[i] > p[j]) inv++; return inv % 2 === 0 ? 1 : -1; };
  for (const perm of perms) for (let mask = 0; mask < 8; mask++) {
    const sign = [mask & 1 ? -1 : 1, mask & 2 ? -1 : 1, mask & 4 ? -1 : 1];
    const det = parity(perm) * sign[0] * sign[1] * sign[2];
    // Proper rotations only: reflections mirror cubies, which the (cp, co)
    // orientation model cannot represent. Rotations x inverse give 48 views.
    if (det > 0) SYMS.push({ perm, sign, det });
  }
}
const symApply = (s: Sym, v: number[]) => [s.sign[0] * v[s.perm[0]], s.sign[1] * v[s.perm[1]], s.sign[2] * v[s.perm[2]]];
function symApplyInv(s: Sym, v: number[]): number[] {
  const out = [0, 0, 0];
  for (let i = 0; i < 3; i++) out[s.perm[i]] = s.sign[i] * v[i];
  return out;
}
// Cubie group product: apply Y's cubie permutation to state X (as applyMove).
function multiply(X: Cubie, Y: Cubie): Cubie {
  const r = solvedCubie();
  for (let to = 0; to < 8; to++) { const from = Y.cp[to]; r.cp[to] = X.cp[from]; r.co[to] = (X.co[from] + Y.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = Y.ep[to]; r.ep[to] = X.ep[from]; r.eo[to] = (X.eo[from] + Y.eo[to]) & 1; }
  return r;
}
const cubieSig = (c: Cubie) => `${c.cp}|${c.co}|${c.ep}|${c.eo}`;
const MOVE_BY_SIG = new Map<string, number>();
for (let m = 0; m < 18; m++) { const c = solvedCubie(); applyMove(c, m); MOVE_BY_SIG.set(cubieSig(c), m); }
// The symmetry as a cubie state: position p holds the cubie from S^-1(p),
// oriented as S rotates its stickers.
function symCubie(s: Sym): Cubie {
  const c = solvedCubie();
  const cornerAt = new Map(CORNER_POS.map((p, i) => [p.join(','), i]));
  const edgeAt = new Map(EDGE_POS.map((p, i) => [p.join(','), i]));
  const eq = (a: number[], b: number[]) => a[0] === b[0] && a[1] === b[1] && a[2] === b[2];
  for (let i = 0; i < 8; i++) {
    const home = symApplyInv(s, CORNER_POS[i]);
    const j = cornerAt.get(home.join(','))!;
    c.cp[i] = j;
    const primary = symApply(s, [0, CORNER_POS[j][1], 0]);
    c.co[i] = CORNER_FL[i].findIndex((fl) => eq(FACELET_NORM[fl], primary));
  }
  for (let i = 0; i < 12; i++) {
    const home = symApplyInv(s, EDGE_POS[i]);
    const j = edgeAt.get(home.join(','))!;
    c.ep[i] = j;
    const primary = symApply(s, FACELET_NORM[EDGE_FL[j][0]]);
    c.eo[i] = eq(FACELET_NORM[EDGE_FL[i][0]], primary) ? 0 : 1;
  }
  return c;
}
type SymView = { sc: Cubie; scInv: Cubie; moveBack: number[] };
const SYM_VIEWS: SymView[] = SYMS.map((s) => {
  const sc = symCubie(s);
  const scInv = inverseCubie(sc);
  const moveBack: number[] = [];
  for (let m = 0; m < 18; m++) {
    const mc = solvedCubie(); applyMove(mc, m);
    const conj = multiply(multiply(scInv, mc), sc);
    moveBack.push(MOVE_BY_SIG.get(cubieSig(conj))!);
  }
  return { sc, scInv, moveBack };
});
function conjugate(cube: Cubie, sv: SymView): Cubie {
  return multiply(multiply(sv.sc, cube), sv.scInv);
}

type View = {
  cube: Cubie;
  toOriginal: (moves: number[]) => number[];
  h1root: number;
  minF: number;
  exhausted: boolean;
  d1cap: number;
  nextSlice: number;
  priceCache: Map<number, { len: number; sol: number[] | null; bound: number }>;
};
// Views related by a UD-axis rotation have isomorphic phase-1 trees and
// equal phase-2 distances (G1 is UD-rotation invariant), so keep one
// representative per UD-rotation class.
const UD_ROT_VIEWS: SymView[] = SYMS.map((s, i) => ({ s, i })).filter(({ s }) => s.perm[1] === 1 && s.sign[1] === 1).map(({ i }) => SYM_VIEWS[i]);
function viewSignature(vc: Cubie): string {
  let best = '';
  for (const sv of UD_ROT_VIEWS) {
    const rc = conjugate(vc, sv);
    const sig = [twistOf(rc.co), flipOf(rc.eo), sliceOf(rc.ep), cpOf(rc), epCoordOf(rc.ep), epSOrderOf(rc.ep)].join(',');
    if (best === '' || sig < best) best = sig;
  }
  return best;
}
function buildViews(cube: Cubie): View[] {
  const views: View[] = [];
  const seen = new Set<string>();
  const inv = inverseCubie(cube);
  for (const sv of SYM_VIEWS) {
    for (const useInv of [false, true]) {
      const vc = conjugate(useInv ? inv : cube, sv);
      const sig = viewSignature(vc);
      if (seen.has(sig)) continue;
      seen.add(sig);
      const toOriginal = (moves: number[]) => {
        let ms = moves.map((m) => sv.moveBack[m]);
        if (useInv) ms = ms.reverse().map(invMove);
        return ms;
      };
      views.push({ cube: vc, toOriginal, h1root: h1(twistOf(vc.co), flipOf(vc.eo), sliceOf(vc.ep)), minF: 999, exhausted: false, d1cap: 12, nextSlice: 700000, priceCache: new Map() });
    }
  }
  views.sort((a, b) => a.h1root - b.h1root);
  return views;
}
// Views sharing root (twist, flip, slice, cp) have identical phase-1 trees;
// enumerate once per class and price endpoints in every member frame.
type ViewClass = {
  rep: View;
  members: View[];
  d1cap: number;
  nextSlice: number;
  exhausted: boolean;
  rTwist: number; rFlip: number; rSlice: number; rCp: number; rEpCoord: number; rEpS: number;
  memberCps: number[];
};
function buildClasses(views: View[]): ViewClass[] {
  const byKey = new Map<string, ViewClass>();
  for (const v of views) {
    const rTwist = twistOf(v.cube.co), rFlip = flipOf(v.cube.eo), rSlice = sliceOf(v.cube.ep), rCp = cpOf(v.cube);
    const key = `${rTwist},${rFlip},${rSlice}`;
    let cls = byKey.get(key);
    if (!cls) {
      cls = { rep: v, members: [], d1cap: 12, nextSlice: 700000, exhausted: false, rTwist, rFlip, rSlice, rCp, rEpCoord: epCoordOf(v.cube.ep), rEpS: epSOrderOf(v.cube.ep), memberCps: [] };
      byKey.set(key, cls);
    }
    cls.members.push(v);
    cls.memberCps.push(rCp);
  }
  return [...byKey.values()];
}

type SolveState = { best: number; bestSol: number[] | null };
let CUBE_LIMIT = 0;
// Module scratch for the search (single-threaded).
const P1_PATH = new Int8Array(32);
let EP_VIEW: View | null = null;
let EP_STATE: SolveState | null = null;
let EP_D1 = 0;
let EP_ORIGINAL: Cubie | null = null;
const CH1_M = new Int8Array(32 * 18), CH1_H = new Uint8Array(32 * 18), CH1_S = new Int8Array(32 * 18), CH1_CNT = new Int8Array(32 * 24), CH1_K = new Uint8Array(32 * 18), CH1_K2 = new Uint8Array(32 * 18);
// Phase-1 level enumeration: for each phase-1 depth d1, enumerate G1
// endpoints with a transposition table, then price endpoints in lower-bound
// order against the current best total. Pruning: depth + h1 <= d1 and
// depth + LB < best (LB = max(h1, hCS)).
const TT_SIZE = 1 << 21;
const TT_A = new Uint32Array(TT_SIZE), TT_B = new Uint32Array(TT_SIZE), TT_C = new Uint32Array(TT_SIZE);
const TT_DEPTH = new Int8Array(TT_SIZE);
const TT_GEN = new Int32Array(TT_SIZE);
let TT_CUR = 0;
// Branch-and-bound over phase-1 paths: prune depth + LB >= best, price G1
// endpoints on encounter (phase-2 search is complete to its bound, so paths
// never need to expand past G1), transposition table across the whole call.
const EP_REPLAY_A = new Int8Array(12), EP_REPLAY_B = new Int8Array(12);
let EP_CLASS: ViewClass | null = null;
function priceEndpointB(view: View, cp: number, epUD: number, epS: number, depth: number): void {
  const state = EP_STATE!;
  const bound = state.best - 1 - depth;
  if (bound < 0) return;
  const key = (cp * 40320 + epUD) * 24 + epS;
  const hit = view.priceCache.get(key);
  let sol2: number[] | null;
  if (hit && (hit.sol ? hit.len <= bound : bound <= hit.bound)) {
    sol2 = hit.sol;
  } else {
    sol2 = phase2Solve(cp, epUD, epS, bound);
    if (ABORT) return; // incomplete pricing: do not cache, unwind
    view.priceCache.set(key, { len: sol2 ? sol2.length : 99, sol: sol2, bound });
  }
  if (sol2) {
    const path = Array.from(P1_PATH.subarray(0, depth));
    const cand = simplify(view.toOriginal(simplify([...path, ...sol2])));
    if (cand.length < state.best && verifySolution(EP_ORIGINAL!, cand)) {
      state.best = cand.length;
      state.bestSol = cand;
    }
  }
}
function dfsB(depth: number, twist: number, flip: number, slice: number, cp: number, epCoord: number, epSNow: number, prevFace: number): void {
  NODES++;
  if (NODES >= LIMIT) { ABORT = true; return; }
  const state = EP_STATE!;
  if (depth >= 7) {
    const keyA = twist * 2048 + flip;
    const keyB = slice * 40320 + cp;
    const keyC = (epCoord * 24 + epSNow) * 7 + (prevFace + 1);
    let slot = (Math.imul(keyA, 2654435761) ^ Math.imul(keyB, 2246822519) ^ Math.imul(keyC, 3266489917)) >>> 0 & (TT_SIZE - 1);
    while (TT_GEN[slot] === TT_CUR && (TT_A[slot] !== keyA || TT_B[slot] !== keyB || TT_C[slot] !== keyC)) slot = (slot + 1) & (TT_SIZE - 1);
    if (TT_GEN[slot] === TT_CUR && TT_DEPTH[slot] <= depth) return;
    TT_GEN[slot] = TT_CUR; TT_A[slot] = keyA; TT_B[slot] = keyB; TT_C[slot] = keyC; TT_DEPTH[slot] = depth;
  }
  if (twist === 0 && flip === 0 && slice === 0) {
    NODES += 6;
    for (let mi = 0; mi < EP_CLASS!.members.length; mi++) {
      const member = EP_CLASS!.members[mi];
      let epUD: number, epS: number, mCp: number;
      if (member === EP_CLASS!.rep) {
        epUD = epCoord; epS = epSNow; mCp = cp; // in G1 the UD edges occupy positions 0..7
      } else {
        mCp = EP_CLASS!.memberCps[mi];
        EP_REPLAY_A.set(member.cube.ep);
        let src = EP_REPLAY_A, dst = EP_REPLAY_B;
        for (let i = 0; i < depth; i++) {
          const perm = MOVE_EP[P1_PATH[i]];
          for (let to = 0; to < 12; to++) dst[to] = src[perm[to]];
          const tmp = src; src = dst; dst = tmp;
          mCp = cpMove[mCp * 18 + P1_PATH[i]];
        }
        epUD = epUDOf(src); epS = epSOf(src);
      }
      const d = mitmDist[mitmSlot((mCp * 40320 + epUD) * 24 + epS)];
      const lb = d >= 0 ? d : Math.max(hCP[mCp * 24 + epS], hEP[epUD * 24 + epS]);
      if (depth + lb < member.minF) member.minF = depth + lb;
      if (depth + lb < state.best) {
        priceEndpointB(member, mCp, epUD, epS, depth);
        if (ABORT) return;
        if (EP_FIRST && state.best < 25) { EP_FOUND = true; return; }
      }
    }
    return; // phase-2 pricing covers all continuations within G1
  }
  const tB = twist * 18, fB = flip * 18, sB = slice * 18, cB = cp * 18;
  const base = depth * 18;
  const cntBase = depth * 24;
  for (let i = 0; i < 24; i++) CH1_CNT[cntBase + i] = 0;
  let n = 0;
  const tsB = (twist * 495 + slice) * 18, fsB = (flip * 495 + slice) * 18;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace || prevFace === face + 3) continue;
    const hTFv = hTF[twistMove[tB + m] * 2048 + flipMove[fB + m]];
    if (depth + 1 + hTFv > EP_D1CAP) continue;
    const hTSv = hTSChild[tsB + m];
    if (depth + 1 + hTSv > EP_D1CAP) continue;
    const hFSv = hFSChild[fsB + m];
    if (depth + 1 + hFSv > EP_D1CAP) continue;
    const nh1 = Math.max(hTFv, hTSv, hFSv);
    let nlb = nh1;
    if (USE_PDB || USE_HCS) {
      const ns = sliceMove[sB + m];
      if (USE_PDB) {
        const plb = pdbFSE[(flipMove[fB + m] * 495 + ns) * 24 + epSOrdMove[(slice * 24 + epSNow) * 18 + m]];
        if (plb > nlb) nlb = plb;
      }
      if (USE_HCS) {
        const clb = hCS[cpMove[cB + m] * 495 + ns];
        if (clb > nlb) nlb = clb;
      }
    }
    if (depth + 1 + nlb >= state.best) continue;
    CH1_M[base + n] = m; CH1_H[base + n] = nlb; CH1_K[base + n] = hCPmin[cpMove[cB + m]]; CH1_CNT[cntBase + nlb]++;
    n++;
  }
  let pos = 0;
  const starts = new Int32Array(24);
  for (let v = 0; v < 24; v++) { const c = CH1_CNT[cntBase + v]; CH1_CNT[cntBase + v] = pos; starts[v] = pos; pos += c; }
  for (let i = 0; i < n; i++) { const v = CH1_H[base + i]; const p = CH1_CNT[cntBase + v]++; CH1_S[base + p] = CH1_M[base + i]; CH1_K2[base + p] = CH1_K[base + i]; }
  for (let v = 0; v < 24; v++) {
    const s0 = base + starts[v], s1 = base + CH1_CNT[cntBase + v];
    for (let i = s0 + 1; i < s1; i++) {
      const mv = CH1_S[i], kv = CH1_K2[i];
      let j = i - 1;
      while (j >= s0 && CH1_K2[j] > kv) { CH1_S[j + 1] = CH1_S[j]; CH1_K2[j + 1] = CH1_K2[j]; j--; }
      CH1_S[j + 1] = mv; CH1_K2[j + 1] = kv;
    }
  }
  for (let i = 0; i < n; i++) {
    const m = CH1_S[base + i];
    P1_PATH[depth] = m;
    dfsB(depth + 1, twistMove[tB + m], flipMove[fB + m], sliceMove[sB + m], cpMove[cB + m], epCoordMove(slice, epCoord, m), epSOrdMove[(slice * 24 + epSNow) * 18 + m], (m / 3) | 0);
    if (ABORT || EP_FOUND) return;
    if (state.best <= 14) return;
  }
}
let EP_FIRST = false;
let EP_FOUND = false;
let EP_D1CAP = 14;
function classSearch(cls: ViewClass, original: Cubie, sliceBudget: number, state: SolveState): void {
  LIMIT = Math.min(CUBE_LIMIT, NODES + sliceBudget);
  EP_VIEW = cls.rep; EP_CLASS = cls; EP_STATE = state; EP_ORIGINAL = original;
  ABORT = false; EP_FOUND = false; TT_CUR++;
  EP_FIRST = state.best >= 99;
  EP_D1CAP = EP_FIRST ? 14 : cls.d1cap;
  if (EP_FIRST) state.best = 25; // loose cap for the first-solution dive
  const nodesBefore = NODES;
  dfsB(0, cls.rTwist, cls.rFlip, cls.rSlice, cls.rCp, cls.rEpCoord, cls.rEpS, -1);
  if (EP_FIRST && state.best >= 25) state.best = 99; // dive failed: restore
  if (!ABORT && !EP_FIRST) { if (cls.d1cap < 14) cls.d1cap++; else cls.exhausted = true; cls.nextSlice = 700000; }
  if (ABORT) cls.nextSlice = Math.min(cls.nextSlice * 2, 12000000);
  EP_FIRST = false;
}

type CubeSolver = { cube: Cubie; state: SolveState; classes: ViewClass[]; started: boolean };
function createSolver(cube: Cubie): CubeSolver {
  return { cube, state: { best: 99, bestSol: null }, classes: buildClasses(buildViews(cube)), started: false };
}
function runSolver(solver: CubeSolver, budget: number): { moves: number[]; nodes: number } {
  const { cube, state, classes } = solver;
  const startNodes = NODES;
  CUBE_LIMIT = startNodes + budget;
  LIMIT = CUBE_LIMIT;
  if (isSolved(cube)) { state.best = 0; state.bestSol = []; return { moves: [], nodes: 0 }; }
  if (!solver.started) {
    solver.started = true;
    const pass1Slice = Math.min(60000, Math.max(12000, Math.floor(budget / 16)));
    for (const cls of classes) {
      if (NODES >= CUBE_LIMIT) break;
      classSearch(cls, cube, pass1Slice, state);
      if (state.best <= 14) break;
    }
  }
  if (state.best > 14) {
    while (NODES < CUBE_LIMIT && state.best > 14) {
      let pick: ViewClass | null = null;
      let pickScore = Infinity;
      for (const cls of classes) {
        if (cls.exhausted) continue;
        const score = Math.min(...cls.members.map((m) => m.minF)) * 10 + cls.d1cap;
        if (score < pickScore) { pickScore = score; pick = cls; }
      }
      if (!pick) break;
      const before = NODES;
      classSearch(pick, cube, pick.nextSlice, state);
      if (NODES === before) break;
    }
  }
  return { moves: state.bestSol ?? [], nodes: NODES - startNodes };
}

// -------------------------------------------------------------------- main
function pointsFor(moves: number, par: number): number {
  return 200 + 800 * Math.min(1, par / Math.max(1, moves)) ** 2;
}
function gainOf(m: number): number {
  if (m <= 14) return 0;
  const parHat = Math.min(16, Math.max(14, m - 2));
  return Math.max(0, pointsFor(m - 1, parHat) - pointsFor(m, parHat));
}
function writeSolution(id: string, moves: number[]): void {
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}

const ids = readdirSync(INPUT_DIR).sort();
const cubes: { id: string; cube: Cubie | null }[] = ids.map((id) => {
  let cube: Cubie | null = null;
  try { cube = cubieFromFacelets(readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim()); } catch { cube = null; }
  return { id, cube };
});
const bestMoves: (number[] | null)[] = cubes.map(() => null);
const solvers: (CubeSolver | null)[] = cubes.map(({ cube }) => (cube ? createSolver(cube) : null));
const PROBE = 200000;
let totalUsed = 0;
cubes.forEach(({ id, cube }, i) => {
  if (!cube) { writeSolution(id, []); return; }
  const r = runSolver(solvers[i]!, PROBE);
  totalUsed += r.nodes;
  bestMoves[i] = r.moves;
  writeSolution(id, r.moves);
  log(id, 'probe', r.moves.length, 'moves, nodes', r.nodes);
});
for (let round = 0; round < 3; round++) {
  const weights = cubes.map(({ cube }, i) => {
    if (!cube || !bestMoves[i]) return 0;
    const m = bestMoves[i]!.length;
    return gainOf(m) * Math.min(Math.max(m - 14, 0), 5);
  });
  const wSum = weights.reduce((a, b) => a + b, 0);
  const poolLeft = POOL - totalUsed;
  if (wSum <= 0 || poolLeft <= 200000) break;
  cubes.forEach(({ id, cube }, i) => {
    if (!cube || weights[i] <= 0) return;
    const budget = Math.floor(poolLeft * weights[i] / wSum);
    if (budget < 50000) return;
    const r = runSolver(solvers[i]!, budget);
    totalUsed += r.nodes;
    if (r.moves.length && (!bestMoves[i] || r.moves.length < bestMoves[i]!.length)) {
      bestMoves[i] = r.moves;
      writeSolution(id, r.moves);
    }
    log(id, 'round', round, 'budget', budget, '->', r.moves.length, 'moves, nodes', r.nodes, 'totalUsed', totalUsed);
  });
}
log('done, total nodes', totalUsed);
