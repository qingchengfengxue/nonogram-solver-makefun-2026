// Nonogram solver — deterministic line solving + constraint propagation + DFS.
// Pure JavaScript in a .ts file (only erasable-type-syntax-free code), Node builtins only.
// Usage (bounty harness): node /bot/main.ts
//   reads  /input/i001 .. /input/i010 / puzzle.txt
//   writes /output/<id>/solution.txt
// No time, no randomness, no environment access: every decision is a function
// of the puzzle itself, so two runs on the same input are byte-identical.
//
// Algorithm (see README.md for the full description):
//   1. Exact line solver: forward/backward DP over a line. It never enumerates
//      placements; it computes, for every cell, whether a filled / empty value
//      occurs in *some* placement consistent with the known cells, and forces
//      the cells that occur in only one way.  O(n * k) per line, with reusable
//      scratch buffers (no allocation in the hot loop).
//   2. Propagation: a worklist re-solves only the rows/columns touched by a
//      change, until a fixpoint, a contradiction, or a solved grid. A DFS
//      child only re-solves the lines its branch actually touched.
//   3. Search: pick the most constrained line (fewest unknowns, then fewest
//      placements by capped DP count). If it has few placements, branch over
//      its placements; otherwise branch on a single cell of that line.
//      Depth-first, deterministic order. Node budget (not wall time) bounds
//      the search.

const fs = require("fs");
const path = require("path");

const UNKNOWN = 2;
const EMPTY = 0;
const FILLED = 1;

// Per-puzzle deterministic search budget, counted in DFS nodes (not seconds).
const MAX_NODES_PER_PUZZLE = 2000;
// Branch over whole-line placements only when the line has at most this
// many placements; above it, branch on a single cell instead.
const MAX_LINE_BRANCH = 32;
// DP placement counts are capped here; anything above the cap is "many".
const COUNT_CAP = 64;
// Only this many most-constrained lines get their placement count measured
// when choosing a branch; the rest are ranked by unknown-cell count alone.
const COUNT_CANDIDATES = 8;

// Scratch buffers shared by all line operations of one puzzle.
// Max line length is 70 and max clue count is 70, so (71+1)^2 is ample.
const SCRATCH_SIZE = 72 * 72;
function makeScratch() {
  return {
    pref: new Uint8Array(SCRATCH_SIZE),
    suff: new Uint8Array(SCRATCH_SIZE),
    cnt: new Int32Array(SCRATCH_SIZE),
    diff: new Int32Array(72),
    emptyPref: new Int32Array(72),
  };
}

// ---------------------------------------------------------------------------
// Line solver
// ---------------------------------------------------------------------------

function runsMatch(line, n, clues) {
  let ci = 0;
  let run = 0;
  for (let i = 0; i < n; i++) {
    if (line[i] === FILLED) run++;
    else if (run) {
      if (ci >= clues.length || clues[ci] !== run) return false;
      ci++; run = 0;
    }
  }
  if (run) {
    if (ci >= clues.length || clues[ci] !== run) return false;
    ci++;
  }
  return ci === clues.length;
}

// Solve one line in place. `line` holds UNKNOWN/EMPTY/FILLED (length n),
// `clues` is the clue list with "0" already normalised to [].
// Returns -1 (inconsistent), 0 (no change) or 1 (changed).
function solveLine(line, n, clues, sc) {
  const m = clues.length;
  // Fast path: a fully known line only needs a run check, not the DP.
  let hasUnknown = false;
  for (let i = 0; i < n; i++) if (line[i] === UNKNOWN) { hasUnknown = true; break; }
  if (!hasUnknown) return runsMatch(line, n, clues) ? 0 : -1;

  if (m === 0) {
    let changed = 0;
    for (let i = 0; i < n; i++) {
      if (line[i] === FILLED) return -1;
      if (line[i] === UNKNOWN) { line[i] = EMPTY; changed = 1; }
    }
    return changed;
  }

  const stride = m + 1;
  const size = (n + 1) * stride;
  const pref = sc.pref, suff = sc.suff, emptyPref = sc.emptyPref;
  pref.fill(0, 0, size);
  suff.fill(0, 0, size);
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
  const blockOk = (s, c) => emptyPref[s + c] - emptyPref[s] === 0;

  // pref[i][j]: first i cells use the first j clues and end in a gap.
  pref[0] = 1;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= m; j++) {
      if (!pref[i * stride + j]) continue;
      if (line[i] !== FILLED) pref[(i + 1) * stride + j] = 1;
      if (j < m) {
        const c = clues[j];
        if (i + c <= n && blockOk(i, c)) {
          if (i + c === n) pref[n * stride + (j + 1)] = 1;
          else if (line[i + c] !== FILLED) pref[(i + c + 1) * stride + (j + 1)] = 1;
        }
      }
    }
  }
  if (!pref[n * stride + m]) return -1;

  // suff[i][j]: cells i..n-1 use clues j..m-1, starting in a gap.
  suff[n * stride + m] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = m; j >= 0; j--) {
      let ok = 0;
      if (line[i] !== FILLED && suff[(i + 1) * stride + j]) ok = 1;
      if (!ok && j < m) {
        const c = clues[j];
        if (i + c <= n && blockOk(i, c)) {
          if (i + c === n) { if (j + 1 === m) ok = 1; }
          else if (line[i + c] !== FILLED && suff[(i + c + 1) * stride + (j + 1)]) ok = 1;
        }
      }
      suff[i * stride + j] = ok;
    }
  }
  if (!suff[0]) return -1;

  // canFill[p]: some placement has cell p filled (range-marked per block).
  const diff = sc.diff;
  diff.fill(0, 0, n + 1);
  for (let j = 0; j < m; j++) {
    const c = clues[j];
    for (let s = 0; s + c <= n; s++) {
      if (!pref[s * stride + j]) continue;
      if (!blockOk(s, c)) continue;
      let after = 0;
      if (s + c === n) after = j + 1 === m ? 1 : 0;
      else if (line[s + c] !== FILLED && suff[(s + c + 1) * stride + (j + 1)]) after = 1;
      if (after) { diff[s]++; diff[s + c]--; }
    }
  }

  let changed = 0;
  let running = 0;
  for (let p = 0; p < n; p++) {
    running += diff[p];
    const canFill = running > 0;
    let canEmpty = false;
    if (line[p] !== FILLED) {
      for (let j = 0; j <= m; j++) {
        // Prefix up to p with j clues: either it ends in a gap (pref),
        // or clue j-1 ends exactly at p (its separator is cell p itself).
        // The second case is invisible to pref, which only records gap
        // states after a block + its separator, so check it explicitly.
        let pre = pref[p * stride + j] ? 1 : 0;
        if (!pre && j > 0) {
          const c = clues[j - 1];
          const s = p - c;
          if (s >= 0 && pref[s * stride + (j - 1)] && blockOk(s, c)) pre = 1;
        }
        if (pre && suff[(p + 1) * stride + j]) { canEmpty = true; break; }
      }
    }
    if (!canFill && !canEmpty) return -1;
    if (canFill && !canEmpty && line[p] !== FILLED) { line[p] = FILLED; changed = 1; }
    else if (canEmpty && !canFill && line[p] !== EMPTY) { line[p] = EMPTY; changed = 1; }
  }
  return changed;
}

// Count placements of a line, capped at COUNT_CAP. 0 means inconsistent.
function countPlacements(line, n, clues, sc) {
  const m = clues.length;
  if (m === 0) {
    for (let i = 0; i < n; i++) if (line[i] === FILLED) return 0;
    return 1;
  }
  const stride = m + 1;
  const size = (n + 1) * stride;
  const cnt = sc.cnt, emptyPref = sc.emptyPref;
  cnt.fill(0, 0, size);
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
  cnt[0] = 1;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= m; j++) {
      const v = cnt[i * stride + j];
      if (!v) continue;
      if (line[i] !== FILLED) {
        const k = (i + 1) * stride + j;
        cnt[k] = Math.min(COUNT_CAP, cnt[k] + v);
      }
      if (j < m) {
        const c = clues[j];
        if (i + c <= n && emptyPref[i + c] - emptyPref[i] === 0) {
          let next;
          if (i + c === n) next = n * stride + (j + 1);
          else if (line[i + c] !== FILLED) next = (i + c + 1) * stride + (j + 1);
          else continue;
          cnt[next] = Math.min(COUNT_CAP, cnt[next] + v);
        }
      }
    }
  }
  return cnt[n * stride + m];
}

// Enumerate the placements of a line (at most `limit` of them), in
// deterministic leftmost-first order. Caller guarantees count <= limit.
function enumeratePlacements(line, n, clues, limit, sc) {
  const m = clues.length;
  const stride = m + 1;
  const size = (n + 1) * stride;
  const pref = sc.pref, suff = sc.suff, emptyPref = sc.emptyPref;
  pref.fill(0, 0, size);
  suff.fill(0, 0, size);
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
  const blockOk = (s, c) => emptyPref[s + c] - emptyPref[s] === 0;
  pref[0] = 1;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= m; j++) {
      if (!pref[i * stride + j]) continue;
      if (line[i] !== FILLED) pref[(i + 1) * stride + j] = 1;
      if (j < m) {
        const c = clues[j];
        if (i + c <= n && blockOk(i, c)) {
          if (i + c === n) pref[n * stride + (j + 1)] = 1;
          else if (line[i + c] !== FILLED) pref[(i + c + 1) * stride + (j + 1)] = 1;
        }
      }
    }
  }
  suff[n * stride + m] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = m; j >= 0; j--) {
      let ok = 0;
      if (line[i] !== FILLED && suff[(i + 1) * stride + j]) ok = 1;
      if (!ok && j < m) {
        const c = clues[j];
        if (i + c <= n && blockOk(i, c)) {
          if (i + c === n) { if (j + 1 === m) ok = 1; }
          else if (line[i + c] !== FILLED && suff[(i + c + 1) * stride + (j + 1)]) ok = 1;
        }
      }
      suff[i * stride + j] = ok;
    }
  }

  const out = [];
  const cur = new Uint8Array(n);
  function rec(j, pos) {
    if (out.length >= limit) return;
    if (j === m) {
      for (let i = pos; i < n; i++) cur[i] = EMPTY;
      out.push(Uint8Array.from(cur));
      return;
    }
    const c = clues[j];
    for (let s = pos; s + c <= n; s++) {
      if (!pref[s * stride + j]) continue;
      if (!blockOk(s, c)) continue;
      let next;
      if (s + c === n) {
        if (j + 1 !== m) continue;
        next = n;
      } else {
        if (line[s + c] === FILLED) continue;
        if (!suff[(s + c + 1) * stride + (j + 1)]) continue;
        next = s + c + 1;
      }
      for (let i = pos; i < s; i++) cur[i] = EMPTY;
      for (let i = s; i < s + c; i++) cur[i] = FILLED;
      if (s + c < n) cur[s + c] = EMPTY;
      rec(j + 1, next);
      if (out.length >= limit) return;
    }
  }
  if (m === 0) {
    cur.fill(EMPTY);
    out.push(Uint8Array.from(cur));
  } else {
    rec(0, 0);
  }
  return out;
}

// ---------------------------------------------------------------------------
// Puzzle solver
// ---------------------------------------------------------------------------

function solvePuzzle(width, height, rowClues, colClues) {
  const W = width, H = height;
  const grid = new Uint8Array(W * H).fill(UNKNOWN);
  const sc = makeScratch();
  const state = { nodes: 0, aborted: false };
  const lineBuf = new Uint8Array(Math.max(W, H));
  const outBuf = new Uint8Array(Math.max(W, H));

  function readLine(isRow, idx, buf) {
    if (isRow) {
      for (let i = 0; i < W; i++) buf[i] = grid[idx * W + i];
      return W;
    }
    for (let i = 0; i < H; i++) buf[i] = grid[i * W + idx];
    return H;
  }
  function writeLine(isRow, idx, buf, n) {
    const changed = [];
    if (isRow) {
      for (let i = 0; i < n; i++) {
        if (grid[idx * W + i] !== buf[i]) { grid[idx * W + i] = buf[i]; changed.push(i); }
      }
    } else {
      for (let i = 0; i < n; i++) {
        if (grid[i * W + idx] !== buf[i]) { grid[i * W + idx] = buf[i]; changed.push(i); }
      }
    }
    return changed;
  }

  // Propagate to a fixpoint, starting from `initial` line ids (or all
  // lines when initial is null). Returns false on contradiction.
  function propagate(initial) {
    const total = H + W;
    const inQueue = new Uint8Array(total);
    const queue = [];
    const seed = initial || null;
    if (seed) {
      for (const id of seed) if (!inQueue[id]) { queue.push(id); inQueue[id] = 1; }
    } else {
      for (let i = 0; i < total; i++) { queue.push(i); inQueue[i] = 1; }
    }
    let head = 0;
    while (head < queue.length) {
      const id = queue[head++];
      inQueue[id] = 0;
      const isRow = id < H;
      const idx = isRow ? id : id - H;
      const clues = isRow ? rowClues[idx] : colClues[idx];
      const n = readLine(isRow, idx, lineBuf);
      for (let i = 0; i < n; i++) outBuf[i] = lineBuf[i];
      const r = solveLine(outBuf, n, clues, sc);
      if (r < 0) return false;
      if (r > 0) {
        const changed = writeLine(isRow, idx, outBuf, n);
        for (const p of changed) {
          const other = isRow ? H + p : p;
          if (!inQueue[other]) { queue.push(other); inQueue[other] = 1; }
        }
      }
    }
    return true;
  }

  function isSolved() {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
    return true;
  }

  // Pick the branching line. Rank all lines by unknown count (cheap), then
  // measure placement counts only for the most constrained few. Returns
  // {isRow, idx, count, unknown} or null.
  function pickLine() {
    const cands = [];
    for (let r = 0; r < H; r++) {
      let unknown = 0;
      for (let i = 0; i < W; i++) if (grid[r * W + i] === UNKNOWN) unknown++;
      if (unknown) cands.push({ isRow: true, idx: r, unknown });
    }
    for (let c = 0; c < W; c++) {
      let unknown = 0;
      for (let i = 0; i < H; i++) if (grid[i * W + c] === UNKNOWN) unknown++;
      if (unknown) cands.push({ isRow: false, idx: c, unknown });
    }
    if (!cands.length) return null;
    cands.sort((a, b) => a.unknown - b.unknown || (a.isRow === b.isRow ? a.idx - b.idx : (a.isRow ? -1 : 1)));
    let best = null;
    const take = Math.min(COUNT_CANDIDATES, cands.length);
    for (let k = 0; k < take; k++) {
      const cand = cands[k];
      const n = readLine(cand.isRow, cand.idx, lineBuf);
      const clues = cand.isRow ? rowClues[cand.idx] : colClues[cand.idx];
      const count = countPlacements(lineBuf, n, clues, sc);
      if (count <= 1) continue;
      if (!best || count < best.count) {
        best = { isRow: cand.isRow, idx: cand.idx, count, unknown: cand.unknown };
        if (count === 2) break; // cannot do better than 2
      }
    }
    if (best) return best;
    // Every measured line had count <= 1 (propagation should have fixed
    // them); fall back to the most constrained line with a cell branch.
    const cand = cands[0];
    return { isRow: cand.isRow, idx: cand.idx, count: COUNT_CAP + 1, unknown: cand.unknown };
  }

  function dfs(initial) {
    if (state.aborted) return null;
    state.nodes++;
    if (state.nodes > MAX_NODES_PER_PUZZLE) { state.aborted = true; return null; }
    if (!propagate(initial)) return null;
    if (isSolved()) return Uint8Array.from(grid);

    const pick = pickLine();
    if (!pick) return null;
    const n = readLine(pick.isRow, pick.idx, lineBuf);
    const clues = pick.isRow ? rowClues[pick.idx] : colClues[pick.idx];
    const snapshot = Uint8Array.from(grid);

    if (pick.count <= MAX_LINE_BRANCH) {
      const placements = enumeratePlacements(lineBuf, n, clues, pick.count, sc);
      for (const pl of placements) {
        grid.set(snapshot);
        const crossing = [];
        if (pick.isRow) {
          for (let i = 0; i < n; i++) {
            if (grid[pick.idx * W + i] !== pl[i]) { grid[pick.idx * W + i] = pl[i]; crossing.push(H + i); }
          }
        } else {
          for (let i = 0; i < n; i++) {
            if (grid[i * W + pick.idx] !== pl[i]) { grid[i * W + pick.idx] = pl[i]; crossing.push(i); }
          }
        }
        const res = dfs(crossing);
        if (res) return res;
        if (state.aborted) return null;
      }
      grid.set(snapshot);
      return null;
    }

    // Single-cell fallback: first unknown cell of the chosen line.
    let cell = -1;
    for (let i = 0; i < n; i++) if (lineBuf[i] === UNKNOWN) { cell = i; break; }
    let filledTotal = 0;
    for (const c of clues) filledTotal += c;
    const tryFilledFirst = filledTotal * 2 >= n;
    const order = tryFilledFirst ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      grid.set(snapshot);
      let rowId, colId;
      if (pick.isRow) { grid[pick.idx * W + cell] = v; rowId = pick.idx; colId = H + cell; }
      else { grid[cell * W + pick.idx] = v; rowId = cell; colId = H + pick.idx; }
      const res = dfs([rowId, colId]);
      if (res) return res;
      if (state.aborted) return null;
    }
    grid.set(snapshot);
    return null;
  }

  const solution = dfs(null);
  return { solution, nodes: state.nodes, aborted: state.aborted, grid };
}

// ---------------------------------------------------------------------------
// I/O
// ---------------------------------------------------------------------------

function parseClue(line) {
  const t = line.trim();
  if (t === "" || t === "0") return [];
  return t.split(/\s+/).map((x) => parseInt(x, 10));
}

function main() {
  const inputRoot = "/input";
  const outputRoot = "/output";
  const ids = ["i001", "i002", "i003", "i004", "i005", "i006", "i007", "i008", "i009", "i010"];
  for (const id of ids) {
    const inPath = path.join(inputRoot, id, "puzzle.txt");
    const text = fs.readFileSync(inPath, "utf8");
    const lines = text.split(/\r?\n/).filter((l) => l.trim().length > 0);
    const dims = lines[0].trim().split(/\s+/).map((x) => parseInt(x, 10));
    const width = dims[0], height = dims[1];
    const rowClues = [];
    for (let r = 0; r < height; r++) rowClues.push(parseClue(lines[1 + r]));
    const colClues = [];
    for (let c = 0; c < width; c++) colClues.push(parseClue(lines[1 + height + c]));

    const result = solvePuzzle(width, height, rowClues, colClues);
    const outDir = path.join(outputRoot, id);
    fs.mkdirSync(outDir, { recursive: true });
    const outPath = path.join(outDir, "solution.txt");
    const outLines = [];
    for (let r = 0; r < height; r++) {
      let s = "";
      for (let c = 0; c < width; c++) {
        let v;
        if (result.solution) v = result.solution[r * width + c];
        else v = result.grid[r * width + c];
        s += v === FILLED ? "#" : ".";
      }
      outLines.push(s);
    }
    fs.writeFileSync(outPath, outLines.join("\n") + "\n", "utf8");
  }
}

main();
