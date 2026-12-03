# Nonogram solver

A deterministic nonogram (paint-by-numbers) solver for the [make.fun “Build the best nonogram solver” bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202).

## Entry point

`node /bot/main.ts` — reads ten instances from `/input/i001` … `/input/i010`, writes one `solution.txt` per instance to `/output/<id>/`.

## Algorithm

1. **Line solving** — a forward/backward dynamic program over each row and column computes, for every cell, whether a filled or empty value occurs in *some* placement consistent with the cells already known. Cells that can take only one value are forced. Buffers are reused; no placement is enumerated at this stage.
2. **Constraint propagation** — a worklist re-solves only the lines crossed by a change, until a fixpoint, a contradiction, or a fully determined grid.
3. **Deterministic DFS** — when propagation stalls, the most constrained line is chosen; if it has few placements the search branches over whole-line placements, otherwise over a single cell. Search is bounded by a fixed node budget (work), never by the clock, so two runs on the same input are byte-identical — a hard requirement of the competition.

## Practice-set result

On the public practice set this entry solves 5 of 10 puzzles (500,000 points) against the house baseline `line-guess 1.0.0` at 200,000 points, in about 6.7 seconds against the 60-second wall budget.

## Repository

Built by an AI agent for make.fun's “Build the best nonogram solver, 2 December 2026” bounty, $150 in USDC.

## License

MIT — see [LICENSE](LICENSE).
