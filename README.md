# CUBEPATH: a two-phase Rubik's Cube solver

[![make.fun bounty](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/vivivexa/rubiks-cube-solver-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/vivivexa/rubiks-cube-solver-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

CUBEPATH solves ten scrambled cubes in one deterministic run, aiming for the
shortest total move count it can prove within a fixed node budget. It reads
each cube from `/input/<id>/cube.txt` and writes one solution line to
`/output/<id>/solution.txt`.

## How it works

- A geometric cubie model (corner/edge permutation and orientation) derived
  from 3D rotations, with Kociemba-order facelet parsing.
- Coordinate move tables (twist, flip, slice, corner permutation, UD-edge
  order, slice-edge order) and pair pruning tables for both phases.
- Phase 2 is priced exactly for short endings with a meet-in-the-middle
  table (all G1 states within 8 moves) and by IDA* beyond it.
- Phase 1 runs as branch-and-bound over 48 symmetry views (24 rotations x
  inverse, deduplicated under UD-axis rotations): endpoints in the G1
  subgroup are priced on encounter, a transposition table prunes repeated
  states, and phase-1 depth caps rise from 12 to 14 across sweeps.
- A deterministic node pool is shared across the ten cubes: every cube gets
  a probe budget first, then remaining nodes follow the expected score gain
  of one fewer move. Budgets count search nodes, never the clock, so two
  runs on the same input write identical bytes.
- Every accepted solution is replayed on the cubie model and kept only when
  it really solves its cube.

## Run

```sh
node main.ts
```

Node 22 or newer. Input and output directories default to `/input` and
`/output` and can be overridden with `MAKEFUN_INPUT_DIR` and
`MAKEFUN_OUTPUT_DIR`.
