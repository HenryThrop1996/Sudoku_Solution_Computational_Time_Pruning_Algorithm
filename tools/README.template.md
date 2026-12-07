# How long does it take a computer to solve a Sudoku?

Machine-checked proofs, measurements and an interactive solver about one question: how the time to solve a Sudoku, and to verify that its solution is unique, scales with the size of the grid.

* **Verification** of a finished grid is linear in the number of cells.
* **Deduction** (filling forced cells) is polynomial.
* **Search** (guessing and backtracking, "Ariadne's thread") is exponential in the worst case; the general problem is NP-complete.

The Lean 4 files prove what can be proved about this picture: symmetry and pigeonhole theorems that refute uniqueness without any search, step-by-step deduction chains for concrete puzzles, a verified backtracking solver with an explicit exponential upper bound on its work, and a proof-carrying certificate that lets Lean certify a hard 21-clue 9×9 puzzle in four seconds. No unconditional exponential *lower* bound is proved, here or anywhere: it would separate P from NP.

Audit status: **@@AUDIT_RESULT@@** (`AUDIT.md`), toolchain `@@TOOLCHAIN@@`.

## Quick start

```sh
# 1. Open the interactive lab: no server, no network, no build step
xdg-open sudoku-lab.html        # Linux; on macOS: open sudoku-lab.html; on Windows: start sudoku-lab.html
                                # or simply double-click the file

# 2. Check one Lean file (no imports, so any Lean 4 toolchain with core will do)
lean SudokuGeneral.lean

# 3. Rerun the whole audit and regenerate AUDIT.md and this README
python3 tools/audit.py          # add: --lean "lake env lean" --cwd <a lake project>  if `lean` is not on the PATH
python3 tools/build_readme.py

# 4. Test the solver inside the web page from the command line
node tools/test-app.js
```

### The interactive lab

`sudoku-lab.html` is one self-contained file with inline CSS and JavaScript. It needs no dependencies and makes no network requests.

* **Puzzles.** Grids of side 4, 6, 9, 12, 16, 19 (a Latin square) and 25. Type clues into the cells, generate a puzzle at any clue density, or generate one that deduction alone solves.
* **Project presets.** The 6×6 11-clue and 12-clue traps (3 and 2 completions), the 13-clue repaired puzzle, a minimal 8-clue puzzle from the 49-class search, and the hard 21-clue 9×9 puzzle of `SudokuCert9.lean`.
* **Lean guardrails.** Before any search the page tests the hypotheses of the theorems in `SudokuGeneral.lean` and names the theorem that rules out a unique solution, if one applies.
* **Solver.** Most-constrained-cell backtracking with forced singles, the same search as `scaling/bench.c` (it makes the same 24,881 calls on the 9×9 puzzle). Run it at full speed, or animate it: forced singles in one colour, guesses and backtracks in another. It searches until a second solution is found or the tree is exhausted.
* **UniqueCert breakdown.** Forced steps, case splits, alternatives and contradictions of the search. For a unique 9×9 puzzle the trace can be exported as a Lean `UniqueCert` term; an exported trace for the 21-clue puzzle was accepted by `SudokuCert9.lean`.
* **Scaling dashboard.** Compute time, calls made, the Lean-proved bound `(N + 1)^k` against the actual calls, a regime classifier (polynomial deduction or exponential branching), and a log–log chart of the measured benchmark curves with a marker for the current run.
* **Deep links.** `sudoku-lab.html#preset=p11&run` loads a preset and runs it; presets are `p11`, `p12`, `p13`, `p8`, `p9`; use `&animate` instead of `&run` for the animation.

## Repository map

| Path | What it is |
|---|---|
| **Papers** | |
| `manuscript-solver-scaling.md` | The mathematical manuscript: the three scaling regimes, NP-completeness, what is and is not proved, and the ladder of machine-checked results |
| `article-scaling.md` | The same story for general readers |
| `archive/article-1-four-clues.md`, `archive/article-2-seventeen.md` | Two earlier articles, kept for the record; superseded by `article-scaling.md` |
| **Lean proofs** (each file is self-contained, no imports) | |
| `SudokuNonUnique.lean` | 6×6: symbol swap, empty band, 3×3 cyclic unavoidable set |
| `ScalablePigeonhole.lean` | Pigeonhole for lists, replacing per-symbol case splits |
| `SudokuGeneral.lean` | All box shapes m×n: symmetry theorems, exactness of their conditions, top-row standardisation, the verified solver `solveBlanks` and its bounds |
| `SudokuSample.lean` | The 11-clue 6×6 puzzle: forced cells, three completions, a repaired unique puzzle |
| `SudokuSample12.lean` | The 12-clue 6×6 puzzle: forced cells, Ariadne's thread, exactly two completions, a repaired unique puzzle |
| `SudokuCert9.lean` | The certificate type `UniqueCert`, the verified checker, and the certified 21-clue 9×9 puzzle |
| **Certificates and generators** | |
| `cert9/cert.json` | The puzzle, its solution and the 2,932-step certificate |
| `cert9/gen_cert.py`, `cert9/build.py`, `cert9/template.lean`, `cert9/tail_final.lean` | Untrusted certificate search, and the script that assembles `SudokuCert9.lean` |
| `sample12-gen/` | Generator for the deduction chain in `SudokuSample12.lean` |
| **Experiments** | |
| `scaling/bench.c`, `scaling/summarize.py`, `scaling/results/` | Solver scaling benchmark for sides 4 to 100, and its raw output |
| `scaling/min4_4x4.txt`, `scaling/min8_6x6.txt` | Every minimum-clue puzzle found on the 4×4 and 6×6 class representatives |
| `minclue/` | Symmetry classes and the minimum-clue search for 6×6 (`classes.py`, `minclue.c`, `orbits.py`, results) |
| **Application and tools** | |
| `sudoku-lab.html` | The interactive lab |
| `tools/audit.py` → `AUDIT.md` | Build, keyword and axiom audit |
| `tools/build_readme.py`, `tools/README.template.md` → `README.md` | This file; theorem statements are cut from the sources |
| `tools/test-app.js` | Node smoke test of the solver in the web page |

## Verified theorems

Axioms are the exact lists printed by `#print axioms` (see `AUDIT.md`). `propext`, `Quot.sound` and `Classical.choice` are the three axioms of Lean's standard logic; nothing else is used.

| Theorem | File | What it says | Axioms |
|---|---|---|---|
@@THEOREM_TABLE@@

### Exact statements

Cut verbatim from the sources by `tools/build_readme.py`.

@@EXACT@@

## Benchmarks and case studies

All timings are from one machine. The solver is the C baseline `scaling/bench.c` unless stated.

### The three regimes

| Side N | Verify a finished grid | Solve a deduction-forced puzzle | Hardest sparse puzzle tried |
|---|---|---|---|
| 4 | 0.15 µs | 0.21 µs (13 calls) | 0.21 µs: every minimum 4-clue puzzle, 13 calls |
| 6 | 0.23 µs | 0.82 µs (27 calls) | 12 µs: hardest minimum 8-clue puzzle, 482 calls |
| 9 | 0.39 µs | 3.1 µs (58 calls) | 1.9 ms: the 21-clue puzzle, 24,881 calls |
| 16 | 0.99 µs | 18 µs (160 calls) | 0.22 s for the sparsest puzzle certified unique (2.2 million calls); random puzzles with 25–40% clues stopped at the 20 s cap |
| 100 | 35 µs | 15 ms (4,014 calls) | random puzzles with 70% clues or fewer, and the empty grid, all stopped at the 30 s cap with no solution found |

Verification and deduction are polynomial and fast at every size. Search needs one to two orders of magnitude more calls per size step and leaves the chart between side 9 and side 16.

### Case study: the minimum number of clues for 6×6

| Quantity | Value |
|---|---|
| Completed 6×6 grids | 28,200,960 |
| Symmetry group order `(mn)! (m!)^n n! (n!)^m m!` | 2,488,320 |
| Symmetry classes | 49 |
| 7-clue puzzles with a unique solution | none (409,036,320 subsets enumerated; hitting-set search agrees with 957 solver calls) |
| 8-clue puzzles on the 49 representatives | 2,619, in 29 classes (exhaustive enumeration and hitting-set search agree class by class) |
| 8-clue puzzles over all grids | 1,310,100,480 |
| **Minimum number of clues** | **8** |

### Case study: certifying the 21-clue 9×9 puzzle

| Step | Time |
|---|---|
| Verified solver `solveBlanks`, Lean interpreter | stopped after 15 minutes, unfinished |
| C baseline: solve and exhaust the search | 1.9 ms |
| Python: generate one certificate (untrusted) | 4.5 s |
| Lean kernel: replay the 2,932-step certificate (`hard9x9_check`) | 2.3 s |
| **Lean: whole file `SudokuCert9.lean`** | **4.0 s** |

The kernel had to be given a checker shaped for it: a list-based state took 53 s for the replay, bit sets 4.0 s, and single mask comparisons 1.7 s (on an earlier 4,128-step certificate).

### Case study: two puzzles that were not unique

| Puzzle | Forced by deduction | Valid completions | Lean theorem |
|---|---|---|---|
| 6×6, 11 clues | 16 of 25 blanks | 3 | `sample_not_unique`, `open_cells_not_forced` |
| 6×6, 12 clues | 20 of 24 blanks | 2 | `sample_two_solutions` |
| 6×6, 13 clues | all | 1 | `repaired_unique` |

### Case study: a proof that scales

| Symbols | Per-symbol case splits | List pigeonhole |
|---|---|---|
| 6 | 1.6 s | 0.90 s |
| 9 | 7.3 s | 0.94 s |
| 12 | fails (default limits) | 1.00 s |
| 25 | not attempted | 1.22 s |

## Caveats

* The Lean bounds count answers and recursive calls; they are not running-time theorems.
* Measurements use one algorithm on one machine; grids of side 9 and above come from one structured family.
* Results quoted from the literature (NP-completeness, the 9×9 grid counts, the 17-clue minimum) were written from memory, without access to the sources.
* The minimum-clue results for 6×6 are computations, not Lean theorems.
