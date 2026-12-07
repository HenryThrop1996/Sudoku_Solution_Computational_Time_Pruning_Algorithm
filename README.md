# How long does it take a computer to solve a Sudoku?

Machine-checked proofs, measurements and an interactive solver about one question: how the time to solve a Sudoku, and to verify that its solution is unique, scales with the size of the grid.

* **Verification** of a finished grid is linear in the number of cells.
* **Deduction** (filling forced cells) is polynomial.
* **Search** (guessing and backtracking, "Ariadne's thread") is exponential in the worst case; the general problem is NP-complete.

The Lean 4 files prove what can be proved about this picture: symmetry and pigeonhole theorems that refute uniqueness without any search, step-by-step deduction chains for concrete puzzles, a verified backtracking solver with an explicit exponential upper bound on its work, and a proof-carrying certificate that lets Lean certify a hard 21-clue 9×9 puzzle in four seconds. No unconditional exponential *lower* bound is proved, here or anywhere: it would separate P from NP.

Audit status: **PASS** (`AUDIT.md`), toolchain `Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)`.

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
| `no_unique_completion_le_four` | `SudokuNonUnique.lean` | 6×6: a puzzle with at most 4 clues never has a unique solution (exchange two unused symbols). | propext, Classical.choice, Quot.sound |
| `empty_band_not_unique` | `SudokuNonUnique.lean` | 6×6: a clue-free 2-row band rules out uniqueness (exchange its two rows). | propext |
| `empty_stack_not_unique` | `SudokuNonUnique.lean` | 6×6: a clue-free 3-column stack rules out uniqueness. | propext |
| `patch_valid` | `SudokuNonUnique.lean` | Latin-subsquare trade: relabelling a sub-grid whose rows and columns each hold every symbol of a set keeps the board valid. | propext |
| `cyclic_subsquare_trade` | `SudokuNonUnique.lean` | On a 3×3 cyclic subsquare, two symbols absent from the clues inside it can be exchanged. | propext |
| `unavoidable_3x3_not_unique` | `SudokuNonUnique.lean` | A clue-free 3×3 cyclic subsquare is an unavoidable set. | propext |
| `unavoidable_3x3_one_clue_not_unique` | `SudokuNonUnique.lean` | One clue inside the subsquare is still not enough. | propext |
| `length_le_of_nodup_of_subset` | `ScalablePigeonhole.lean` | Pigeonhole for lists: a duplicate-free list contained in `l` is no longer than `l`. | propext, Classical.choice, Quot.sound |
| `Listing.two_missing` | `ScalablePigeonhole.lean` | Any alphabet: a list two shorter than the alphabet misses two distinct symbols. | propext, Classical.choice, Quot.sound |
| `Listing.surj_of_inj` | `ScalablePigeonhole.lean` | Any alphabet: an injective self-map is onto. | propext, Classical.choice, Quot.sound |
| `no_unique_of_two_unused` | `SudokuGeneral.lean` | All m, n: two symbols that appear in no clue rule out uniqueness. | propext, Classical.choice, Quot.sound |
| `no_unique_of_clue_bound` | `SudokuGeneral.lean` | All m, n: at most m·n − 2 clues rule out uniqueness. | propext, Classical.choice, Quot.sound |
| `empty_band_not_unique` | `SudokuGeneral.lean` | All n, m ≥ 2: a clue-free band rules out uniqueness. | propext, Quot.sound |
| `empty_stack_not_unique` | `SudokuGeneral.lean` | All m, n ≥ 2: a clue-free stack rules out uniqueness. | propext, Quot.sound |
| `empty_band_claim_iff` | `SudokuGeneral.lean` | The condition m ≥ 2 is exactly right: for n > 0 the band statement holds iff 2 ≤ m. | propext, Classical.choice, Quot.sound |
| `empty_stack_claim_iff` | `SudokuGeneral.lean` | Likewise for stacks: for m > 0 the statement holds iff 2 ≤ n. | propext, Classical.choice, Quot.sound |
| `standardise_top_row` | `SudokuGeneral.lean` | Relabelling symbols so that the top row reads 0, 1, 2, … preserves uniqueness. | propext, Classical.choice, Quot.sound |
| `solveBlanks_sound` | `SudokuGeneral.lean` | Solver soundness: every returned board is a valid completion. | propext, Quot.sound |
| `solveBlanks_complete` | `SudokuGeneral.lean` | Solver completeness: if the blanks cover every empty cell, every valid completion is returned. | propext, Quot.sound |
| `hasUniqueCompletion_iff_solveBlanks` | `SudokuGeneral.lean` | The solver settles uniqueness. | propext, Quot.sound |
| `solveBlanks_length_le` | `SudokuGeneral.lean` | Exponential upper bound on answers: at most (m·n)^k boards for k blanks. | propext, Quot.sound |
| `searchNodes_le` | `SudokuGeneral.lean` | Exponential upper bound on work: at most (m·n + 1)^k recursive calls. | propext, Quot.sound |
| `solveBlanks_length_le_searchNodes` | `SudokuGeneral.lean` | At most one answer per call. | propext, Quot.sound |
| `target_valid` | `SudokuSample.lean` | The target board of the 11-clue puzzle is valid. | propext, Quot.sound |
| `target_extends` | `SudokuSample.lean` | It extends the 11 clues. | propext |
| `sample_forced` | `SudokuSample.lean` | 11-clue puzzle: 16 of the 25 blanks are forced, by last-remaining-candidate deductions. | propext, Quot.sound |
| `sample_not_unique` | `SudokuSample.lean` | 11-clue puzzle: the supplied uniqueness claim is false. | propext, Quot.sound |
| `open_cells_not_forced` | `SudokuSample.lean` | 11-clue puzzle: none of the other 9 blanks is forced. | propext, Quot.sound |
| `repaired_unique` | `SudokuSample.lean` | 11 clues plus r4c2 = 4: unique, by deduction. | propext, Quot.sound |
| `sample_forced` | `SudokuSample12.lean` | 12-clue puzzle: 20 of the 24 blanks are forced, by hidden singles. | propext, Classical.choice, Quot.sound |
| `sample_two_solutions` | `SudokuSample12.lean` | 12-clue puzzle: exactly two completions, by one Ariadne's-thread case split. | propext, Classical.choice, Quot.sound |
| `sample_not_unique` | `SudokuSample12.lean` | 12-clue puzzle: the supplied uniqueness claim is false. | propext, Quot.sound |
| `repaired_unique` | `SudokuSample12.lean` | 13 clues: unique. | propext, Classical.choice, Quot.sound |
| `checkUnique_sound` | `SudokuCert9.lean` | Certificate checker soundness: an accepted certificate proves validity, extension and uniqueness. | propext, Classical.choice, Quot.sound |
| `hard9x9_check` | `SudokuCert9.lean` | The checker accepts the 2,932-step certificate (kernel evaluation). | propext, Quot.sound |
| `hard9x9_unique` | `SudokuCert9.lean` | The 21-clue 9×9 puzzle has exactly one valid completion. | propext, Classical.choice, Quot.sound |

### Exact statements

Cut verbatim from the sources by `tools/build_readme.py`.

#### `SudokuNonUnique.lean`

```lean
theorem no_unique_completion_le_four
    (p : PartialBoard)
    (h_clues : clueCount p ≤ 4)
    (b₁ : Board)
    (h_valid₁ : IsValid b₁)
    (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂
```

```lean
theorem empty_band_not_unique
    (p : PartialBoard)
    (k : Fin 3)
    (h_empty : ∀ r c, band r = k → p.given r c = none)
    (b₁ : Board)
    (h_valid₁ : IsValid b₁)
    (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂
```

```lean
theorem empty_stack_not_unique
    (p : PartialBoard)
    (k : Fin 2)
    (h_empty : ∀ r c, stack c = k → p.given r c = none)
    (b₁ : Board)
    (h_valid₁ : IsValid b₁)
    (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂
```

```lean
theorem patch_valid (R C A : Sym → Prop) [DecidablePred R] [DecidablePred C]
    (σ : Sym → Sym) {g : Board} (hv : IsValid g)
    (σ_inj : ∀ v w, σ v = σ w → v = w)
    (σ_A : ∀ v, A v → A (σ v))
    (h_in : ∀ r x, R r → C x → A (g.cell r x))
    (h_row : ∀ r v, R r → A v → ∃ x, C x ∧ g.cell r x = v)
    (h_col : ∀ x v, C x → A v → ∃ r, R r ∧ g.cell r x = v)
    (h_stack : ∀ x y, C x → C y → stack x = stack y) :
    IsValid (patch R C σ g)
```

```lean
theorem cyclic_subsquare_trade
    (p : PartialBoard)
    (r₁ r₂ r₃ c₁ c₂ c₃ a b c x y : Sym)
    (hxy : x ≠ y) (hx : OneOf a b c x) (hy : OneOf a b c y)
    (hstack₁₂ : stack c₁ = stack c₂) (hstack₂₃ : stack c₂ = stack c₃)
    (h_clue : ∀ r col v, OneOf r₁ r₂ r₃ r → OneOf c₁ c₂ c₃ col →
      p.given r col = some v → v ≠ x ∧ v ≠ y)
    (b₁ : Board)
    (h_valid₁ : IsValid b₁)
    (h_ext₁ : Extends p b₁)
    (h11 : b₁.cell r₁ c₁ = a) (h12 : b₁.cell r₁ c₂ = b) (h13 : b₁.cell r₁ c₃ = c)
    (h21 : b₁.cell r₂ c₁ = b) (h22 : b₁.cell r₂ c₂ = c) (h23 : b₁.cell r₂ c₃ = a)
    (h31 : b₁.cell r₃ c₁ = c) (h32 : b₁.cell r₃ c₂ = a) (h33 : b₁.cell r₃ c₃ = b) :
    patch (OneOf r₁ r₂ r₃) (OneOf c₁ c₂ c₃) (swap x y) b₁ ≠ b₁ ∧
    IsValid (patch (OneOf r₁ r₂ r₃) (OneOf c₁ c₂ c₃) (swap x y) b₁) ∧
    Extends p (patch (OneOf r₁ r₂ r₃) (OneOf c₁ c₂ c₃) (swap x y) b₁)
```

```lean
theorem unavoidable_3x3_not_unique
    (p : PartialBoard)
    (r₁ r₂ r₃ c₁ c₂ c₃ a b c : Sym)
    (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hstack₁₂ : stack c₁ = stack c₂) (hstack₂₃ : stack c₂ = stack c₃)
    (h_empty : ∀ r col,
      (r = r₁ ∨ r = r₂ ∨ r = r₃) →
      (col = c₁ ∨ col = c₂ ∨ col = c₃) →
      p.given r col = none)
    (b₁ : Board)
    (h_valid₁ : IsValid b₁)
    (h_ext₁ : Extends p b₁)
    (h11 : b₁.cell r₁ c₁ = a) (h12 : b₁.cell r₁ c₂ = b) (h13 : b₁.cell r₁ c₃ = c)
    (h21 : b₁.cell r₂ c₁ = b) (h22 : b₁.cell r₂ c₂ = c) (h23 : b₁.cell r₂ c₃ = a)
    (h31 : b₁.cell r₃ c₁ = c) (h32 : b₁.cell r₃ c₂ = a) (h33 : b₁.cell r₃ c₃ = b) :
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂
```

```lean
theorem unavoidable_3x3_one_clue_not_unique
    (p : PartialBoard)
    (r₁ r₂ r₃ c₁ c₂ c₃ a b c : Sym)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hstack₁₂ : stack c₁ = stack c₂) (hstack₂₃ : stack c₂ = stack c₃)
    (r₀ c₀ : Sym)
    (h_empty : ∀ r col,
      (r = r₁ ∨ r = r₂ ∨ r = r₃) →
      (col = c₁ ∨ col = c₂ ∨ col = c₃) →
      (r ≠ r₀ ∨ col ≠ c₀) →
      p.given r col = none)
    (b₁ : Board)
    (h_valid₁ : IsValid b₁)
    (h_ext₁ : Extends p b₁)
    (h11 : b₁.cell r₁ c₁ = a) (h12 : b₁.cell r₁ c₂ = b) (h13 : b₁.cell r₁ c₃ = c)
    (h21 : b₁.cell r₂ c₁ = b) (h22 : b₁.cell r₂ c₂ = c) (h23 : b₁.cell r₂ c₃ = a)
    (h31 : b₁.cell r₃ c₁ = c) (h32 : b₁.cell r₃ c₂ = a) (h33 : b₁.cell r₃ c₃ = b) :
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂
```


#### `ScalablePigeonhole.lean`

```lean
theorem length_le_of_nodup_of_subset {α : Type} [DecidableEq α] :
    ∀ (u l : List α), u.Nodup → (∀ a, a ∈ u → a ∈ l) → u.length ≤ l.length
```

```lean
theorem Listing.two_missing (E : Listing α) (l : List α) (h : l.length + 2 ≤ E.elems.length) :
    ∃ a b : α, a ≠ b ∧ a ∉ l ∧ b ∉ l
```

```lean
theorem Listing.surj_of_inj (E : Listing α) (f : α → α) (hf : ∀ x y, f x = f y → x = y) (a : α) :
    ∃ c, f c = a
```


#### `SudokuGeneral.lean`

```lean
theorem no_unique_of_two_unused {m n : Nat}
    (p : PartialBoard m n) (a b : Fin (m * n)) (hab : a ≠ b)
    (ha : ∀ r c, p.given r c ≠ some a) (hb : ∀ r c, p.given r c ≠ some b)
    (b₁ : Board m n) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂
```

```lean
theorem no_unique_of_clue_bound {m n : Nat}
    (p : PartialBoard m n) (h_clues : clueCount p + 2 ≤ m * n)
    (b₁ : Board m n) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂
```

```lean
theorem empty_band_not_unique {m n : Nat} (hm : 2 ≤ m)
    (p : PartialBoard m n) (k : Fin n)
    (h_empty : ∀ r c, band m n r = k.val → p.given r c = none)
    (b₁ : Board m n) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂
```

```lean
theorem empty_stack_not_unique {m n : Nat} (hn : 2 ≤ n)
    (p : PartialBoard m n) (k : Fin m)
    (h_empty : ∀ r c, stack m n c = k.val → p.given r c = none)
    (b₁ : Board m n) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂
```

```lean
theorem empty_band_claim_iff {m n : Nat} (hn : 0 < n) : EmptyBandClaim m n ↔ 2 ≤ m
```

```lean
theorem empty_stack_claim_iff {m n : Nat} (hm : 0 < m) : EmptyStackClaim m n ↔ 2 ≤ n
```

```lean
theorem standardise_top_row {m n : Nat} (h0 : 0 < m * n) (p : PartialBoard m n)
    (b : Board m n) (hv : IsValid b) (he : Extends p b) :
    ∃ e : SymPerm (m * n),
      (∀ c, (b.relabelBy e.toFun).cell ⟨0, h0⟩ c = c) ∧
      IsValid (b.relabelBy e.toFun) ∧
      Extends (p.relabelBy e.toFun) (b.relabelBy e.toFun) ∧
      ((∀ b' : Board m n, IsValid b' → Extends p b' → b' = b) ↔
        (∀ b' : Board m n, IsValid b' → Extends (p.relabelBy e.toFun) b' →
          b' = b.relabelBy e.toFun)) ∧
      (HasUniqueCompletion p ↔ HasUniqueCompletion (p.relabelBy e.toFun))
```

```lean
theorem solveBlanks_sound {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) (b : Board m n)
    (hb : b ∈ solveBlanks blanks p) :
    IsValid b ∧ Extends p b
```

```lean
theorem solveBlanks_complete {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) (b : Board m n)
    (hv : IsValid b) (he : Extends p b)
    (hcover : ∀ r c, p.given r c = none → (r, c) ∈ blanks) :
    b ∈ solveBlanks blanks p
```

```lean
theorem hasUniqueCompletion_iff_solveBlanks {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n))) (p : PartialBoard m n)
    (hcover : ∀ r c, p.given r c = none → (r, c) ∈ blanks) :
    HasUniqueCompletion p ↔ ∃ b, ∀ b', b' ∈ solveBlanks blanks p ↔ b' = b
```

```lean
theorem solveBlanks_length_le {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) :
    (solveBlanks blanks p).length ≤ (m * n) ^ blanks.length
```

```lean
theorem searchNodes_le {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) :
    searchNodes blanks p ≤ (m * n + 1) ^ blanks.length
```

```lean
theorem solveBlanks_length_le_searchNodes {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) :
    (solveBlanks blanks p).length ≤ searchNodes blanks p
```


#### `SudokuSample.lean`

```lean
theorem target_valid : IsValid targetBoard
```

```lean
theorem target_extends : Extends samplePuzzle targetBoard
```

```lean
theorem sample_forced (b : Board 2 3) (hv : IsValid b) (he : Extends samplePuzzle b) :
    ∀ r c : Fin 6, (r, c) ∉ openCells → b.cell r c = targetBoard.cell r c
```

```lean
theorem sample_not_unique :
    ¬ ∀ b : Board 2 3, IsValid b → Extends samplePuzzle b → b = targetBoard
```

```lean
theorem open_cells_not_forced (r c : Fin 6) (h : (r, c) ∈ openCells) :
    ∃ g : Board 2 3, IsValid g ∧ Extends samplePuzzle g ∧ g.cell r c ≠ targetBoard.cell r c
```

```lean
theorem repaired_unique (b : Board 2 3) (hv : IsValid b) (he : Extends repairedPuzzle b) :
    b = targetBoard
```


#### `SudokuSample12.lean`

```lean
theorem sample_forced (b : Board 2 3) (hv : IsValid b) (he : Extends samplePuzzle b) :
    ∀ r c : Fin 6, (r, c) ∉ openCells → b.cell r c = targetBoard.cell r c
```

```lean
theorem sample_two_solutions (b : Board 2 3) (hv : IsValid b) (he : Extends samplePuzzle b) :
    b = targetBoard ∨ b = altBoard
```

```lean
theorem sample_not_unique :
    ¬ ∀ b : Board 2 3, IsValid b → Extends samplePuzzle b → b = targetBoard
```

```lean
theorem repaired_unique (b : Board 2 3) (hv : IsValid b) (he : Extends repairedPuzzle b) :
    b = targetBoard
```


#### `SudokuCert9.lean`

```lean
theorem checkUnique_sound
    (p : PartialBoard 3 3) (sol : Board 3 3) (cert : UniqueCert)
    (h : checkUnique p sol cert = true) :
    IsValid sol ∧ Extends p sol ∧
    (∀ b : Board 3 3, IsValid b → Extends p b → b = sol)
```

```lean
theorem hard9x9_check : checkUnique hard9x9Puzzle hard9x9Sol hard9x9Cert = true
```

```lean
theorem hard9x9_unique : HasUniqueCompletion hard9x9Puzzle
```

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
