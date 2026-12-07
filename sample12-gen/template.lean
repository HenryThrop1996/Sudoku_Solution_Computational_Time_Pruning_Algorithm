/-!
# The 12-clue sample puzzle: forced cells, Ariadne's thread, and two solutions

Self-contained Lean 4 (core only, no imports).

The specification asks for `sample_unique`: every valid completion of
`samplePuzzle` equals `targetBoard`.  **That statement is false**, so it is not
in this file.  The twelfth clue `r3c3 = 1` does not touch the rectangle
`r4c2, r4c5, r5c2, r5c5`, on which `1` and `4` can still be exchanged.

What is proved instead

* `target_valid`, `target_extends` : the target is a valid completion.
* `sample_forced`        : 20 of the 24 blank cells are forced (hidden singles).
* `sample_two_solutions` : every valid completion is `targetBoard` or `altBoard`
                           (one case split, then three more hidden singles each).
* `sample_not_unique`    : `altBoard` is a valid completion different from the target.
* `repaired_unique`      : with the extra clue `r4c2 = 4` the completion is unique.

Deduction helpers: row, column and box exclusion; a filled cell; hidden single
in a row, a column or a box; Ariadne's thread (a two-way case split).  No step
searches over boards.  Concrete tables are only ever evaluated cell by cell.
-/

/-! ## Definitions from `SudokuGeneral.lean` (verbatim) -/

@@GENERAL_DEFS@@
/-! ## Specification (verbatim, unchanged) -/

def clue (r c v : Nat) (hr : r < 6 := by decide) (hc : c < 6 := by decide)
    (hv : v < 6 := by decide) : Fin 6 × Fin 6 × Fin 6 :=
  (⟨r, hr⟩, ⟨c, hc⟩, ⟨v, hv⟩)

def sampleClues : List (Fin 6 × Fin 6 × Fin 6) :=
  [ clue 0 0 0, clue 0 3 3, clue 0 4 4
  , clue 1 2 5, clue 1 4 1
  , clue 2 1 2, clue 2 5 0
  , clue 3 0 4, clue 3 3 1
  , clue 4 1 3, clue 4 3 5
  , clue 5 1 0 ]

def samplePuzzle : PartialBoard 2 3 where
  given r c :=
    match sampleClues.find? (fun entry => entry.1 == r && entry.2.1 == c) with
    | some (_, _, v) => some v
    | none => none

def targetRows : List (List (Fin 6)) :=
  [ [0, 1, 2, 3, 4, 5]
  , [3, 4, 5, 0, 1, 2]
  , [1, 2, 3, 4, 5, 0]
  , [4, 5, 0, 1, 2, 3]
  , [2, 3, 4, 5, 0, 1]
  , [5, 0, 1, 2, 3, 4] ]

def targetBoard : Board 2 3 where
  cell r c := (targetRows.getD r.val []).getD c.val 0

@@COMMON@@
theorem board_eq_of_cells {b g : Board 2 3} (h : ∀ r c : Fin 6, b.cell r c = g.cell r c) :
    b = g :=
  match b, g, h with
  | ⟨_⟩, ⟨_⟩, h => congrArg Board.mk (funext fun r => funext fun c => h r c)

/-! ## 5. The target is a valid completion -/

theorem target_valid : IsValid targetBoard := by
  apply valid_of_lookups
  · apply fin6_forall <;> apply fin6_forall <;> rfl
  · apply fin6_forall <;> apply fin6_forall <;> rfl
  · apply fin6_forall <;> apply fin6_forall <;> rfl

theorem target_agrees : Agrees sampleClues targetBoard := by
  intro e he
  simp [sampleClues, clue] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem target_extends : Extends samplePuzzle targetBoard := by
  rw [samplePuzzle_eq]
  exact extends_of_agrees target_agrees

@@PIGEON@@
/-- In a valid 6×6 board each box shows every symbol.  The six cells of the box
of `(r, c)` are indexed by `i ↦ (2 * (r / 2) + i / 3, 3 * (c / 3) + i % 3)`; the
box rule makes that map injective, and pigeonhole makes it onto. -/
theorem box_surj {b : Board 2 3} (hv : IsValid b) (r c v : Fin 6) :
    ∃ r' c' : Fin 6, band 2 3 r' = band 2 3 r ∧ stack 2 3 c' = stack 2 3 c ∧
      b.cell r' c' = v := by
  have hr : ∀ i : Fin 6, 2 * (r.val / 2) + i.val / 3 < 6 := fun i => by
    have := r.isLt; have := i.isLt; omega
  have hc : ∀ i : Fin 6, 3 * (c.val / 3) + i.val % 3 < 6 := fun i => by
    have := c.isLt; have := i.isLt; omega
  have hf : ∀ i j : Fin 6,
      b.cell ⟨_, hr i⟩ ⟨_, hc i⟩ = b.cell ⟨_, hr j⟩ ⟨_, hc j⟩ → i = j := by
    intro i j h
    have hi := i.isLt; have hj := j.isLt
    have hb : band 2 3 ⟨_, hr i⟩ = band 2 3 ⟨_, hr j⟩ := by
      show (2 * (r.val / 2) + i.val / 3) / 2 = (2 * (r.val / 2) + j.val / 3) / 2
      omega
    have hs : stack 2 3 ⟨_, hc i⟩ = stack 2 3 ⟨_, hc j⟩ := by
      show (3 * (c.val / 3) + i.val % 3) / 3 = (3 * (c.val / 3) + j.val % 3) / 3
      omega
    obtain ⟨e₁, e₂⟩ := hv.2.2 _ _ _ _ hb hs h
    have e₁' : 2 * (r.val / 2) + i.val / 3 = 2 * (r.val / 2) + j.val / 3 := congrArg Fin.val e₁
    have e₂' : 3 * (c.val / 3) + i.val % 3 = 3 * (c.val / 3) + j.val % 3 := congrArg Fin.val e₂
    apply Fin.ext
    omega
  obtain ⟨i, hi⟩ := (finListing 6).surj_of_inj (fun i => b.cell ⟨_, hr i⟩ ⟨_, hc i⟩) hf v
  have hi' := i.isLt
  refine ⟨⟨_, hr i⟩, ⟨_, hc i⟩, ?_, ?_, hi⟩
  · show (2 * (r.val / 2) + i.val / 3) / 2 = r.val / 2
    omega
  · show (3 * (c.val / 3) + i.val % 3) / 3 = c.val / 3
    omega

/-! ## 6. Deduction helpers

Four ways to rule a symbol out of a cell, three ways to place a symbol, and one
way to branch. -/

section Rules

variable {b : Board 2 3}

/-- **Row exclusion.** A symbol shown elsewhere in the row is excluded. -/
theorem row_ne (hv : IsValid b) {r c c' v : Fin 6} (h : b.cell r c' = v)
    (hc : c ≠ c' := by simp) : b.cell r c ≠ v :=
  fun e => hc (hv.1 r c c' (e.trans h.symm))

/-- **Column exclusion.** A symbol shown elsewhere in the column is excluded. -/
theorem col_ne (hv : IsValid b) {r r' c v : Fin 6} (h : b.cell r' c = v)
    (hr : r ≠ r' := by simp) : b.cell r c ≠ v :=
  fun e => hr (hv.2.1 c r r' (e.trans h.symm))

/-- **Box exclusion.** A symbol shown in the other row of the box is excluded. -/
theorem box_ne (hv : IsValid b) {r r' c c' v : Fin 6} (h : b.cell r' c' = v)
    (hr : r ≠ r' := by simp)
    (hb : band 2 3 r = band 2 3 r' := by rfl) (hs : stack 2 3 c = stack 2 3 c' := by rfl) :
    b.cell r c ≠ v :=
  fun e => hr (hv.2.2 r c r' c' hb hs (e.trans h.symm)).1

/-- **Filled cell.** A cell that already shows `w` does not show a different `v`. -/
theorem filled {r c w v : Fin 6} (h : b.cell r c = w) (hw : w ≠ v := by simp) :
    b.cell r c ≠ v :=
  fun e => hw (h.symm.trans e)

/-- **Hidden single in a row.** If `v` is ruled out of every other cell of row `r`,
it sits in column `c`. -/
theorem row_hidden (hv : IsValid b) {r c v : Fin 6}
    (h : ∀ c', c' ≠ c → b.cell r c' ≠ v) : b.cell r c = v := by
  obtain ⟨c₀, hc₀⟩ := row_surj hv r v
  by_cases e : c₀ = c
  · rw [e] at hc₀; exact hc₀
  · exact absurd hc₀ (h c₀ e)

/-- **Hidden single in a column.** If `v` is ruled out of every other cell of column
`c`, it sits in row `r`. -/
theorem col_hidden (hv : IsValid b) {r c v : Fin 6}
    (h : ∀ r', r' ≠ r → b.cell r' c ≠ v) : b.cell r c = v := by
  obtain ⟨r₀, hr₀⟩ := col_surj hv c v
  by_cases e : r₀ = r
  · rw [e] at hr₀; exact hr₀
  · exact absurd hr₀ (h r₀ e)

/-- **Hidden single in a box.** The box of `(r, c)` consists of rows `r, r'` and
columns `c, c₁, c₂`.  If `v` is ruled out of the other five cells, it sits at
`(r, c)`. -/
theorem box_hidden (hv : IsValid b) {r c v : Fin 6} (r' c₁ c₂ : Fin 6)
    (n₁ : b.cell r c₁ ≠ v) (n₂ : b.cell r c₂ ≠ v)
    (n₃ : b.cell r' c ≠ v) (n₄ : b.cell r' c₁ ≠ v) (n₅ : b.cell r' c₂ ≠ v)
    (hr : r ≠ r' := by simp) (hb : band 2 3 r' = band 2 3 r := by rfl)
    (hc₁ : c ≠ c₁ := by simp) (hc₂ : c ≠ c₂ := by simp) (hc₁₂ : c₁ ≠ c₂ := by simp)
    (hs₁ : stack 2 3 c₁ = stack 2 3 c := by rfl) (hs₂ : stack 2 3 c₂ = stack 2 3 c := by rfl) :
    b.cell r c = v := by
  obtain ⟨r₀, c₀, hb₀, hs₀, h⟩ := box_surj hv r c v
  -- the row of that cell is `r` or `r'`
  have hrow : r₀ = r ∨ r₀ = r' := by
    have h1 : r₀.val / 2 = r.val / 2 := hb₀
    have h2 : r'.val / 2 = r.val / 2 := hb
    have h3 : r.val ≠ r'.val := fun e => hr (Fin.ext e)
    by_cases e : r₀.val = r.val
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext (by omega))
  -- its column is `c`, `c₁` or `c₂`
  have hcol : c₀ = c ∨ c₀ = c₁ ∨ c₀ = c₂ := by
    have h1 : c₀.val / 3 = c.val / 3 := hs₀
    have h2 : c₁.val / 3 = c.val / 3 := hs₁
    have h3 : c₂.val / 3 = c.val / 3 := hs₂
    have h4 : c.val ≠ c₁.val := fun e => hc₁ (Fin.ext e)
    have h5 : c.val ≠ c₂.val := fun e => hc₂ (Fin.ext e)
    have h6 : c₁.val ≠ c₂.val := fun e => hc₁₂ (Fin.ext e)
    by_cases e : c₀.val = c.val
    · exact Or.inl (Fin.ext e)
    · by_cases e₁ : c₀.val = c₁.val
      · exact Or.inr (Or.inl (Fin.ext e₁))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  rcases hrow with e | e <;> rcases hcol with k | k | k <;> rw [e, k] at h <;>
    first
      | exact h
      | exact absurd h n₁
      | exact absurd h n₂
      | exact absurd h n₃
      | exact absurd h n₄
      | exact absurd h n₅

end Rules

/-- **Ariadne's thread.** A cell that can only show `v` or `w` shows one of them.
The proof then follows each thread in turn. -/
theorem ariadne {x : Fin 6} (v w : Fin 6) (h : ∀ u, u ≠ v → u ≠ w → x ≠ u) :
    x = v ∨ x = w := by
  by_cases h1 : x = v
  · exact Or.inl h1
  · by_cases h2 : x = w
    · exact Or.inr h2
    · exact absurd rfl (h x h1 h2)

/-! A statement about "every index except `k`", from the five other cases. -/

@@EXCEPT@@

/-! ## 7. What the twelve clues force -/

/-- A completion of the puzzle agrees with its twelve clues. -/
theorem agrees_of_extends_sample {b : Board 2 3} (he : Extends samplePuzzle b) :
    Agrees sampleClues b := by
  intro e hmem
  simp [sampleClues, clue] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact he _ _ _ rfl

/-- The four blank cells that the clues do not determine. -/
def openCells : List (Fin 6 × Fin 6) :=
  [@@OPEN@@]

/-- **Twenty blank cells are forced.**  Every step is a hidden single; the comment
says in which house, and how the other five cells of that house are ruled out. -/
theorem forced_of_agrees (b : Board 2 3) (hv : IsValid b) (ha : Agrees sampleClues b) :
    ∀ r c : Fin 6, (r, c) ∉ openCells → b.cell r c = targetBoard.cell r c := by
  -- the twelve clues
@@CLUE_HAVES@@
  -- twenty deductions
@@CHAIN1@@
  -- every cell outside `openCells` is now known
  apply fin6_forall <;> apply fin6_forall <;> intro hopen <;>
    first
      | assumption
      | exact absurd (by simp [openCells]) hopen

theorem sample_forced (b : Board 2 3) (hv : IsValid b) (he : Extends samplePuzzle b) :
    ∀ r c : Fin 6, (r, c) ∉ openCells → b.cell r c = targetBoard.cell r c :=
  forced_of_agrees b hv (agrees_of_extends_sample he)

/-! ## 8. The second completion

Rows 4 and 5 lie in one band.  In columns 2 and 5 the target reads `4 1` over
`1 4`, and none of the four cells is a clue.  Exchanging `1` and `4` there gives
another valid completion. -/

def altRows : List (List (Fin 6)) :=
  [ [0, 1, 2, 3, 4, 5]
  , [3, 4, 5, 0, 1, 2]
  , [1, 2, 3, 4, 5, 0]
  , [4, 5, 0, 1, 2, 3]
  , [2, 3, 1, 5, 0, 4]
  , [5, 0, 4, 2, 3, 1] ]

def altBoard : Board 2 3 where
  cell r c := (altRows.getD r.val []).getD c.val 0

theorem alt_valid : IsValid altBoard := by
  apply valid_of_lookups
  · apply fin6_forall <;> apply fin6_forall <;> rfl
  · apply fin6_forall <;> apply fin6_forall <;> rfl
  · apply fin6_forall <;> apply fin6_forall <;> rfl

theorem alt_agrees : Agrees sampleClues altBoard := by
  intro e he
  simp [sampleClues, clue] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem alt_extends : Extends samplePuzzle altBoard := by
  rw [samplePuzzle_eq]
  exact extends_of_agrees alt_agrees

theorem alt_ne_target : altBoard ≠ targetBoard := by
  intro h
  have h42 : altBoard.cell 4 2 = targetBoard.cell 4 2 := by rw [h]
  have h14 : (1 : Fin 6) = 4 := h42
  simp at h14

/-- The statement `sample_unique` of the specification does not hold. -/
theorem sample_not_unique :
    ¬ ∀ b : Board 2 3, IsValid b → Extends samplePuzzle b → b = targetBoard :=
  fun h => alt_ne_target (h altBoard alt_valid alt_extends)

/-! ## 9. Ariadne's thread: there are exactly two completions

After the twenty forced cells, `r@@TR@@c@@TC@@` can only show `@@V1@@` or `@@V2@@`.  Follow each thread:
three more hidden singles finish the grid either way, and neither thread hits a
contradiction.  One ends at `altBoard`, the other at `targetBoard`. -/

theorem two_solutions_of_agrees (b : Board 2 3) (hv : IsValid b)
    (ha : Agrees sampleClues b) : b = targetBoard ∨ b = altBoard := by
  have hF := forced_of_agrees b hv ha
@@EXTRACT@@
  -- the thread: `r@@TR@@c@@TC@@` sees the other four symbols in its row
  have thread : b.cell @@TR@@ @@TC@@ = @@V1@@ ∨ b.cell @@TR@@ @@TC@@ = @@V2@@ :=
    @@ARIADNE@@
  rcases thread with @@THREAD@@ | @@THREAD@@
  · -- thread `r@@TR@@c@@TC@@ = @@V1@@`
@@BRANCH_A@@
    right
    apply board_eq_of_cells
    apply fin6_forall <;> apply fin6_forall <;> assumption
  · -- thread `r@@TR@@c@@TC@@ = @@V2@@`
@@BRANCH_B@@
    left
    apply board_eq_of_cells
    apply fin6_forall <;> apply fin6_forall <;> assumption

/-- **Every valid completion of the 12-clue puzzle is one of two boards.** -/
theorem sample_two_solutions (b : Board 2 3) (hv : IsValid b) (he : Extends samplePuzzle b) :
    b = targetBoard ∨ b = altBoard :=
  two_solutions_of_agrees b hv (agrees_of_extends_sample he)

/-! ## 10. A repair: a thirteenth clue on the rectangle

Any one of the four open cells works.  Here: `r4c2 = 4`, which cuts the
`altBoard` thread. -/

def repairedClues : List (Fin 6 × Fin 6 × Fin 6) :=
  sampleClues ++ [clue 4 2 4]

def repairedPuzzle : PartialBoard 2 3 := puzzleOf repairedClues

theorem target_extends_repaired : Extends repairedPuzzle targetBoard := by
  apply extends_of_agrees
  intro e he
  simp [repairedClues, sampleClues, clue] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem agrees_of_extends_repaired {b : Board 2 3} (he : Extends repairedPuzzle b) :
    Agrees repairedClues b := by
  intro e hmem
  simp [repairedClues, sampleClues, clue] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact he _ _ _ rfl

/-- **The repaired puzzle has exactly one solution.** -/
theorem repaired_unique (b : Board 2 3) (hv : IsValid b) (he : Extends repairedPuzzle b) :
    b = targetBoard := by
  have ha := agrees_of_extends_repaired he
  rcases two_solutions_of_agrees b hv (fun e hmem => ha e (List.mem_append_left _ hmem)) with h | h
  · exact h
  · -- the `altBoard` thread contradicts the thirteenth clue
    have h42 : b.cell 4 2 = 4 := ha (clue 4 2 4) (by simp [repairedClues])
    rw [h] at h42
    have h14 : (1 : Fin 6) = 4 := h42
    simp at h14
