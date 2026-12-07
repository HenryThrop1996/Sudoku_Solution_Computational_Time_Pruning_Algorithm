/-!
# A sample 6×6 puzzle: what the clues force, and what they leave open

Self-contained Lean 4 (core only, no imports).

The specification asks for `sample_unique`: every valid completion of
`samplePuzzle` equals `targetBoard`.  **That statement is false**, so it is not
in this file.  The puzzle has a second valid completion, `altBoard`, and the
file proves so (`sample_not_unique`).

What is proved instead

* `target_valid`, `target_extends` : the target is a valid completion.
* `sample_forced`     : in every valid completion, 16 of the 25 blank cells
                        agree with the target.  Derived by elimination.
* `sample_not_unique` : a second valid completion exists.
* `open_cells_not_forced` : none of the other 9 blank cells is forced.
* `repaired_unique`   : with one extra clue, `r4c2 = 4`, the completion is
                        unique.  Derived by elimination.

The elimination uses one placement rule, the *last remaining candidate*: a cell
that sees five different symbols in its row, column and box holds the sixth.
No step searches over boards.  Concrete tables are only ever evaluated cell by
cell.
-/

/-! ## Definitions from `SudokuGeneral.lean` (verbatim) -/

structure Board (m n : Nat) where
  cell : Fin (m * n) → Fin (m * n) → Fin (m * n)

structure PartialBoard (m n : Nat) where
  given : Fin (m * n) → Fin (m * n) → Option (Fin (m * n))

def band (m n : Nat) (r : Fin (m * n)) : Nat := r.val / m

def stack (m n : Nat) (c : Fin (m * n)) : Nat := c.val / n

def IsValid {m n : Nat} (b : Board m n) : Prop :=
  (∀ r c₁ c₂, b.cell r c₁ = b.cell r c₂ → c₁ = c₂) ∧
  (∀ c r₁ r₂, b.cell r₁ c = b.cell r₂ c → r₁ = r₂) ∧
  (∀ r₁ c₁ r₂ c₂, band m n r₁ = band m n r₂ → stack m n c₁ = stack m n c₂ →
    b.cell r₁ c₁ = b.cell r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)

def Extends {m n : Nat} (p : PartialBoard m n) (b : Board m n) : Prop :=
  ∀ r c v, p.given r c = some v → b.cell r c = v

/-! ## Specification (verbatim, unchanged) -/

def clue (r c v : Nat) (hr : r < 6 := by decide) (hc : c < 6 := by decide)
    (hv : v < 6 := by decide) : Fin 6 × Fin 6 × Fin 6 :=
  (⟨r, hr⟩, ⟨c, hc⟩, ⟨v, hv⟩)

def sampleClues : List (Fin 6 × Fin 6 × Fin 6) :=
  [ clue 0 0 0, clue 0 3 3, clue 0 4 4
  , clue 1 2 5, clue 1 4 1
  , clue 2 1 2, clue 2 5 0
  , clue 3 0 4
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

/-! ## 1. Six indices -/

/-- To prove something for every index, prove it for `0, …, 5`. -/
theorem fin6_forall {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ x, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨n + 6, h⟩ => absurd h (by omega)

/-! ## 2. Checking a completed grid: one inverse lookup per cell

A grid is valid as soon as each cell can be recovered from its symbol together
with its row, or its column, or its box.  That is 3 × 36 table lookups, instead
of comparing all pairs of cells. -/

def idx : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- The first column of row `r` showing `v`. -/
def colOf (g : Board 2 3) (r v : Fin 6) : Fin 6 :=
  (idx.find? (fun c => g.cell r c == v)).getD 0

/-- The first row of column `c` showing `v`. -/
def rowOf (g : Board 2 3) (c v : Fin 6) : Fin 6 :=
  (idx.find? (fun r => g.cell r c == v)).getD 0

/-- The first cell of box `(k, s)` showing `v`. -/
def boxCellOf (g : Board 2 3) (k s : Nat) (v : Fin 6) : Fin 6 × Fin 6 :=
  ((idx.flatMap fun r => idx.map fun c => (r, c)).find?
    (fun p => band 2 3 p.1 == k && stack 2 3 p.2 == s && g.cell p.1 p.2 == v)).getD (0, 0)

theorem valid_of_lookups (g : Board 2 3)
    (hrow : ∀ r c : Fin 6, colOf g r (g.cell r c) = c)
    (hcol : ∀ r c : Fin 6, rowOf g c (g.cell r c) = r)
    (hbox : ∀ r c : Fin 6, boxCellOf g (band 2 3 r) (stack 2 3 c) (g.cell r c) = (r, c)) :
    IsValid g := by
  refine ⟨?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact (hrow r c₁).symm.trans ((congrArg (colOf g r) h).trans (hrow r c₂))
  · intro c r₁ r₂ h
    exact (hcol r₁ c).symm.trans ((congrArg (rowOf g c) h).trans (hcol r₂ c))
  · intro r₁ c₁ r₂ c₂ hb hs h
    have e : (r₁, c₁) = (r₂, c₂) := by
      rw [← hbox r₁ c₁, ← hbox r₂ c₂, hb, hs, h]
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-! ## 3. Puzzles as clue lists -/

/-- The puzzle given by a clue list, built exactly as `samplePuzzle` is. -/
def puzzleOf (L : List (Fin 6 × Fin 6 × Fin 6)) : PartialBoard 2 3 where
  given r c :=
    match L.find? (fun entry => entry.1 == r && entry.2.1 == c) with
    | some (_, _, v) => some v
    | none => none

theorem samplePuzzle_eq : samplePuzzle = puzzleOf sampleClues := rfl

/-- The board shows the right symbol at every clue of the list. -/
def Agrees (L : List (Fin 6 × Fin 6 × Fin 6)) (b : Board 2 3) : Prop :=
  ∀ e, e ∈ L → b.cell e.1 e.2.1 = e.2.2

/-- A board that agrees with a clue list extends the puzzle built from it. -/
theorem extends_of_agrees {L : List (Fin 6 × Fin 6 × Fin 6)} {g : Board 2 3}
    (h : Agrees L g) : Extends (puzzleOf L) g := by
  intro r c v hg
  dsimp only [puzzleOf] at hg
  split at hg
  · next a b w heq =>
    have hmem := List.mem_of_find?_eq_some heq
    have hp := List.find?_some heq
    simp at hp
    obtain ⟨hr, hc⟩ := hp
    cases hg
    rw [← hr, ← hc]
    exact h _ hmem
  · cases hg

/-! ## 4. The target is a valid completion -/

theorem target_valid : IsValid targetBoard := by
  apply valid_of_lookups
  · apply fin6_forall <;> apply fin6_forall <;> rfl
  · apply fin6_forall <;> apply fin6_forall <;> rfl
  · apply fin6_forall <;> apply fin6_forall <;> rfl

theorem target_agrees : Agrees sampleClues targetBoard := by
  intro e he
  simp [sampleClues, clue] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem target_extends : Extends samplePuzzle targetBoard := by
  rw [samplePuzzle_eq]
  exact extends_of_agrees target_agrees

/-! ## 5. The deduction rules

Three ways to exclude a symbol from a cell, and one way to place a symbol. -/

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

end Rules

/-- **Last remaining candidate.** A symbol that differs from every symbol other
than `v` is `v`. -/
theorem last_candidate {x : Fin 6} (v : Fin 6) (h : ∀ w, w ≠ v → x ≠ w) : x = v :=
  if hx : x = v then hx else absurd rfl (h x hx)

/-! The same rule, once per symbol, taking the five exclusions in increasing order. -/

theorem only0 {x : Fin 6} (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) (h4 : x ≠ 4) (h5 : x ≠ 5) : x = 0 :=
  last_candidate 0 (fin6_forall (fun h => absurd rfl h) (fun _ => h1) (fun _ => h2) (fun _ => h3) (fun _ => h4) (fun _ => h5))

theorem only1 {x : Fin 6} (h0 : x ≠ 0) (h2 : x ≠ 2) (h3 : x ≠ 3) (h4 : x ≠ 4) (h5 : x ≠ 5) : x = 1 :=
  last_candidate 1 (fin6_forall (fun _ => h0) (fun h => absurd rfl h) (fun _ => h2) (fun _ => h3) (fun _ => h4) (fun _ => h5))

theorem only2 {x : Fin 6} (h0 : x ≠ 0) (h1 : x ≠ 1) (h3 : x ≠ 3) (h4 : x ≠ 4) (h5 : x ≠ 5) : x = 2 :=
  last_candidate 2 (fin6_forall (fun _ => h0) (fun _ => h1) (fun h => absurd rfl h) (fun _ => h3) (fun _ => h4) (fun _ => h5))

theorem only3 {x : Fin 6} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h4 : x ≠ 4) (h5 : x ≠ 5) : x = 3 :=
  last_candidate 3 (fin6_forall (fun _ => h0) (fun _ => h1) (fun _ => h2) (fun h => absurd rfl h) (fun _ => h4) (fun _ => h5))

theorem only4 {x : Fin 6} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) (h5 : x ≠ 5) : x = 4 :=
  last_candidate 4 (fin6_forall (fun _ => h0) (fun _ => h1) (fun _ => h2) (fun _ => h3) (fun h => absurd rfl h) (fun _ => h5))

theorem only5 {x : Fin 6} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) (h4 : x ≠ 4) : x = 5 :=
  last_candidate 5 (fin6_forall (fun _ => h0) (fun _ => h1) (fun _ => h2) (fun _ => h3) (fun _ => h4) (fun h => absurd rfl h))

/-! ## 6. What the eleven clues force -/

/-- A completion of the puzzle agrees with its eleven clues. -/
theorem agrees_of_extends_sample {b : Board 2 3} (he : Extends samplePuzzle b) :
    Agrees sampleClues b := by
  intro e hmem
  simp [sampleClues, clue] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact he _ _ _ rfl

/-- The nine blank cells that the clues do not determine. -/
def openCells : List (Fin 6 × Fin 6) :=
  [(3, 3), (3, 4), (3, 5), (4, 2), (4, 5), (5, 2), (5, 3), (5, 4), (5, 5)]

/-- **Sixteen blank cells are forced.**  Each line places one symbol by the
last-remaining-candidate rule; the comment names where the other five symbols
are seen. -/
theorem forced_of_agrees (b : Board 2 3) (hv : IsValid b) (ha : Agrees sampleClues b) :
    ∀ r c : Fin 6, (r, c) ∉ openCells → b.cell r c = targetBoard.cell r c := by
  -- the eleven clues
  have h00 : b.cell 0 0 = 0 := ha (clue 0 0 0) (by simp [sampleClues])
  have h03 : b.cell 0 3 = 3 := ha (clue 0 3 3) (by simp [sampleClues])
  have h04 : b.cell 0 4 = 4 := ha (clue 0 4 4) (by simp [sampleClues])
  have h12 : b.cell 1 2 = 5 := ha (clue 1 2 5) (by simp [sampleClues])
  have h14 : b.cell 1 4 = 1 := ha (clue 1 4 1) (by simp [sampleClues])
  have h21 : b.cell 2 1 = 2 := ha (clue 2 1 2) (by simp [sampleClues])
  have h25 : b.cell 2 5 = 0 := ha (clue 2 5 0) (by simp [sampleClues])
  have h30 : b.cell 3 0 = 4 := ha (clue 3 0 4) (by simp [sampleClues])
  have h41 : b.cell 4 1 = 3 := ha (clue 4 1 3) (by simp [sampleClues])
  have h43 : b.cell 4 3 = 5 := ha (clue 4 3 5) (by simp [sampleClues])
  have h51 : b.cell 5 1 = 0 := ha (clue 5 1 0) (by simp [sampleClues])
  -- sixteen deductions
  -- r0c1 = 1: row shows 0, 3, 4; column shows 2; box shows 5
  have h01 : b.cell 0 1 = 1 :=
    only1 (row_ne hv h00) (col_ne hv h21) (row_ne hv h03) (row_ne hv h04) (box_ne hv h12)
  -- r0c2 = 2: row shows 0, 1, 3, 4; column shows 5
  have h02 : b.cell 0 2 = 2 :=
    only2 (row_ne hv h00) (row_ne hv h01) (row_ne hv h03) (row_ne hv h04) (col_ne hv h12)
  -- r0c5 = 5: row shows 0, 1, 2, 3, 4
  have h05 : b.cell 0 5 = 5 :=
    only5 (row_ne hv h00) (row_ne hv h01) (row_ne hv h02) (row_ne hv h03) (row_ne hv h04)
  -- r1c0 = 3: row shows 1, 5; column shows 0, 4; box shows 2
  have h10 : b.cell 1 0 = 3 :=
    only3 (col_ne hv h00) (row_ne hv h14) (box_ne hv h02) (col_ne hv h30) (row_ne hv h12)
  -- r1c1 = 4: row shows 1, 3, 5; column shows 0, 2
  have h11 : b.cell 1 1 = 4 :=
    only4 (col_ne hv h51) (row_ne hv h14) (col_ne hv h21) (row_ne hv h10) (row_ne hv h12)
  -- r1c5 = 2: row shows 1, 3, 4, 5; column shows 0
  have h15 : b.cell 1 5 = 2 :=
    only2 (col_ne hv h25) (row_ne hv h14) (row_ne hv h10) (row_ne hv h11) (row_ne hv h12)
  -- r1c3 = 0: row shows 1, 2, 3, 4, 5
  have h13 : b.cell 1 3 = 0 :=
    only0 (row_ne hv h14) (row_ne hv h15) (row_ne hv h10) (row_ne hv h11) (row_ne hv h12)
  -- r3c1 = 5: row shows 4; column shows 0, 1, 2, 3
  have h31 : b.cell 3 1 = 5 :=
    only5 (col_ne hv h51) (col_ne hv h01) (col_ne hv h21) (col_ne hv h41) (row_ne hv h30)
  -- r2c0 = 1: row shows 0, 2; column shows 3, 4; box shows 5
  have h20 : b.cell 2 0 = 1 :=
    only1 (row_ne hv h25) (row_ne hv h21) (col_ne hv h10) (col_ne hv h30) (box_ne hv h31)
  -- r2c2 = 3: row shows 0, 1, 2; column shows 5; box shows 4
  have h22 : b.cell 2 2 = 3 :=
    only3 (row_ne hv h25) (row_ne hv h20) (row_ne hv h21) (box_ne hv h30) (col_ne hv h12)
  -- r2c3 = 4: row shows 0, 1, 2, 3; column shows 5
  have h23 : b.cell 2 3 = 4 :=
    only4 (row_ne hv h25) (row_ne hv h20) (row_ne hv h21) (row_ne hv h22) (col_ne hv h43)
  -- r2c4 = 5: row shows 0, 1, 2, 3, 4
  have h24 : b.cell 2 4 = 5 :=
    only5 (row_ne hv h25) (row_ne hv h20) (row_ne hv h21) (row_ne hv h22) (row_ne hv h23)
  -- r3c2 = 0: row shows 4, 5; column shows 2, 3; box shows 1
  have h32 : b.cell 3 2 = 0 :=
    only0 (box_ne hv h20) (col_ne hv h02) (col_ne hv h22) (row_ne hv h30) (row_ne hv h31)
  -- r4c0 = 2: row shows 3, 5; column shows 0, 1, 4
  have h40 : b.cell 4 0 = 2 :=
    only2 (col_ne hv h00) (col_ne hv h20) (row_ne hv h41) (col_ne hv h30) (row_ne hv h43)
  -- r4c4 = 0: row shows 2, 3, 5; column shows 1, 4
  have h44 : b.cell 4 4 = 0 :=
    only0 (col_ne hv h14) (row_ne hv h40) (row_ne hv h41) (col_ne hv h04) (row_ne hv h43)
  -- r5c0 = 5: row shows 0; column shows 1, 2, 3, 4
  have h50 : b.cell 5 0 = 5 :=
    only5 (row_ne hv h51) (col_ne hv h20) (col_ne hv h40) (col_ne hv h10) (col_ne hv h30)
  -- every cell outside `openCells` is now known
  apply fin6_forall <;> apply fin6_forall <;> intro hopen <;>
    first
      | assumption
      | exact absurd (by simp [openCells]) hopen

theorem sample_forced (b : Board 2 3) (hv : IsValid b) (he : Extends samplePuzzle b) :
    ∀ r c : Fin 6, (r, c) ∉ openCells → b.cell r c = targetBoard.cell r c :=
  forced_of_agrees b hv (agrees_of_extends_sample he)

/-! ## 7. `sample_unique` is false: a second completion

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
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

/-! ### A third completion: every open cell is genuinely open

`alt2Board` differs from the target in all nine cells of `openCells`, so
`sample_forced` cannot be improved: no further cell is determined by the clues. -/

def alt2Rows : List (List (Fin 6)) :=
  [ [0, 1, 2, 3, 4, 5]
  , [3, 4, 5, 0, 1, 2]
  , [1, 2, 3, 4, 5, 0]
  , [4, 5, 0, 2, 3, 1]
  , [2, 3, 1, 5, 0, 4]
  , [5, 0, 4, 1, 2, 3] ]

def alt2Board : Board 2 3 where
  cell r c := (alt2Rows.getD r.val []).getD c.val 0

theorem alt2_valid : IsValid alt2Board := by
  apply valid_of_lookups
  · apply fin6_forall <;> apply fin6_forall <;> rfl
  · apply fin6_forall <;> apply fin6_forall <;> rfl
  · apply fin6_forall <;> apply fin6_forall <;> rfl

theorem alt2_agrees : Agrees sampleClues alt2Board := by
  intro e he
  simp [sampleClues, clue] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem alt2_extends : Extends samplePuzzle alt2Board := by
  rw [samplePuzzle_eq]
  exact extends_of_agrees alt2_agrees

theorem alt2_differs_on_open : ∀ r c : Fin 6, (r, c) ∈ openCells →
    alt2Board.cell r c ≠ targetBoard.cell r c := by
  intro r c hmem
  simp [openCells] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (by simp : (2 : Fin 6) ≠ 1)
  · exact (by simp : (3 : Fin 6) ≠ 2)
  · exact (by simp : (1 : Fin 6) ≠ 3)
  · exact (by simp : (1 : Fin 6) ≠ 4)
  · exact (by simp : (4 : Fin 6) ≠ 1)
  · exact (by simp : (4 : Fin 6) ≠ 1)
  · exact (by simp : (1 : Fin 6) ≠ 2)
  · exact (by simp : (2 : Fin 6) ≠ 3)
  · exact (by simp : (3 : Fin 6) ≠ 4)

/-- No open cell is forced: some valid completion disagrees with the target there. -/
theorem open_cells_not_forced (r c : Fin 6) (h : (r, c) ∈ openCells) :
    ∃ g : Board 2 3, IsValid g ∧ Extends samplePuzzle g ∧ g.cell r c ≠ targetBoard.cell r c :=
  ⟨alt2Board, alt2_valid, alt2_extends, alt2_differs_on_open r c h⟩

/-! ## 8. A repair: one more clue makes the solution unique

Any one of the four cells of the rectangle works.  Here: `r4c2 = 4`. -/

def repairedClues : List (Fin 6 × Fin 6 × Fin 6) :=
  sampleClues ++ [clue 4 2 4]

def repairedPuzzle : PartialBoard 2 3 := puzzleOf repairedClues

theorem target_extends_repaired : Extends repairedPuzzle targetBoard := by
  apply extends_of_agrees
  intro e he
  simp [repairedClues, sampleClues, clue] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem agrees_of_extends_repaired {b : Board 2 3} (he : Extends repairedPuzzle b) :
    Agrees repairedClues b := by
  intro e hmem
  simp [repairedClues, sampleClues, clue] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact he _ _ _ rfl

/-- **The repaired puzzle has exactly one solution.** -/
theorem repaired_unique (b : Board 2 3) (hv : IsValid b) (he : Extends repairedPuzzle b) :
    b = targetBoard := by
  have ha := agrees_of_extends_repaired he
  -- the 27 cells settled by the original eleven clues
  have hF := forced_of_agrees b hv
    (fun e hmem => ha e (List.mem_append_left _ hmem))
  have h00 : b.cell 0 0 = 0 := hF 0 0 (by simp [openCells])
  have h01 : b.cell 0 1 = 1 := hF 0 1 (by simp [openCells])
  have h02 : b.cell 0 2 = 2 := hF 0 2 (by simp [openCells])
  have h03 : b.cell 0 3 = 3 := hF 0 3 (by simp [openCells])
  have h04 : b.cell 0 4 = 4 := hF 0 4 (by simp [openCells])
  have h05 : b.cell 0 5 = 5 := hF 0 5 (by simp [openCells])
  have h10 : b.cell 1 0 = 3 := hF 1 0 (by simp [openCells])
  have h11 : b.cell 1 1 = 4 := hF 1 1 (by simp [openCells])
  have h12 : b.cell 1 2 = 5 := hF 1 2 (by simp [openCells])
  have h13 : b.cell 1 3 = 0 := hF 1 3 (by simp [openCells])
  have h14 : b.cell 1 4 = 1 := hF 1 4 (by simp [openCells])
  have h15 : b.cell 1 5 = 2 := hF 1 5 (by simp [openCells])
  have h20 : b.cell 2 0 = 1 := hF 2 0 (by simp [openCells])
  have h21 : b.cell 2 1 = 2 := hF 2 1 (by simp [openCells])
  have h22 : b.cell 2 2 = 3 := hF 2 2 (by simp [openCells])
  have h23 : b.cell 2 3 = 4 := hF 2 3 (by simp [openCells])
  have h24 : b.cell 2 4 = 5 := hF 2 4 (by simp [openCells])
  have h25 : b.cell 2 5 = 0 := hF 2 5 (by simp [openCells])
  have h30 : b.cell 3 0 = 4 := hF 3 0 (by simp [openCells])
  have h31 : b.cell 3 1 = 5 := hF 3 1 (by simp [openCells])
  have h32 : b.cell 3 2 = 0 := hF 3 2 (by simp [openCells])
  have h40 : b.cell 4 0 = 2 := hF 4 0 (by simp [openCells])
  have h41 : b.cell 4 1 = 3 := hF 4 1 (by simp [openCells])
  have h43 : b.cell 4 3 = 5 := hF 4 3 (by simp [openCells])
  have h44 : b.cell 4 4 = 0 := hF 4 4 (by simp [openCells])
  have h50 : b.cell 5 0 = 5 := hF 5 0 (by simp [openCells])
  have h51 : b.cell 5 1 = 0 := hF 5 1 (by simp [openCells])
  -- the twelfth clue
  have h42 : b.cell 4 2 = 4 := ha (clue 4 2 4) (by simp [repairedClues])
  -- eight more deductions
  -- r4c5 = 1: row shows 0, 2, 3, 4, 5
  have h45 : b.cell 4 5 = 1 :=
    only1 (row_ne hv h44) (row_ne hv h40) (row_ne hv h41) (row_ne hv h42) (row_ne hv h43)
  -- r3c5 = 3: row shows 0, 4, 5; column shows 1, 2
  have h35 : b.cell 3 5 = 3 :=
    only3 (row_ne hv h32) (col_ne hv h45) (col_ne hv h15) (row_ne hv h30) (row_ne hv h31)
  -- r3c4 = 2: row shows 0, 3, 4, 5; column shows 1
  have h34 : b.cell 3 4 = 2 :=
    only2 (row_ne hv h32) (col_ne hv h14) (row_ne hv h35) (row_ne hv h30) (row_ne hv h31)
  -- r3c3 = 1: row shows 0, 2, 3, 4, 5
  have h33 : b.cell 3 3 = 1 :=
    only1 (row_ne hv h32) (row_ne hv h34) (row_ne hv h35) (row_ne hv h30) (row_ne hv h31)
  -- r5c2 = 1: row shows 0, 5; column shows 2, 3, 4
  have h52 : b.cell 5 2 = 1 :=
    only1 (row_ne hv h51) (col_ne hv h02) (col_ne hv h22) (col_ne hv h42) (row_ne hv h50)
  -- r5c3 = 2: row shows 0, 1, 5; column shows 3, 4
  have h53 : b.cell 5 3 = 2 :=
    only2 (row_ne hv h51) (row_ne hv h52) (col_ne hv h03) (col_ne hv h23) (row_ne hv h50)
  -- r5c4 = 3: row shows 0, 1, 2, 5; column shows 4
  have h54 : b.cell 5 4 = 3 :=
    only3 (row_ne hv h51) (row_ne hv h52) (row_ne hv h53) (col_ne hv h04) (row_ne hv h50)
  -- r5c5 = 4: row shows 0, 1, 2, 3, 5
  have h55 : b.cell 5 5 = 4 :=
    only4 (row_ne hv h51) (row_ne hv h52) (row_ne hv h53) (row_ne hv h54) (row_ne hv h50)
  -- all 36 cells are known
  have hall : ∀ r c : Fin 6, b.cell r c = targetBoard.cell r c := by
    apply fin6_forall <;> apply fin6_forall <;> assumption
  match b, hall with
  | ⟨_⟩, hall => exact congrArg Board.mk (funext fun r => funext fun c => hall r c)
