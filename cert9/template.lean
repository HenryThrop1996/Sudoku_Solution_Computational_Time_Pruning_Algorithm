/-!
# A proof-carrying certificate that a 21-clue 9×9 Sudoku has one solution

Self-contained Lean 4 (core only, no imports).

`solveBlanks` in `SudokuGeneral.lean` settles uniqueness by searching, and on
this puzzle the search did not finish in fifteen minutes.  Here the search is
done outside Lean, by an untrusted program, and only its *trace* is brought in:
a tree of forced single deductions, case splits and local contradictions.  A
small checker `checkUnique` replays the tree, and `checkUnique_sound` proves once
and for all that an accepted tree implies uniqueness.  The theorem about the
puzzle is then a single evaluation of the checker, carried out by Lean's kernel.

* `UniqueCert`        : the certificate type.
* `checkUnique`       : the checker.
* `checkUnique_sound` : an accepted certificate proves validity, extension and uniqueness.
* `hard9x9_unique`    : `HasUniqueCompletion hard9x9Puzzle`.
-/

/-! ## Definitions from `SudokuGeneral.lean` (verbatim) -/

@@GENERAL_DEFS@@
@@HASUNIQUE@@

@@BOARD_EXT@@

/-! ## 1. Certificates -/

/-- A deduction and case-split refutation tree for a 9×9 puzzle.  Cells are
numbered `0 … 80` row by row; symbols are `0 … 8`.

* `solved`             : every cell is filled and the grid is the claimed solution.
* `contradiction i`    : every symbol is ruled out at cell `i` by its row, column or box.
* `forced i v rest`    : every symbol but `v` is ruled out at cell `i`; write `v` and go on.
* `caseSplit i alts`   : consider the symbols that cell `i` may still hold; `alts` treats them in turn.
* `alt v sub others`   : inside a case split, `sub` treats the case "cell holds `v`" and `others` the
                         larger symbols; the symbols skipped before `v` must be ruled out.
* `noMoreAlts`         : inside a case split, every remaining symbol is ruled out. -/
inductive UniqueCert where
  | solved : UniqueCert
  | contradiction (cell : Nat) : UniqueCert
  | forced (cell val : Nat) (rest : UniqueCert) : UniqueCert
  | caseSplit (cell : Nat) (alts : UniqueCert) : UniqueCert
  | alt (val : Nat) (sub : UniqueCert) (others : UniqueCert) : UniqueCert
  | noMoreAlts : UniqueCert

/-! ## 2. The checker

Cells are numbered `j = 9 * row + column`.  The working state is five numbers.
Four of them are bit sets, so that the kernel replays each step with a handful
of arithmetic operations on big numbers:

* `filled` : bit `j` is set when cell `j` has been filled;
* `rows`   : bit `9 * r + v` is set when row `r` already shows symbol `v`;
* `cols`, `boxes` : the same for columns and boxes;
* `onSol`  : every symbol written so far is the one the claimed solution has there.

The claimed solution is likewise packed into one number, four bits per cell. -/

/-! The two bounds below are stated once, as lemmas, so that the definitions which
build a `Fin` carry a one-line proof term.  The kernel copies those terms every
time it unfolds a definition, and an inlined `omega` proof made each step of
the replay about a hundred times slower. -/

theorem div9_lt {j : Nat} (h : j < 81) : j / 9 < 3 * 3 := by omega

theorem mod9_lt (j : Nat) : j % 9 < 3 * 3 := by omega

/-- The symbol of board `b` at cell number `j`. -/
def cellAt (b : Board 3 3) (j : Nat) : Nat :=
  if h : j < 81 then (b.cell ⟨j / 9, div9_lt h⟩ ⟨j % 9, mod9_lt j⟩).val else 0

/-- The clue of puzzle `p` at cell number `j`, as `0` or `symbol + 1`. -/
def clueAt (p : PartialBoard 3 3) (j : Nat) : Nat :=
  if h : j < 81 then
    match p.given ⟨j / 9, div9_lt h⟩ ⟨j % 9, mod9_lt j⟩ with
    | none => 0
    | some v => v.val + 1
  else 0

/-- The number of the box containing cell `j`. -/
def boxOf (j : Nat) : Nat := j / 27 * 3 + j % 9 / 3

structure State where
  filled : Nat
  rows : Nat
  cols : Nat
  boxes : Nat
  onSol : Bool

/-- The digit stored for cell `j` in a packed grid `code` (four bits per cell). -/
def digit (code j : Nat) : Nat := (code >>> (4 * j)) &&& 15

/-- Write symbol `v` into cell `j`.  `code` is the packed claimed solution. -/
def State.place (s : State) (code j v : Nat) : State :=
  { filled := s.filled ||| 2 ^ j
    rows := s.rows ||| 2 ^ (9 * (j / 9) + v)
    cols := s.cols ||| 2 ^ (9 * (j % 9) + v)
    boxes := s.boxes ||| 2 ^ (9 * boxOf j + v)
    onSol := s.onSol && digit code j == v + 1 }

/-- The symbols already shown in the row, the column or the box of cell `j`:
bit `w` (for `w < 9`) is set when `w` is ruled out there. -/
def State.used (s : State) (j : Nat) : Nat :=
  (s.rows >>> (9 * (j / 9))) ||| (s.cols >>> (9 * (j % 9))) ||| (s.boxes >>> (9 * boxOf j))

/-- Every symbol `w` with `lo ≤ w < hi` is ruled out: bits `lo … hi - 1` of `used`
are all set. -/
def excludedRange (used lo hi : Nat) : Bool :=
  (used >>> lo) &&& (2 ^ (hi - lo) - 1) == 2 ^ (hi - lo) - 1

/-- The state holding exactly the clues of `p`. -/
def initState (p : PartialBoard 3 3) (code : Nat) : State :=
  (List.range 81).foldl
    (fun s j => match clueAt p j with
      | 0 => s
      | x + 1 => s.place code j x)
    ⟨0, 0, 0, 0, true⟩

/-- Pack a board into one number, four bits per cell, storing `symbol + 1`. -/
def packBoard (b : Board 3 3) : Nat :=
  (List.range 81).foldl (fun acc j => acc ||| ((cellAt b j + 1) <<< (4 * j))) 0

/-- `code` stores `symbol + 1` of board `b` for every cell. -/
def codeMatches (b : Board 3 3) (code : Nat) : Bool :=
  (List.range 81).all fun j => digit code j == cellAt b j + 1

/-- Replay a certificate.  The middle argument is `none` between deductions and
`some (i, lo)` inside a case split on cell `i` whose symbols below `lo` are done. -/
def checkCert (code : Nat) : State → Option (Nat × Nat) → UniqueCert → Bool
  | s, none, .solved => s.filled == 2 ^ 81 - 1 && s.onSol
  | s, none, .contradiction i =>
      Nat.blt i 81 && !s.filled.testBit i && excludedRange (s.used i) 0 9
  | s, none, .forced i v rest =>
      Nat.blt i 81 && Nat.blt v 9 && !s.filled.testBit i &&
        excludedRange (s.used i) 0 v && excludedRange (s.used i) (v + 1) 9 &&
        checkCert code (s.place code i v) none rest
  | s, none, .caseSplit i alts =>
      Nat.blt i 81 && !s.filled.testBit i && checkCert code s (some (i, 0)) alts
  | s, some (i, lo), .alt v sub others =>
      Nat.ble lo v && Nat.blt v 9 && excludedRange (s.used i) lo v &&
        checkCert code (s.place code i v) none sub &&
        checkCert code s (some (i, v + 1)) others
  | s, some (i, lo), .noMoreAlts => excludedRange (s.used i) lo 9
  | _, _, _ => false

instance (b : Board 3 3) : Decidable (IsValid b) := by
  unfold IsValid; exact inferInstance

instance (p : PartialBoard 3 3) (b : Board 3 3) : Decidable (Extends p b) := by
  unfold Extends; exact inferInstance

/-- The checker: the claimed solution is valid, it extends the puzzle, and the
certificate shows that nothing else does. -/
def checkUnique (p : PartialBoard 3 3) (sol : Board 3 3) (cert : UniqueCert) : Bool :=
  (if IsValid sol then true else false) && (if Extends p sol then true else false) &&
    codeMatches sol (packBoard sol) &&
    checkCert (packBoard sol) (initState p (packBoard sol)) none cert

/-! ## 3. Soundness -/

theorem cellAt_lt (b : Board 3 3) (j : Nat) : cellAt b j < 9 := by
  unfold cellAt
  by_cases h : j < 81
  · rw [dif_pos h]
    have := (b.cell ⟨j / 9, by omega⟩ ⟨j % 9, by omega⟩).isLt
    omega
  · rw [dif_neg h]; omega

theorem cell_congr (b : Board 3 3) {r r' c c' : Fin (3 * 3)}
    (hr : r'.val = r.val) (hc : c'.val = c.val) : b.cell r' c' = b.cell r c := by
  rw [Fin.ext hr, Fin.ext hc]

theorem cellAt_mk (b : Board 3 3) (r c : Fin (3 * 3)) :
    cellAt b (9 * r.val + c.val) = (b.cell r c).val := by
  have hr := r.isLt
  have hc := c.isLt
  have h : 9 * r.val + c.val < 81 := by omega
  unfold cellAt
  rw [dif_pos h]
  exact congrArg Fin.val (cell_congr b
    (by show (9 * r.val + c.val) / 9 = r.val; omega)
    (by show (9 * r.val + c.val) % 9 = c.val; omega))

/-- Two different cells that share a row, a column or a box show different symbols. -/
theorem cell_ne_of_peer {b : Board 3 3} (hv : IsValid b) {r₁ c₁ r₂ c₂ : Fin (3 * 3)}
    (hne : r₁ ≠ r₂ ∨ c₁ ≠ c₂)
    (hp : r₁ = r₂ ∨ c₁ = c₂ ∨ (r₁.val / 3 = r₂.val / 3 ∧ c₁.val / 3 = c₂.val / 3)) :
    b.cell r₁ c₁ ≠ b.cell r₂ c₂ := by
  intro e
  rcases hp with h | h | ⟨h₁, h₂⟩
  · rw [h] at e
    have hc := hv.1 r₂ c₁ c₂ e
    rcases hne with k | k
    · exact k h
    · exact k hc
  · rw [h] at e
    have hr := hv.2.1 c₂ r₁ r₂ e
    rcases hne with k | k
    · exact k hr
    · exact k h
  · obtain ⟨hr, hc⟩ := hv.2.2 r₁ c₁ r₂ c₂ h₁ h₂ e
    rcases hne with k | k
    · exact k hr
    · exact k hc

/-- The same, for cell numbers. -/
theorem cellAt_ne_of_peer {b : Board 3 3} (hv : IsValid b) {i j : Nat}
    (hi : i < 81) (hj : j < 81) (hne : j ≠ i)
    (hp : j / 9 = i / 9 ∨ j % 9 = i % 9 ∨ boxOf j = boxOf i) :
    cellAt b i ≠ cellAt b j := by
  intro e
  unfold cellAt at e
  rw [dif_pos hi, dif_pos hj] at e
  refine cell_ne_of_peer hv (r₁ := ⟨i / 9, by omega⟩) (c₁ := ⟨i % 9, by omega⟩)
    (r₂ := ⟨j / 9, by omega⟩) (c₂ := ⟨j % 9, by omega⟩) ?_ ?_ (Fin.ext e)
  · by_cases hrow : i / 9 = j / 9
    · right
      intro hc
      have hc' : i % 9 = j % 9 := congrArg Fin.val hc
      omega
    · left
      intro hr
      exact hrow (congrArg Fin.val hr)
  · rcases hp with h | h | h
    · exact Or.inl (Fin.ext h.symm)
    · exact Or.inr (Or.inl (Fin.ext h.symm))
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · show i / 9 / 3 = j / 9 / 3
        unfold boxOf at h; omega
      · show i % 9 / 3 = j % 9 / 3
        unfold boxOf at h; omega

/-- Setting one more bit: the new bit, or an old one. -/
theorem testBit_or_two_pow (a k m : Nat) :
    (a ||| 2 ^ k).testBit m = true ↔ a.testBit m = true ∨ k = m := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  simp

/-- What the state means for a board `b`: every set bit of a row, column or box
set is witnessed by a filled cell of that row, column or box showing that
symbol in `b`; and while `onSol` holds, `b` shows on every filled cell the symbol
packed in `code`. -/
structure StateOK (b : Board 3 3) (code : Nat) (s : State) : Prop where
  filled_sol : s.onSol = true → ∀ j, s.filled.testBit j = true → digit code j = cellAt b j + 1
  rows : ∀ k, s.rows.testBit k = true →
    ∃ j, j < 81 ∧ s.filled.testBit j = true ∧ j / 9 = k / 9 ∧ cellAt b j = k % 9
  cols : ∀ k, s.cols.testBit k = true →
    ∃ j, j < 81 ∧ s.filled.testBit j = true ∧ j % 9 = k / 9 ∧ cellAt b j = k % 9
  boxes : ∀ k, s.boxes.testBit k = true →
    ∃ j, j < 81 ∧ s.filled.testBit j = true ∧ boxOf j = k / 9 ∧ cellAt b j = k % 9

theorem stateOK_empty (b : Board 3 3) (code : Nat) : StateOK b code ⟨0, 0, 0, 0, true⟩ :=
  ⟨fun _ j h => by simp at h, fun k h => by simp at h, fun k h => by simp at h,
    fun k h => by simp at h⟩

/-- Writing the board's own symbol into a cell keeps the state meaningful. -/
theorem stateOK_place {b : Board 3 3} {code : Nat} {s : State} (hok : StateOK b code s)
    {i v : Nat} (hi : i < 81) (hv9 : v < 9) (e : cellAt b i = v) :
    StateOK b code (s.place code i v) := by
  have hfill : ∀ j, s.filled.testBit j = true → (s.filled ||| 2 ^ i).testBit j = true :=
    fun j h => (testBit_or_two_pow _ _ _).mpr (Or.inl h)
  have hself : (s.filled ||| 2 ^ i).testBit i = true :=
    (testBit_or_two_pow _ _ _).mpr (Or.inr rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hon j hj
    have hon' : (s.onSol && digit code i == v + 1) = true := hon
    rw [Bool.and_eq_true, beq_iff_eq] at hon'
    rcases (testBit_or_two_pow _ _ _).mp hj with h | h
    · exact hok.filled_sol hon'.1 j h
    · rw [← h, e, hon'.2]
  · intro k hk
    rcases (testBit_or_two_pow _ _ _).mp hk with h | h
    · obtain ⟨j, hj, hf, h1, h2⟩ := hok.rows k h
      exact ⟨j, hj, hfill j hf, h1, h2⟩
    · exact ⟨i, hi, hself, by omega, by omega⟩
  · intro k hk
    rcases (testBit_or_two_pow _ _ _).mp hk with h | h
    · obtain ⟨j, hj, hf, h1, h2⟩ := hok.cols k h
      exact ⟨j, hj, hfill j hf, h1, h2⟩
    · exact ⟨i, hi, hself, by omega, by omega⟩
  · intro k hk
    rcases (testBit_or_two_pow _ _ _).mp hk with h | h
    · obtain ⟨j, hj, hf, h1, h2⟩ := hok.boxes k h
      exact ⟨j, hj, hfill j hf, h1, h2⟩
    · exact ⟨i, hi, hself, by omega, by omega⟩

/-- A symbol the state rules out at a blank cell is not the symbol any valid board
compatible with the state shows there. -/
theorem used_sound {b : Board 3 3} {code : Nat} (hv : IsValid b) {s : State}
    (hok : StateOK b code s) {i : Nat} (hi : i < 81) (hblank : s.filled.testBit i = false)
    {w : Nat} (hw : w < 9) (h : (s.used i).testBit w = true) : cellAt b i ≠ w := by
  unfold State.used at h
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight, Bool.or_eq_true, Bool.or_eq_true] at h
  have key : ∀ j, j < 81 → s.filled.testBit j = true →
      (j / 9 = i / 9 ∨ j % 9 = i % 9 ∨ boxOf j = boxOf i) → cellAt b j = w →
      cellAt b i ≠ w := by
    intro j hj hf hp hval e
    have hne : j ≠ i := by
      intro hji; rw [hji, hblank] at hf; cases hf
    exact cellAt_ne_of_peer hv hi hj hne hp (by omega)
  rcases h with (h | h) | h
  · obtain ⟨j, hj, hf, h1, h2⟩ := hok.rows _ h
    exact key j hj hf (Or.inl (by omega)) (by omega)
  · obtain ⟨j, hj, hf, h1, h2⟩ := hok.cols _ h
    exact key j hj hf (Or.inr (Or.inl (by omega))) (by omega)
  · obtain ⟨j, hj, hf, h1, h2⟩ := hok.boxes _ h
    exact key j hj hf (Or.inr (Or.inr (by omega))) (by omega)

/-- The range test reads off single bits. -/
theorem testBit_of_excludedRange {used lo hi w : Nat} (h : excludedRange used lo hi = true)
    (hlo : lo ≤ w) (hw : w < hi) : used.testBit w = true := by
  unfold excludedRange at h
  rw [beq_iff_eq] at h
  have h1 : ((used >>> lo) &&& (2 ^ (hi - lo) - 1)).testBit (w - lo)
      = (2 ^ (hi - lo) - 1).testBit (w - lo) := by rw [h]
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at h1
  have h2 : w - lo < hi - lo := by omega
  have h3 : lo + (w - lo) = w := by omega
  rw [h3] at h1
  simpa [h2] using h1

theorem excluded_sound {b : Board 3 3} {code : Nat} (hv : IsValid b) {s : State}
    (hok : StateOK b code s) {i : Nat} (hi : i < 81) (hblank : s.filled.testBit i = false)
    {lo hi' : Nat} (hhi : hi' ≤ 9) (h : excludedRange (s.used i) lo hi' = true) :
    ∀ w, lo ≤ w → w < hi' → cellAt b i ≠ w := by
  intro w hlo hlt
  exact used_sound hv hok hi hblank (by omega) (testBit_of_excludedRange h hlo hlt)

/-- **Replaying a certificate is sound.**  If the checker accepts from a state that
is meaningful for a valid board `b`, then `b` shows on every cell the symbol
packed in `code`.  Inside a case split on cell `i` with bound `lo`, this is only
claimed for boards whose symbol at `i` is at least `lo`. -/
theorem checkCert_sound (code : Nat) (b : Board 3 3) (hv : IsValid b) :
    ∀ (cert : UniqueCert) (s : State) (mode : Option (Nat × Nat)),
      checkCert code s mode cert = true → StateOK b code s →
      (∀ i lo, mode = some (i, lo) →
        i < 81 ∧ s.filled.testBit i = false ∧ lo ≤ cellAt b i) →
      ∀ j, j < 81 → digit code j = cellAt b j + 1 := by
  intro cert
  induction cert with
  | solved =>
    intro s mode h hok hmode
    cases mode with
    | none =>
      simp only [checkCert, Bool.and_eq_true, beq_iff_eq] at h
      intro j hj
      apply hok.filled_sol h.2
      rw [h.1, Nat.testBit_two_pow_sub_one]
      simpa using hj
    | some m => simp [checkCert] at h
  | contradiction i =>
    intro s mode h hok hmode
    cases mode with
    | none =>
      simp only [checkCert, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨hi, hblank⟩, hex⟩ := h
      exact absurd rfl (excluded_sound hv hok hi hblank (Nat.le_refl 9) hex (cellAt b i)
        (Nat.zero_le _) (cellAt_lt b i))
    | some m => simp [checkCert] at h
  | forced i v rest ih =>
    intro s mode h hok hmode
    cases mode with
    | none =>
      simp only [checkCert, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨hi, hv9⟩, hblank⟩, hlow⟩, hhigh⟩, hrest⟩ := h
      have h1 := excluded_sound hv hok hi hblank (by omega) hlow (cellAt b i) (Nat.zero_le _)
      have h2 := excluded_sound hv hok hi hblank (Nat.le_refl 9) hhigh (cellAt b i)
      have h3 := cellAt_lt b i
      have e : cellAt b i = v := by
        by_cases hlt : cellAt b i < v
        · exact absurd rfl (h1 hlt)
        · by_cases hgt : v + 1 ≤ cellAt b i
          · exact absurd rfl (h2 hgt h3)
          · omega
      exact ih (s.place code i v) none hrest (stateOK_place hok hi hv9 e)
        (fun _ _ hm => by cases hm)
    | some m => simp [checkCert] at h
  | caseSplit i alts ih =>
    intro s mode h hok hmode
    cases mode with
    | none =>
      simp only [checkCert, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨hi, hblank⟩, halts⟩ := h
      refine ih s (some (i, 0)) halts hok ?_
      intro i' lo' hm
      have hm' := Option.some.inj hm
      have e₁ : i = i' := congrArg Prod.fst hm'
      have e₂ : 0 = lo' := congrArg Prod.snd hm'
      rw [← e₁, ← e₂]
      exact ⟨hi, hblank, Nat.zero_le _⟩
    | some m => simp [checkCert] at h
  | alt v sub others ihsub ihothers =>
    intro s mode h hok hmode
    cases mode with
    | none => simp [checkCert] at h
    | some m =>
      obtain ⟨i, lo⟩ := m
      simp only [checkCert, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
      obtain ⟨⟨⟨⟨hlo, hv9⟩, hex⟩, hsub⟩, hothers⟩ := h
      obtain ⟨hi, hblank, hge⟩ := hmode i lo rfl
      have h1 := excluded_sound hv hok hi hblank (by omega) hex (cellAt b i) hge
      by_cases e : cellAt b i = v
      · exact ihsub (s.place code i v) none hsub (stateOK_place hok hi hv9 e)
          (fun _ _ hm => by cases hm)
      · refine ihothers s (some (i, v + 1)) hothers hok ?_
        intro i' lo' hm
        have hm' := Option.some.inj hm
        have e₁ : i = i' := congrArg Prod.fst hm'
        have e₂ : v + 1 = lo' := congrArg Prod.snd hm'
        rw [← e₁, ← e₂]
        refine ⟨hi, hblank, ?_⟩
        by_cases hlt : cellAt b i < v
        · exact absurd rfl (h1 hlt)
        · show v + 1 ≤ cellAt b i
          omega
  | noMoreAlts =>
    intro s mode h hok hmode
    cases mode with
    | none => simp [checkCert] at h
    | some m =>
      obtain ⟨i, lo⟩ := m
      simp only [checkCert] at h
      obtain ⟨hi, hblank, hge⟩ := hmode i lo rfl
      exact absurd rfl (excluded_sound hv hok hi hblank (Nat.le_refl 9) h (cellAt b i) hge
        (cellAt_lt b i))

/-- A clue of the puzzle is the symbol every completion shows there. -/
theorem clueAt_spec {p : PartialBoard 3 3} {b : Board 3 3} (he : Extends p b) {j x : Nat}
    (h : clueAt p j = x + 1) : j < 81 ∧ x < 9 ∧ cellAt b j = x := by
  unfold clueAt at h
  by_cases hj : j < 81
  · rw [dif_pos hj] at h
    unfold cellAt
    rw [dif_pos hj]
    cases hg : p.given ⟨j / 9, by omega⟩ ⟨j % 9, by omega⟩ with
    | none => rw [hg] at h; cases h
    | some v =>
      rw [hg] at h
      have hx : v.val = x := Nat.succ.inj h
      have hlt := v.isLt
      refine ⟨hj, by omega, ?_⟩
      rw [he _ _ v hg]; exact hx
  · rw [dif_neg hj] at h; cases h

/-- The initial state is meaningful for every completion of the puzzle. -/
theorem stateOK_initState {p : PartialBoard 3 3} {b : Board 3 3} (code : Nat)
    (he : Extends p b) : StateOK b code (initState p code) := by
  have step : ∀ (L : List Nat) (s : State), StateOK b code s →
      StateOK b code (L.foldl
        (fun s j => match clueAt p j with
          | 0 => s
          | x + 1 => s.place code j x) s) := by
    intro L
    induction L with
    | nil => intro s hs; exact hs
    | cons j L ih =>
      intro s hs
      rw [List.foldl_cons]
      apply ih
      cases hc : clueAt p j with
      | zero => exact hs
      | succ x =>
        obtain ⟨hj, hx, e⟩ := clueAt_spec he hc
        exact stateOK_place hs hj hx e
  exact step _ _ (stateOK_empty b code)

theorem checkUnique_sound
    (p : PartialBoard 3 3) (sol : Board 3 3) (cert : UniqueCert)
    (h : checkUnique p sol cert = true) :
    IsValid sol ∧ Extends p sol ∧
    (∀ b : Board 3 3, IsValid b → Extends p b → b = sol) := by
  unfold checkUnique at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, hcode⟩, h₃⟩ := h
  have hvalid : IsValid sol := by
    by_cases hh : IsValid sol
    · exact hh
    · rw [if_neg hh] at h₁; cases h₁
  have hext : Extends p sol := by
    by_cases hh : Extends p sol
    · exact hh
    · rw [if_neg hh] at h₂; cases h₂
  refine ⟨hvalid, hext, ?_⟩
  intro b hvb heb
  -- every cell of `b` shows the symbol packed in the code, and so does `sol`
  have hb := checkCert_sound (packBoard sol) b hvb cert _ none h₃
    (stateOK_initState _ heb) (fun _ _ hm => by cases hm)
  unfold codeMatches at hcode
  rw [List.all_eq_true] at hcode
  apply board_ext
  intro r c
  have hr := r.isLt
  have hc := c.isLt
  have hj : 9 * r.val + c.val < 81 := by omega
  have e₁ := hb _ hj
  have e₂ : digit (packBoard sol) (9 * r.val + c.val) = cellAt sol (9 * r.val + c.val) + 1 :=
    beq_iff_eq.mp (hcode _ (List.mem_range.mpr hj))
  rw [cellAt_mk] at e₁ e₂
  exact Fin.ext (by omega)

/-! ## 4. The 21-clue puzzle, its solution and its certificate

Clues and solution are written as 81 digits, row by row, with `0` for a blank
and `1 … 9` for the symbols `0 … 8`. -/

def hard9x9Clues : List Nat :=
@@CLUES@@

def hard9x9SolutionDigits : List Nat :=
@@SOLUTION@@

def hard9x9Puzzle : PartialBoard 3 3 :=
  ⟨fun r c =>
    match hard9x9Clues.getD (9 * r.val + c.val) 0 with
    | 0 => none
    | x + 1 => if h : x < 3 * 3 then some ⟨x, h⟩ else none⟩

def hard9x9Sol : Board 3 3 :=
  ⟨fun r c => ⟨(hard9x9SolutionDigits.getD (9 * r.val + c.val) 1 - 1) % 9, mod9_lt _⟩⟩

/-- The certificate, produced by `cert9/gen_cert.py`: @@STATS@@. -/
def hard9x9Cert : UniqueCert :=
@@CERT@@
