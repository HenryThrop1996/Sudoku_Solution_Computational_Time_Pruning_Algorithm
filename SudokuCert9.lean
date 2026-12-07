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
/-- `p` has exactly one valid completion. -/
def HasUniqueCompletion {m n : Nat} (p : PartialBoard m n) : Prop :=
  ∃ b : Board m n, IsValid b ∧ Extends p b ∧
    ∀ b' : Board m n, IsValid b' → Extends p b' → b' = b

theorem board_ext {m n : Nat} {g h : Board m n} (e : ∀ r c, g.cell r c = h.cell r c) :
    g = h :=
  match g, h, e with
  | ⟨_⟩, ⟨_⟩, e => congrArg Board.mk (funext fun r => funext fun c => e r c)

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
  [ 8, 0, 0, 0, 0, 0, 0, 0, 0
  , 0, 0, 3, 6, 0, 0, 0, 0, 0
  , 0, 7, 0, 0, 9, 0, 2, 0, 0
  , 0, 5, 0, 0, 0, 7, 0, 0, 0
  , 0, 0, 0, 0, 4, 5, 7, 0, 0
  , 0, 0, 0, 1, 0, 0, 0, 3, 0
  , 0, 0, 1, 0, 0, 0, 0, 6, 8
  , 0, 0, 8, 5, 0, 0, 0, 1, 0
  , 0, 9, 0, 0, 0, 0, 4, 0, 0 ]

def hard9x9SolutionDigits : List Nat :=
  [ 8, 1, 2, 7, 5, 3, 6, 4, 9
  , 9, 4, 3, 6, 8, 2, 1, 7, 5
  , 6, 7, 5, 4, 9, 1, 2, 8, 3
  , 1, 5, 4, 2, 3, 7, 8, 9, 6
  , 3, 6, 9, 8, 4, 5, 7, 2, 1
  , 2, 8, 7, 1, 6, 9, 5, 3, 4
  , 5, 2, 1, 9, 7, 4, 3, 6, 8
  , 4, 3, 8, 5, 2, 6, 9, 1, 7
  , 7, 9, 6, 3, 1, 8, 4, 5, 2 ]

def hard9x9Puzzle : PartialBoard 3 3 :=
  ⟨fun r c =>
    match hard9x9Clues.getD (9 * r.val + c.val) 0 with
    | 0 => none
    | x + 1 => if h : x < 3 * 3 then some ⟨x, h⟩ else none⟩

def hard9x9Sol : Board 3 3 :=
  ⟨fun r c => ⟨(hard9x9SolutionDigits.getD (9 * r.val + c.val) 1 - 1) % 9, mod9_lt _⟩⟩

/-- The certificate, produced by `cert9/gen_cert.py`: 2,932 constructors (1,669 forced deductions, 212 case splits, 313 contradictions), depth 97. -/
def hard9x9Cert : UniqueCert :=
  (.caseSplit 69 (.alt 2 (.caseSplit 60 (.alt 4 (.caseSplit 71 (.alt 1 (.forced 80 6
  (.contradiction 79)) (.alt 6 (.forced 80 1 (.contradiction 79)) (.alt 8 (.caseSplit 80 (.alt 1
  (.forced 79 6 (.caseSplit 75 (.alt 2 (.caseSplit 74 (.alt 4 (.forced 72 5 (.caseSplit 55 (.alt 1
  (.forced 64 3 (.forced 10 0 (.forced 1 5 (.forced 20 3 (.forced 18 4 (.forced 21 7
  (.contradiction 25))))))) (.alt 2 (.caseSplit 20 (.alt 3 (.forced 21 7 (.forced 25 4 (.forced 18
  0 (.forced 10 1 (.forced 64 3 (.forced 23 2 (.forced 26 5 (.forced 44 0 (.forced 1 5 (.forced 46
  7 (.contradiction 37))))))))))) (.alt 5 (.caseSplit 76 (.alt 0 (.forced 77 7 (.caseSplit 58
  (.alt 1 (.caseSplit 43 (.alt 1 (.forced 38 8 (.forced 39 7 (.forced 21 3 (.forced 49 5 (.forced
  31 2 (.forced 67 6 (.forced 57 8 (.forced 30 1 (.forced 50 8 (.forced 51 7 (.forced 29 3
  (.forced 46 1 (.forced 47 6 (.contradiction 45)))))))))))))) (.alt 7 (.caseSplit 50 (.alt 1
  (.forced 39 8 (.forced 30 7 (.forced 21 3 (.forced 49 5 (.forced 31 2 (.forced 67 6
  (.contradiction 57))))))) (.alt 5 (.forced 49 7 (.forced 68 3 (.forced 64 1 (.forced 46 3
  (.forced 10 0 (.contradiction 1)))))) (.alt 8 (.forced 51 5 (.forced 49 7 (.forced 30 1
  (.contradiction 39)))) .noMoreAlts)))) (.alt 8 (.forced 38 1 (.forced 39 7 (.forced 49 5
  (.forced 51 7 (.forced 46 3 (.forced 29 8 (.forced 47 6 (.contradiction 45))))))))
  .noMoreAlts)))) (.alt 6 (.caseSplit 63 (.alt 1 (.forced 67 5 (.forced 68 3 (.contradiction 64)))
  (.alt 3 (.forced 64 1 (.contradiction 54)) (.alt 6 (.caseSplit 64 (.alt 1 (.forced 67 5 (.forced
  54 3 (.caseSplit 30 (.alt 1 (.forced 49 7 (.forced 31 2 (.forced 57 8 (.contradiction 39))))
  (.alt 7 (.forced 49 1 (.forced 45 8 (.forced 50 5 (.forced 51 7 (.forced 46 3 (.forced 29 1
  (.contradiction 38))))))) (.alt 8 (.forced 57 1 (.forced 39 7 (.forced 49 1 (.forced 50 5
  (.forced 45 8 (.forced 51 7 (.forced 46 3 (.forced 29 1 (.contradiction 38)))))))))
  .noMoreAlts)))))) (.alt 3 (.forced 54 1 (.caseSplit 18 (.alt 0 (.forced 10 1 (.contradiction 1))
  (.alt 3 (.forced 21 7 (.forced 45 8 (.forced 38 1 (.forced 29 3 (.forced 39 8 (.forced 30 1
  (.forced 50 5 (.forced 51 7 (.contradiction 46))))))))) (.alt 4 (.caseSplit 39 (.alt 1 (.forced
  38 8 (.forced 43 7 (.forced 45 3 (.forced 29 1 (.forced 25 3 (.forced 21 7 (.forced 30 8
  (.contradiction 34)))))))) (.alt 7 (.forced 21 3 (.forced 57 8 (.forced 30 1 (.forced 49 5
  (.forced 50 8 (.forced 51 7 (.forced 46 1 (.forced 10 0 (.contradiction 1))))))))) (.alt 8
  (.forced 57 3 (.forced 21 7 (.forced 30 1 (.forced 50 5 (.forced 49 7 (.forced 46 1
  (.contradiction 38))))))) .noMoreAlts)))) .noMoreAlts))))) .noMoreAlts))) .noMoreAlts))))
  .noMoreAlts)))) (.alt 7 (.forced 77 0 (.caseSplit 31 (.alt 1 (.forced 58 6 (.forced 67 5
  (.contradiction 49))) (.alt 2 (.caseSplit 23 (.alt 2 (.caseSplit 2 (.alt 1 (.forced 38 8
  (.forced 29 3 (.forced 47 6 (.forced 45 1 (.forced 49 5 (.forced 46 7 (.forced 51 8
  (.contradiction 50)))))))) (.alt 3 (.forced 5 1 (.forced 3 6 (.forced 1 0 (.forced 10 1 (.forced
  64 3 (.forced 68 5 (.forced 4 4 (.forced 7 8 (.forced 13 0 (.forced 6 5 (.forced 15 7 (.forced
  51 8 (.forced 50 7 (.forced 46 5 (.forced 49 1 (.forced 58 6 (.contradiction 67)))))))))))))))))
  (.alt 8 (.forced 38 1 (.forced 29 3 (.forced 47 6 (.forced 45 8 (.forced 27 0 (.forced 35 5
  (.forced 51 7 (.forced 46 5 (.forced 50 1 (.contradiction 49)))))))))) .noMoreAlts)))) (.alt 3
  (.forced 21 7 (.forced 14 1 (.forced 68 5 (.forced 25 4 (.forced 18 0 (.forced 10 3 (.forced 64
  1 (.contradiction 1)))))))) (.alt 7 (.forced 21 3 (.forced 14 1 (.forced 25 4 (.forced 18 0
  (.forced 10 3 (.forced 64 1 (.contradiction 1))))))) .noMoreAlts)))) (.alt 5 (.forced 49 1
  (.forced 58 6 (.contradiction 67))) .noMoreAlts))))) .noMoreAlts))) .noMoreAlts))) (.alt 3
  (.forced 64 1 (.forced 10 0 (.forced 1 5 (.forced 20 3 (.forced 18 4 (.forced 21 7
  (.contradiction 25))))))) .noMoreAlts))))) (.alt 5 (.forced 72 4 (.caseSplit 55 (.alt 1 (.forced
  64 3 (.forced 10 0 (.forced 1 5 (.forced 18 3 (.forced 21 7 (.forced 20 4 (.contradiction
  25))))))) (.alt 2 (.caseSplit 21 (.alt 3 (.forced 20 4 (.forced 25 7 (.caseSplit 39 (.alt 1
  (.forced 38 8 (.contradiction 43)) (.alt 7 (.caseSplit 3 (.alt 1 (.forced 30 8 (.forced 57 6
  (.forced 58 1 (.forced 67 5 (.contradiction 49))))) (.alt 6 (.caseSplit 31 (.alt 1 (.forced 58 6
  (.forced 67 5 (.contradiction 49))) (.alt 2 (.caseSplit 49 (.alt 1 (.forced 30 8 (.forced 50 5
  (.forced 57 1 (.forced 68 3 (.forced 64 1 (.forced 63 6 (.forced 54 3 (.forced 45 8 (.forced 51
  7 (.forced 46 3 (.forced 29 1 (.contradiction 38)))))))))))) (.alt 5 (.caseSplit 46 (.alt 1
  (.forced 64 3 (.forced 10 0 (.forced 18 5 (.contradiction 1)))) (.alt 3 (.forced 64 1 (.forced
  10 0 (.forced 18 5 (.contradiction 1)))) (.alt 7 (.forced 51 8 (.forced 50 1 (.forced 30 8
  (.forced 57 1 (.forced 58 6 (.contradiction 67)))))) .noMoreAlts)))) .noMoreAlts))) (.alt 5
  (.forced 49 1 (.forced 58 6 (.contradiction 67))) .noMoreAlts)))) .noMoreAlts))) (.alt 8
  (.forced 38 1 (.contradiction 43)) .noMoreAlts)))))) (.alt 7 (.caseSplit 43 (.alt 1 (.forced 38
  8 (.contradiction 39)) (.alt 7 (.caseSplit 33 (.alt 0 (.forced 44 5 (.forced 35 3 (.forced 51 8
  (.forced 34 1 (.forced 30 8 (.contradiction 29)))))) (.alt 5 (.forced 51 8 (.forced 44 0
  (.forced 35 3 (.forced 34 1 (.forced 30 8 (.contradiction 29)))))) (.alt 8 (.forced 51 5
  (.forced 30 1 (.forced 49 7 (.forced 50 8 (.contradiction 39))))) .noMoreAlts)))) (.alt 8
  (.forced 38 1 (.contradiction 39)) .noMoreAlts)))) .noMoreAlts))) (.alt 3 (.forced 64 1 (.forced
  10 0 (.forced 1 5 (.forced 18 3 (.forced 21 7 (.forced 20 4 (.contradiction 25)))))))
  .noMoreAlts))))) .noMoreAlts))) (.alt 7 (.caseSplit 21 (.alt 2 (.caseSplit 43 (.alt 1 (.forced
  39 8 (.forced 30 1 (.forced 38 5 (.forced 74 4 (.forced 20 3 (.forced 44 0 (.forced 36 2
  (.forced 29 8 (.forced 2 1 (.forced 72 5 (.forced 10 0 (.forced 18 4 (.forced 26 5 (.forced 35 3
  (.forced 34 7 (.contradiction 25)))))))))))))))) (.alt 7 (.caseSplit 33 (.alt 0 (.forced 44 5
  (.forced 35 3 (.forced 51 8 (.forced 34 1 (.forced 30 8 (.forced 29 5 (.forced 74 4 (.forced 20
  3 (.forced 53 4 (.forced 26 0 (.forced 23 7 (.forced 25 4 (.forced 18 5 (.forced 72 2
  (.contradiction 27))))))))))))))) (.alt 5 (.forced 51 8 (.forced 44 0 (.forced 35 3 (.forced 34
  1 (.forced 30 8 (.contradiction 29)))))) (.alt 8 (.forced 51 5 (.forced 30 1 (.forced 49 7
  (.forced 50 8 (.contradiction 39))))) .noMoreAlts)))) (.alt 8 (.forced 39 1 (.forced 30 8
  (.forced 38 5 (.forced 74 4 (.forced 20 3 (.forced 44 0 (.forced 36 2 (.forced 29 1 (.forced 72
  5 (.forced 37 7 (.forced 46 3 (.forced 64 1 (.forced 10 0 (.forced 18 4 (.forced 26 5 (.forced
  35 3 (.forced 34 7 (.contradiction 25)))))))))))))))))) .noMoreAlts)))) (.alt 3 (.caseSplit 25
  (.alt 4 (.forced 20 5 (.forced 18 0 (.forced 74 4 (.caseSplit 10 (.alt 1 (.forced 1 3 (.forced 7
  8 (.contradiction 2))) (.alt 3 (.forced 1 1 (.forced 55 2 (.forced 2 8 (.forced 9 4 (.forced 64
  5 (.contradiction 72)))))) .noMoreAlts)))))) (.alt 7 (.caseSplit 39 (.alt 1 (.forced 43 8
  (.forced 38 5 (.forced 20 4 (.contradiction 74)))) (.alt 2 (.caseSplit 3 (.alt 1 (.forced 30 8
  (.forced 57 6 (.caseSplit 35 (.alt 0 (.forced 44 5 (.forced 33 7 (.forced 51 8 (.forced 43 1
  (.forced 34 3 (.forced 38 8 (.forced 36 0 (.forced 37 7 (.forced 53 4 (.forced 26 2 (.forced 23
  0 (.forced 14 7 (.forced 15 0 (.forced 6 5 (.forced 5 2 (.forced 77 5 (.forced 50 1 (.forced 67
  1 (.forced 58 2 (.forced 74 4 (.forced 20 5 (.forced 18 4 (.forced 2 3 (.forced 68 3 (.forced 64
  5 (.forced 46 3 (.forced 55 1 (.contradiction 10)))))))))))))))))))))))))))) (.alt 3 (.forced 34
  1 (.forced 29 5 (.forced 20 4 (.contradiction 74)))) (.alt 5 (.forced 44 0 (.forced 33 7
  (.forced 31 1 (.forced 34 3 (.contradiction 29))))) .noMoreAlts)))))) (.alt 6 (.caseSplit 30
  (.alt 1 (.caseSplit 43 (.alt 1 (.caseSplit 38 (.alt 5 (.forced 20 4 (.contradiction 74)) (.alt 8
  (.caseSplit 29 (.alt 3 (.forced 34 8 (.caseSplit 35 (.alt 0 (.forced 44 5 (.forced 51 7
  (.contradiction 33))) (.alt 5 (.forced 51 7 (.forced 49 5 (.forced 46 1 (.forced 47 6
  (.contradiction 45))))) .noMoreAlts)))) (.alt 5 (.forced 20 4 (.contradiction 74))
  .noMoreAlts))) .noMoreAlts))) (.alt 8 (.forced 34 3 (.forced 7 4 (.contradiction 16)))
  .noMoreAlts))) (.alt 8 (.caseSplit 35 (.alt 0 (.forced 44 5 (.forced 33 7 (.forced 51 8 (.forced
  43 1 (.forced 34 3 (.forced 38 8 (.forced 53 4 (.forced 26 2 (.forced 8 3 (.forced 23 0 (.forced
  15 0 (.forced 6 5 (.caseSplit 29 (.alt 1 (.forced 2 4 (.forced 18 5 (.contradiction 20))) (.alt
  5 (.forced 20 4 (.contradiction 74)) .noMoreAlts))))))))))))))) (.alt 3 (.forced 34 1 (.forced
  29 5 (.forced 20 4 (.contradiction 74)))) (.alt 5 (.forced 44 0 (.forced 33 7 (.forced 31 1
  (.forced 34 3 (.contradiction 29))))) .noMoreAlts)))) .noMoreAlts))) .noMoreAlts))) (.alt 8
  (.forced 43 1 (.forced 38 5 (.forced 20 4 (.contradiction 74)))) .noMoreAlts)))) .noMoreAlts)))
  .noMoreAlts))) .noMoreAlts)))) (.alt 6 (.forced 79 1 (.caseSplit 75 (.alt 2 (.caseSplit 34 (.alt
  3 (.caseSplit 74 (.alt 4 (.forced 72 5 (.caseSplit 55 (.alt 1 (.forced 64 3 (.forced 10 0
  (.forced 1 5 (.forced 20 3 (.forced 18 4 (.forced 21 7 (.contradiction 25))))))) (.alt 2
  (.caseSplit 25 (.alt 4 (.caseSplit 21 (.alt 3 (.forced 18 0 (.forced 20 5 (.forced 26 2 (.forced
  23 7 (.forced 77 0 (.forced 14 1 (.forced 3 6 (.forced 7 8 (.forced 10 3 (.forced 2 1
  (.contradiction 1))))))))))) (.alt 7 (.caseSplit 10 (.alt 0 (.forced 18 3 (.forced 17 3 (.forced
  20 5 (.forced 14 1 (.forced 1 1 (.forced 2 8 (.forced 9 4 (.forced 13 6 (.forced 58 1 (.forced
  67 5 (.forced 68 3 (.contradiction 64)))))))))))) (.alt 1 (.forced 64 3 (.caseSplit 49 (.alt 1
  (.forced 30 8 (.contradiction 39)) (.alt 5 (.forced 46 7 (.forced 51 8 (.forced 50 1 (.forced 30
  8 (.contradiction 39))))) (.alt 7 (.forced 46 5 (.forced 51 8 (.forced 50 1 (.forced 30 8
  (.contradiction 39))))) .noMoreAlts))))) (.alt 3 (.forced 18 0 (.forced 20 5 (.forced 64 1
  (.contradiction 1)))) .noMoreAlts)))) .noMoreAlts))) (.alt 7 (.forced 21 3 (.forced 20 5
  (.forced 43 8 (.forced 38 1 (.forced 29 8 (.forced 2 3 (.forced 47 6 (.forced 45 3 (.forced 39 7
  (.forced 30 1 (.forced 49 5 (.forced 51 7 (.contradiction 46))))))))))))) .noMoreAlts))) (.alt 3
  (.forced 64 1 (.forced 10 0 (.forced 1 5 (.forced 20 3 (.forced 18 4 (.forced 21 7
  (.contradiction 25))))))) .noMoreAlts))))) (.alt 5 (.forced 72 4 (.caseSplit 55 (.alt 1 (.forced
  64 3 (.forced 10 0 (.forced 1 5 (.forced 18 3 (.forced 21 7 (.forced 20 4 (.contradiction
  25))))))) (.alt 2 (.caseSplit 43 (.alt 7 (.forced 25 4 (.forced 20 3 (.forced 21 7 (.caseSplit 1
  (.alt 0 (.forced 10 1 (.forced 9 8 (.forced 16 6 (.forced 7 8 (.forced 37 5 (.forced 6 5
  (.forced 51 8 (.forced 33 0 (.forced 44 1 (.forced 38 8 (.contradiction 39))))))))))) (.alt 1
  (.forced 64 3 (.forced 10 0 (.forced 17 3 (.forced 14 1 (.forced 68 5 (.forced 37 5 (.forced 46
  7 (.forced 50 8 (.forced 51 5 (.forced 30 1 (.contradiction 49))))))))))) (.alt 5 (.forced 18 0
  (.forced 10 1 (.forced 9 8 (.forced 16 6 (.forced 7 8 (.forced 37 0 (.forced 6 0 (.forced 17 3
  (.forced 8 2 (.forced 26 5 (.forced 44 1 (.forced 38 8 (.contradiction 39)))))))))))))
  .noMoreAlts))))))) (.alt 8 (.forced 38 1 (.forced 29 8 (.forced 39 7 (.forced 30 1 (.forced 49 5
  (.forced 51 7 (.forced 46 3 (.forced 47 6 (.contradiction 45))))))))) .noMoreAlts))) (.alt 3
  (.forced 64 1 (.forced 10 0 (.forced 1 5 (.forced 18 3 (.forced 21 7 (.forced 20 4
  (.contradiction 25))))))) .noMoreAlts))))) .noMoreAlts))) (.alt 7 (.forced 43 8 (.forced 51 5
  (.forced 33 0 (.forced 44 1 (.forced 38 5 (.forced 74 4 (.forced 20 3 (.forced 21 7
  (.contradiction 39))))))))) (.alt 8 (.forced 43 7 (.forced 51 5 (.forced 33 0 (.forced 44 1
  (.forced 39 8 (.forced 38 5 (.forced 74 4 (.forced 20 3 (.forced 21 7 (.forced 30 1
  (.contradiction 29))))))))))) .noMoreAlts)))) (.alt 7 (.caseSplit 21 (.alt 2 (.caseSplit 34
  (.alt 3 (.caseSplit 43 (.alt 7 (.forced 25 4 (.caseSplit 44 (.alt 0 (.forced 17 3 (.forced 26 5
  (.forced 35 1 (.forced 30 8 (.forced 20 3 (.forced 29 5 (.contradiction 33))))))) (.alt 1
  (.forced 39 8 (.forced 30 1 (.forced 38 5 (.forced 20 3 (.forced 74 4 (.forced 29 8 (.forced 2 1
  (.forced 10 0 (.forced 18 5 (.contradiction 1)))))))))) (.alt 5 (.forced 51 8 (.forced 33 0
  (.forced 35 1 (.forced 30 8 (.forced 29 5 (.forced 20 3 (.forced 74 4 (.forced 26 0 (.forced 18
  5 (.forced 72 2 (.contradiction 27))))))))))) .noMoreAlts))))) (.alt 8 (.forced 39 1 (.forced 30
  8 (.forced 38 5 (.forced 44 0 (.forced 29 1 (.forced 35 5 (.forced 51 7 (.contradiction
  33)))))))) .noMoreAlts))) (.alt 7 (.forced 43 8 (.forced 51 5 (.forced 33 0 (.forced 44 1
  (.contradiction 39))))) (.alt 8 (.forced 30 1 (.forced 43 7 (.forced 51 5 (.forced 49 7 (.forced
  50 8 (.contradiction 39)))))) .noMoreAlts)))) (.alt 3 (.caseSplit 34 (.alt 3 (.caseSplit 38
  (.alt 1 (.caseSplit 29 (.alt 5 (.forced 20 4 (.contradiction 74)) (.alt 8 (.caseSplit 35 (.alt 0
  (.forced 44 5 (.forced 33 7 (.forced 51 8 (.contradiction 43)))) (.alt 1 (.forced 30 2 (.forced
  39 8 (.forced 43 7 (.forced 25 4 (.forced 20 5 (.forced 18 0 (.forced 74 4 (.forced 2 3 (.forced
  10 1 (.contradiction 1)))))))))) (.alt 5 (.forced 44 0 (.forced 33 7 (.forced 51 8
  (.contradiction 43)))) .noMoreAlts)))) .noMoreAlts))) (.alt 5 (.forced 20 4 (.contradiction 74))
  (.alt 8 (.forced 43 7 (.forced 25 4 (.forced 20 5 (.forced 18 0 (.forced 74 4 (.forced 29 1
  (.forced 2 3 (.forced 10 1 (.contradiction 1))))))))) .noMoreAlts)))) (.alt 7 (.forced 43 8
  (.forced 51 5 (.forced 33 0 (.forced 44 1 (.forced 38 5 (.forced 20 4 (.contradiction 74)))))))
  (.alt 8 (.forced 43 7 (.forced 51 5 (.forced 33 0 (.forced 44 1 (.forced 35 3 (.forced 53 4
  (.forced 17 0 (.forced 6 8 (.forced 25 4 (.forced 20 5 (.forced 18 0 (.forced 74 4 (.forced 29 1
  (.forced 30 2 (.forced 2 3 (.forced 7 6 (.forced 3 1 (.contradiction 1))))))))))))))))))
  .noMoreAlts)))) .noMoreAlts))) .noMoreAlts)))) .noMoreAlts))) .noMoreAlts)))) (.alt 8
  (.caseSplit 71 (.alt 1 (.caseSplit 68 (.alt 3 (.forced 64 5 (.forced 63 6 (.contradiction 67)))
  (.alt 5 (.forced 67 6 (.forced 63 3 (.contradiction 64))) (.alt 8 (.caseSplit 80 (.alt 4
  (.forced 79 6 (.caseSplit 64 (.alt 3 (.caseSplit 63 (.alt 5 (.forced 74 1 (.forced 55 2
  (.contradiction 72))) (.alt 6 (.forced 67 5 (.caseSplit 50 (.alt 1 (.forced 49 7 (.forced 31 2
  (.forced 30 8 (.contradiction 39)))) (.alt 5 (.caseSplit 51 (.alt 4 (.caseSplit 55 (.alt 1
  (.forced 74 5 (.forced 72 2 (.forced 10 0 (.forced 15 7 (.forced 54 4 (.forced 1 5 (.forced 18 3
  (.forced 20 4 (.contradiction 25))))))))) (.alt 2 (.caseSplit 54 (.alt 1 (.forced 74 5
  (.contradiction 72)) (.alt 4 (.caseSplit 46 (.alt 1 (.forced 10 0 (.forced 15 7 (.forced 1 5
  (.forced 18 3 (.forced 20 4 (.contradiction 25)))))) (.alt 7 (.forced 49 1 (.forced 58 6
  (.caseSplit 15 (.alt 0 (.forced 10 1 (.forced 6 5 (.forced 33 7 (.forced 31 2 (.forced 30 8
  (.forced 39 7 (.forced 1 0 (.forced 4 4 (.forced 13 7 (.forced 14 3 (.forced 21 2 (.forced 75 1
  (.contradiction 59))))))))))))) (.alt 7 (.caseSplit 13 (.alt 0 (.forced 10 1 (.forced 14 3
  (.forced 59 1 (.forced 5 2 (.forced 21 7 (.contradiction 23)))))) (.alt 4 (.caseSplit 31 (.alt 2
  (.forced 4 0 (.forced 6 5 (.forced 33 0 (.forced 1 1 (.forced 10 0 (.forced 37 5 (.forced 44 8
  (.forced 38 1 (.forced 43 7 (.contradiction 39)))))))))) (.alt 7 (.caseSplit 75 (.alt 1 (.forced
  74 5 (.contradiction 72)) (.alt 2 (.forced 30 8 (.contradiction 39)) (.alt 7 (.caseSplit 21
  (.alt 2 (.forced 30 8 (.contradiction 39)) (.alt 3 (.forced 25 4 (.forced 20 5 (.forced 18 0
  (.forced 10 1 (.contradiction 1))))) .noMoreAlts))) .noMoreAlts)))) .noMoreAlts)))
  .noMoreAlts))) .noMoreAlts))))) .noMoreAlts))) .noMoreAlts))) .noMoreAlts))) (.alt 7 (.forced 46
  1 (.contradiction 49)) .noMoreAlts))) (.alt 7 (.forced 49 1 (.forced 31 2 (.forced 30 8
  (.contradiction 39)))) .noMoreAlts))))) .noMoreAlts))) (.alt 5 (.forced 67 6 (.forced 63 3
  (.forced 74 1 (.forced 55 2 (.contradiction 72))))) .noMoreAlts)))) (.alt 6 (.forced 79 4
  (.caseSplit 64 (.alt 3 (.caseSplit 63 (.alt 5 (.forced 74 1 (.forced 55 2 (.contradiction 72)))
  (.alt 6 (.forced 67 5 (.caseSplit 50 (.alt 1 (.forced 49 7 (.forced 31 2 (.forced 30 8
  (.contradiction 39)))) (.alt 5 (.caseSplit 51 (.alt 4 (.caseSplit 46 (.alt 1 (.forced 10 0
  (.forced 15 7 (.forced 25 3 (.forced 1 5 (.forced 18 4 (.contradiction 20)))))) (.alt 7 (.forced
  49 1 (.caseSplit 47 (.alt 3 (.forced 53 8 (.contradiction 45)) (.alt 6 (.caseSplit 55 (.alt 1
  (.forced 74 5 (.forced 10 0 (.forced 15 7 (.forced 25 3 (.forced 20 4 (.forced 18 5
  (.contradiction 1))))))) (.alt 2 (.forced 58 6 (.caseSplit 54 (.alt 1 (.forced 74 5
  (.contradiction 72)) (.alt 4 (.caseSplit 10 (.alt 0 (.forced 15 7 (.forced 13 4 (.forced 25 3
  (.forced 17 8 (.forced 7 6 (.contradiction 16)))))) (.alt 1 (.caseSplit 33 (.alt 0 (.forced 6 5
  (.forced 15 7 (.forced 25 3 (.forced 1 0 (.forced 18 5 (.forced 20 4 (.forced 37 5 (.forced 44 8
  (.forced 38 1 (.forced 43 7 (.forced 34 1 (.forced 53 3 (.forced 45 8 (.forced 9 3 (.forced 14 0
  (.forced 17 4 (.contradiction 13))))))))))))))))) (.alt 5 (.forced 6 0 (.forced 15 7 (.forced 25
  3 (.forced 1 5 (.forced 20 4 (.forced 37 0 (.forced 44 8 (.forced 17 4 (.forced 13 0 (.forced 14
  3 (.forced 9 8 (.forced 16 6 (.forced 7 8 (.forced 2 3 (.forced 8 2 (.forced 59 1
  (.contradiction 5))))))))))))))))) (.alt 7 (.forced 31 2 (.forced 30 8 (.forced 15 0 (.forced 6
  5 (.forced 39 7 (.forced 1 0 (.forced 4 4 (.forced 13 7 (.forced 14 3 (.forced 21 2 (.forced 75
  1 (.contradiction 59)))))))))))) .noMoreAlts)))) .noMoreAlts))) .noMoreAlts)))) .noMoreAlts)))
  (.alt 8 (.forced 53 3 (.contradiction 45)) .noMoreAlts))))) .noMoreAlts))) (.alt 7 (.forced 46 1
  (.contradiction 49)) .noMoreAlts))) (.alt 7 (.forced 49 1 (.forced 31 2 (.forced 30 8
  (.contradiction 39)))) .noMoreAlts))))) .noMoreAlts))) (.alt 5 (.forced 67 6 (.forced 63 3
  (.forced 74 1 (.forced 55 2 (.contradiction 72))))) .noMoreAlts)))) .noMoreAlts)))
  .noMoreAlts)))) (.alt 6 (.caseSplit 80 (.alt 1 (.forced 79 4 (.caseSplit 67 (.alt 1 (.caseSplit
  74 (.alt 5 (.forced 63 3 (.contradiction 64)) (.alt 6 (.caseSplit 72 (.alt 2 (.forced 75 7
  (.caseSplit 55 (.alt 1 (.caseSplit 1 (.alt 0 (.forced 10 3 (.forced 64 5 (.forced 63 3 (.forced
  46 7 (.forced 49 5 (.forced 68 8 (.forced 50 1 (.forced 37 2 (.forced 54 4 (.forced 18 5
  (.forced 20 4 (.forced 39 8 (.forced 30 2 (.forced 21 3 (.forced 57 6 (.forced 3 1 (.forced 2 8
  (.forced 9 1 (.forced 36 0 (.forced 44 5 (.forced 38 1 (.forced 43 7 (.contradiction
  25))))))))))))))))))))))) (.alt 3 (.forced 64 5 (.forced 63 3 (.forced 46 7 (.forced 49 5
  (.forced 51 4 (.forced 68 8 (.forced 50 1 (.forced 10 0 (.forced 15 7 (.forced 14 3 (.forced 21
  2 (.forced 30 8 (.contradiction 39))))))))))))) (.alt 5 (.forced 64 3 (.forced 63 5 (.forced 46
  7 (.forced 49 5 (.forced 51 4 (.forced 68 8 (.forced 50 1 (.forced 10 0 (.forced 6 0 (.forced 15
  7 (.forced 14 3 (.forced 21 2 (.contradiction 5))))))))))))) .noMoreAlts)))) (.alt 3 (.forced 63
  5 (.contradiction 64)) .noMoreAlts)))) (.alt 5 (.forced 63 3 (.contradiction 64)) .noMoreAlts)))
  .noMoreAlts))) (.alt 5 (.caseSplit 55 (.alt 1 (.forced 63 3 (.contradiction 64)) (.alt 2
  (.caseSplit 68 (.alt 1 (.forced 63 3 (.contradiction 64)) (.alt 3 (.forced 63 1 (.contradiction
  64)) (.alt 8 (.caseSplit 50 (.alt 1 (.forced 49 7 (.forced 31 2 (.forced 30 8 (.contradiction
  39)))) (.alt 5 (.caseSplit 51 (.alt 4 (.caseSplit 46 (.alt 1 (.forced 64 3 (.forced 10 0
  (.forced 15 7 (.forced 25 3 (.forced 1 5 (.forced 18 4 (.contradiction 20))))))) (.alt 3
  (.forced 64 1 (.forced 10 0 (.forced 15 7 (.forced 25 3 (.forced 1 5 (.forced 18 4
  (.contradiction 20))))))) (.alt 7 (.forced 49 1 (.forced 58 6 (.caseSplit 54 (.alt 1 (.forced 63
  3 (.contradiction 64)) (.alt 3 (.forced 63 1 (.contradiction 64)) (.alt 4 (.caseSplit 21 (.alt 2
  (.forced 75 7 (.forced 30 8 (.contradiction 39))) (.alt 3 (.forced 57 1 (.forced 25 7 (.forced
  15 0 (.forced 6 5 (.forced 33 7 (.forced 31 2 (.forced 30 8 (.forced 39 7 (.forced 75 2
  (.caseSplit 1 (.alt 0 (.forced 18 5 (.forced 20 4 (.forced 72 6 (.forced 26 2 (.forced 23 0
  (.forced 77 7 (.forced 14 1 (.forced 10 3 (.forced 9 8 (.forced 64 1 (.forced 63 3
  (.contradiction 45)))))))))))) (.alt 1 (.forced 64 3 (.contradiction 10)) (.alt 3 (.forced 64 1
  (.contradiction 10)) .noMoreAlts))))))))))))) (.alt 7 (.forced 75 2 (.forced 30 8
  (.contradiction 39))) .noMoreAlts)))) .noMoreAlts)))))) .noMoreAlts)))) (.alt 7 (.forced 49 1
  (.forced 58 6 (.forced 46 3 (.forced 64 1 (.forced 63 3 (.forced 10 0 (.forced 54 4 (.forced 18
  5 (.contradiction 1))))))))) .noMoreAlts))) (.alt 7 (.forced 49 1 (.forced 31 2 (.forced 30 8
  (.contradiction 39)))) .noMoreAlts)))) .noMoreAlts)))) (.alt 3 (.forced 63 1 (.contradiction
  64)) .noMoreAlts)))) .noMoreAlts)))) (.alt 4 (.forced 79 1 (.caseSplit 67 (.alt 1 (.caseSplit 74
  (.alt 5 (.forced 63 3 (.contradiction 64)) (.alt 6 (.caseSplit 72 (.alt 2 (.forced 75 7
  (.caseSplit 55 (.alt 1 (.caseSplit 1 (.alt 0 (.forced 10 3 (.forced 64 5 (.forced 63 3 (.forced
  46 7 (.forced 49 5 (.forced 68 8 (.forced 50 1 (.forced 37 2 (.forced 54 4 (.forced 18 5
  (.forced 20 4 (.forced 39 8 (.forced 30 2 (.forced 21 3 (.forced 43 7 (.contradiction
  25)))))))))))))))) (.alt 3 (.forced 64 5 (.forced 63 3 (.forced 46 7 (.forced 49 5 (.forced 51 4
  (.forced 68 8 (.forced 50 1 (.forced 10 0 (.forced 15 7 (.forced 14 3 (.forced 21 2 (.forced 30
  8 (.contradiction 39))))))))))))) (.alt 5 (.forced 64 3 (.forced 63 5 (.forced 46 7 (.forced 49
  5 (.forced 51 4 (.forced 68 8 (.forced 50 1 (.forced 10 0 (.forced 6 0 (.forced 15 7 (.forced 14
  3 (.forced 21 2 (.contradiction 5))))))))))))) .noMoreAlts)))) (.alt 3 (.forced 63 5
  (.contradiction 64)) .noMoreAlts)))) (.alt 5 (.forced 63 3 (.contradiction 64)) .noMoreAlts)))
  .noMoreAlts))) (.alt 5 (.caseSplit 55 (.alt 1 (.forced 63 3 (.contradiction 64)) (.alt 2
  (.caseSplit 68 (.alt 1 (.forced 63 3 (.contradiction 64)) (.alt 3 (.forced 63 1 (.contradiction
  64)) (.alt 8 (.caseSplit 50 (.alt 1 (.forced 49 7 (.forced 31 2 (.forced 30 8 (.contradiction
  39)))) (.alt 5 (.caseSplit 51 (.alt 4 (.caseSplit 15 (.alt 0 (.forced 6 5 (.forced 33 7 (.forced
  43 8 (.forced 34 3 (.forced 53 1 (.forced 49 7 (.forced 46 3 (.forced 64 1 (.contradiction
  10))))))))) (.alt 7 (.caseSplit 46 (.alt 1 (.forced 64 3 (.forced 63 1 (.forced 10 0 (.forced 1
  5 (.forced 37 7 (.forced 43 8 (.forced 38 5 (.forced 74 6 (.forced 53 3 (.forced 47 8 (.forced
  17 8 (.forced 29 3 (.forced 20 4 (.forced 18 3 (.contradiction 9))))))))))))))) (.alt 3 (.forced
  64 1 (.forced 63 3 (.forced 10 0 (.forced 1 5 (.forced 18 4 (.forced 20 3 (.contradiction
  25))))))) (.alt 7 (.forced 49 1 (.forced 58 6 (.caseSplit 21 (.alt 2 (.forced 75 7 (.forced 30 8
  (.contradiction 39))) (.alt 3 (.forced 25 4 (.forced 20 5 (.forced 18 0 (.caseSplit 64 (.alt 1
  (.forced 10 3 (.contradiction 1)) (.alt 3 (.forced 10 1 (.contradiction 1)) .noMoreAlts))))))
  (.alt 7 (.forced 75 2 (.forced 30 8 (.contradiction 39))) .noMoreAlts)))))) .noMoreAlts))))
  .noMoreAlts))) (.alt 7 (.forced 49 1 (.forced 46 3 (.forced 43 8 (.contradiction 53))))
  .noMoreAlts))) (.alt 7 (.forced 49 1 (.forced 31 2 (.forced 30 8 (.contradiction 39))))
  .noMoreAlts)))) .noMoreAlts)))) (.alt 3 (.forced 63 1 (.contradiction 64)) .noMoreAlts))))
  .noMoreAlts)))) .noMoreAlts))) .noMoreAlts))) .noMoreAlts))) (.alt 8 (.caseSplit 60 (.alt 2
  (.caseSplit 58 (.alt 1 (.forced 55 3 (.forced 59 8 (.forced 57 6 (.forced 54 4 (.caseSplit 51
  (.alt 4 (.caseSplit 50 (.alt 1 (.caseSplit 67 (.alt 2 (.forced 75 7 (.caseSplit 10 (.alt 0
  (.forced 15 7 (.forced 14 3 (.forced 21 2 (.forced 3 1 (.forced 30 8 (.contradiction 39))))))
  (.alt 1 (.forced 64 5 (.forced 46 7 (.forced 49 5 (.forced 31 7 (.forced 68 3 (.forced 1 0
  (.forced 6 5 (.forced 33 0 (.forced 15 7 (.forced 5 2 (.forced 21 3 (.forced 18 5 (.forced 20 4
  (.contradiction 25)))))))))))))) .noMoreAlts)))) (.alt 5 (.forced 49 7 (.forced 31 2 (.forced 30
  8 (.contradiction 39)))) .noMoreAlts))) (.alt 5 (.forced 49 7 (.forced 46 1 (.forced 10 0
  (.forced 15 7 (.forced 1 5 (.forced 18 3 (.forced 20 4 (.contradiction 25)))))))) (.alt 7
  (.forced 49 5 (.forced 31 2 (.contradiction 67))) .noMoreAlts)))) (.alt 5 (.forced 49 7 (.forced
  50 1 (.contradiction 46))) (.alt 7 (.forced 49 5 (.forced 50 1 (.contradiction 46)))
  .noMoreAlts)))))))) (.alt 6 (.caseSplit 54 (.alt 1 (.forced 55 3 (.forced 57 8 (.contradiction
  59))) (.alt 3 (.forced 55 1 (.forced 57 8 (.contradiction 59))) (.alt 4 (.caseSplit 55 (.alt 1
  (.caseSplit 57 (.alt 3 (.forced 59 8 (.caseSplit 21 (.alt 2 (.caseSplit 75 (.alt 1 (.caseSplit
  64 (.alt 2 (.forced 67 5 (.contradiction 68)) (.alt 3 (.forced 10 0 (.forced 1 5 (.forced 18 3
  (.forced 46 7 (.forced 20 4 (.forced 25 7 (.forced 15 4 (.forced 51 5 (.forced 50 1
  (.contradiction 49)))))))))) (.alt 5 (.forced 67 2 (.contradiction 68)) .noMoreAlts)))) (.alt 7
  (.caseSplit 43 (.alt 1 (.forced 39 8 (.forced 38 5 (.forced 74 6 (.forced 79 4 (.forced 80 1
  (.forced 71 6 (.forced 44 0 (.forced 36 2 (.forced 72 5 (.forced 63 3 (.forced 18 0 (.forced 10
  3 (.forced 46 7 (.contradiction 37)))))))))))))) (.alt 7 (.caseSplit 15 (.alt 0 (.forced 33 5
  (.forced 51 4 (.contradiction 6))) (.alt 4 (.forced 51 5 (.forced 6 0 (.contradiction 33)))
  (.alt 7 (.caseSplit 30 (.alt 1 (.forced 39 8 (.caseSplit 46 (.alt 3 (.forced 10 0 (.forced 1 5
  (.forced 18 3 (.forced 20 4 (.contradiction 25))))) (.alt 5 (.forced 50 7 (.contradiction 49))
  (.alt 7 (.forced 50 5 (.contradiction 49)) .noMoreAlts))))) (.alt 8 (.forced 39 1 (.caseSplit 46
  (.alt 3 (.forced 10 0 (.forced 1 5 (.forced 18 3 (.forced 20 4 (.contradiction 25))))) (.alt 5
  (.forced 50 7 (.contradiction 49)) (.alt 7 (.forced 50 5 (.contradiction 49)) .noMoreAlts)))))
  .noMoreAlts))) .noMoreAlts)))) (.alt 8 (.forced 39 1 (.forced 38 5 (.forced 74 6 (.forced 44 0
  (.forced 36 2 (.forced 72 5 (.forced 63 3 (.forced 18 0 (.forced 10 3 (.forced 46 7
  (.contradiction 37))))))))))) .noMoreAlts)))) .noMoreAlts))) (.alt 7 (.caseSplit 3 (.alt 1
  (.forced 75 2 (.forced 30 8 (.contradiction 39))) (.alt 2 (.forced 75 1 (.forced 30 8
  (.contradiction 39))) (.alt 6 (.caseSplit 64 (.alt 2 (.caseSplit 75 (.alt 1 (.forced 67 5
  (.contradiction 68)) (.alt 2 (.caseSplit 71 (.alt 1 (.forced 67 5 (.contradiction 68)) (.alt 6
  (.caseSplit 63 (.alt 3 (.caseSplit 20 (.alt 3 (.forced 10 0 (.forced 18 5 (.contradiction 1)))
  (.alt 4 (.forced 25 3 (.caseSplit 15 (.alt 0 (.forced 10 3 (.forced 14 1 (.forced 13 4 (.forced
  17 8 (.contradiction 9))))) (.alt 4 (.forced 7 8 (.forced 17 0 (.forced 13 1 (.forced 67 5
  (.forced 49 7 (.forced 51 5 (.contradiction 6))))))) (.alt 7 (.caseSplit 16 (.alt 4 (.forced 7 8
  (.forced 17 0 (.forced 13 1 (.forced 14 3 (.contradiction 10))))) (.alt 6 (.caseSplit 43 (.alt 1
  (.forced 39 8 (.forced 38 5 (.forced 74 6 (.forced 44 0 (.forced 36 2 (.forced 72 5 (.forced 18
  0 (.forced 10 3 (.forced 46 7 (.contradiction 37)))))))))) (.alt 7 (.caseSplit 46 (.alt 3
  (.forced 10 0 (.forced 18 5 (.contradiction 1))) (.alt 5 (.forced 37 0 (.forced 10 3
  (.contradiction 1))) (.alt 7 (.caseSplit 50 (.alt 1 (.forced 30 8 (.contradiction 39)) (.alt 5
  (.forced 49 1 (.forced 30 8 (.contradiction 39))) .noMoreAlts))) .noMoreAlts)))) (.alt 8
  (.forced 7 4 (.forced 39 1 (.forced 30 8 (.forced 38 5 (.forced 74 6 (.forced 44 0 (.forced 17 8
  (.forced 36 2 (.forced 72 5 (.forced 18 0 (.forced 9 1 (.contradiction 27))))))))))))
  .noMoreAlts)))) (.alt 8 (.forced 7 4 (.forced 17 0 (.forced 9 1 (.forced 14 3 (.contradiction
  10))))) .noMoreAlts)))) .noMoreAlts))))) (.alt 5 (.forced 18 0 (.forced 10 3 (.contradiction
  1))) .noMoreAlts)))) (.alt 5 (.forced 67 1 (.contradiction 68)) .noMoreAlts))) .noMoreAlts)))
  .noMoreAlts))) (.alt 3 (.forced 10 0 (.forced 1 5 (.forced 18 3 (.forced 20 4 (.contradiction
  25))))) (.alt 5 (.forced 74 6 (.forced 72 2 (.forced 75 1 (.forced 80 4 (.contradiction 79)))))
  .noMoreAlts)))) .noMoreAlts)))) .noMoreAlts)))) (.alt 8 (.forced 59 3 (.caseSplit 71 (.alt 1
  (.caseSplit 64 (.alt 2 (.forced 67 5 (.contradiction 68)) (.alt 3 (.forced 10 0 (.forced 1 5
  (.forced 18 3 (.forced 46 7 (.forced 20 4 (.forced 25 7 (.forced 21 2 (.forced 15 4 (.forced 51
  5 (.forced 49 1 (.forced 50 8 (.forced 30 7 (.contradiction 39))))))))))))) (.alt 5 (.forced 67
  2 (.contradiction 68)) .noMoreAlts)))) (.alt 6 (.caseSplit 80 (.alt 1 (.forced 79 4 (.caseSplit
  21 (.alt 2 (.forced 75 7 (.forced 30 1 (.contradiction 39))) (.alt 3 (.forced 25 7 (.caseSplit
  20 (.alt 4 (.caseSplit 18 (.alt 0 (.forced 10 3 (.forced 23 2 (.forced 26 5 (.forced 1 5
  (.forced 46 7 (.forced 64 2 (.forced 37 0 (.forced 44 8 (.forced 43 1 (.forced 34 3 (.forced 35
  0 (.forced 17 4 (.contradiction 53))))))))))))) (.alt 5 (.caseSplit 63 (.alt 2 (.forced 72 6
  (.forced 74 5 (.forced 64 3 (.forced 10 0 (.contradiction 1))))) (.alt 3 (.caseSplit 30 (.alt 1
  (.caseSplit 43 (.alt 1 (.caseSplit 3 (.alt 2 (.forced 75 7 (.contradiction 39)) (.alt 6
  (.caseSplit 16 (.alt 3 (.forced 7 8 (.contradiction 34)) (.alt 6 (.caseSplit 50 (.alt 5 (.forced
  49 7 (.forced 31 2 (.contradiction 39))) (.alt 7 (.forced 49 5 (.forced 31 2 (.contradiction
  39))) (.alt 8 (.caseSplit 26 (.alt 0 (.forced 15 4 (.forced 6 5 (.forced 51 7 (.forced 49 5
  (.forced 46 3 (.forced 10 0 (.contradiction 1))))))) (.alt 2 (.forced 23 0 (.caseSplit 51 (.alt
  4 (.forced 15 0 (.forced 10 3 (.forced 6 5 (.forced 33 7 (.forced 1 0 (.caseSplit 53 (.alt 3
  (.forced 34 8 (.forced 7 3 (.caseSplit 29 (.alt 3 (.caseSplit 64 (.alt 2 (.forced 72 6 (.forced
  74 5 (.forced 38 8 (.forced 2 1 (.forced 47 6 (.forced 9 8 (.forced 17 4 (.forced 8 8 (.forced
  45 1 (.forced 5 2 (.forced 77 7 (.forced 75 2 (.forced 14 1 (.forced 13 7 (.forced 49 5 (.forced
  31 2 (.forced 67 1 (.forced 46 7 (.forced 68 5 (.forced 37 5 (.forced 44 0 (.forced 35 5
  (.forced 36 2 (.forced 76 0 (.forced 4 4 (.forced 39 7 (.forced 27 0
  .solved))))))))))))))))))))))))))) (.alt 5 (.forced 46 7 (.forced 49 5 (.forced 31 2 (.forced 67
  1 (.forced 74 6 (.forced 47 1 (.forced 2 8 (.forced 9 1 (.forced 14 7 (.forced 13 4
  (.contradiction 4))))))))))) .noMoreAlts))) (.alt 5 (.forced 31 2 (.forced 35 0 (.contradiction
  27))) .noMoreAlts))))) (.alt 5 (.forced 46 7 (.contradiction 49)) .noMoreAlts)))))))) (.alt 5
  (.forced 49 7 (.forced 46 3 (.forced 10 0 (.contradiction 1)))) (.alt 7 (.forced 49 5 (.forced
  46 3 (.forced 10 0 (.contradiction 1)))) .noMoreAlts))))) .noMoreAlts))) .noMoreAlts)))) (.alt 8
  (.forced 7 3 (.contradiction 34)) .noMoreAlts)))) .noMoreAlts))) (.alt 8 (.forced 34 3 (.forced
  7 6 (.contradiction 16))) .noMoreAlts))) (.alt 2 (.forced 75 7 (.forced 39 1 (.forced 43 8
  (.forced 38 5 (.forced 74 6 (.forced 44 0 (.forced 36 2 (.contradiction 72)))))))) (.alt 7
  (.forced 75 2 (.forced 72 6 (.forced 74 5 (.forced 39 1 (.forced 38 8 (.contradiction 43))))))
  .noMoreAlts)))) .noMoreAlts))) .noMoreAlts))) (.alt 5 (.forced 18 0 (.forced 10 3
  (.contradiction 1))) .noMoreAlts)))) (.alt 7 (.forced 75 2 (.forced 30 1 (.contradiction 39)))
  .noMoreAlts))))) (.alt 4 (.forced 79 1 (.caseSplit 21 (.alt 2 (.forced 75 7 (.forced 30 1
  (.contradiction 39))) (.alt 3 (.caseSplit 20 (.alt 4 (.forced 25 7 (.forced 43 8 (.forced 34 3
  (.caseSplit 39 (.alt 1 (.forced 38 5 (.forced 74 6 (.forced 44 0 (.forced 36 2 (.forced 72 5
  (.forced 18 0 (.forced 10 3 (.forced 46 7 (.contradiction 37))))))))) (.alt 2 (.forced 75 7
  (.forced 30 1 (.forced 3 6 (.forced 7 4 (.forced 16 6 (.forced 15 0 (.forced 10 3 (.forced 17 8
  (.forced 9 1 (.forced 6 5 (.forced 2 8 (.forced 29 5 (.forced 31 7 (.contradiction
  33)))))))))))))) (.alt 7 (.forced 75 2 (.forced 30 1 (.forced 3 6 (.forced 7 4 (.forced 16 6
  (.forced 49 5 (.forced 67 1 (.forced 68 5 (.forced 15 0 (.forced 10 3 (.forced 17 8 (.forced 9 1
  (.forced 64 2 (.forced 6 5 (.forced 2 8 (.forced 29 5 (.forced 74 6 (.forced 72 5 (.forced 18 0
  (.contradiction 1)))))))))))))))))))) .noMoreAlts))))))) (.alt 5 (.forced 18 0 (.forced 10 3
  (.contradiction 1))) .noMoreAlts))) (.alt 7 (.forced 75 2 (.forced 30 1 (.contradiction 39)))
  .noMoreAlts))))) .noMoreAlts))) .noMoreAlts)))) .noMoreAlts))) (.alt 3 (.caseSplit 57 (.alt 1
  (.forced 59 8 (.caseSplit 21 (.alt 2 (.forced 75 7 (.forced 30 8 (.contradiction 39))) (.alt 3
  (.caseSplit 20 (.alt 4 (.forced 25 7 (.caseSplit 3 (.alt 2 (.forced 75 7 (.forced 30 8
  (.contradiction 39))) (.alt 6 (.caseSplit 18 (.alt 0 (.forced 10 1 (.forced 1 5 (.forced 46 7
  (.forced 64 2 (.forced 67 5 (.forced 49 1 (.forced 50 5 (.forced 51 4 (.forced 6 0
  (.contradiction 15)))))))))) (.alt 5 (.caseSplit 39 (.alt 2 (.forced 75 7 (.forced 30 8
  (.caseSplit 36 (.alt 0 (.caseSplit 27 (.alt 1 (.forced 34 3 (.forced 29 5 (.forced 31 7 (.forced
  35 0 (.contradiction 33))))) (.alt 2 (.caseSplit 74 (.alt 1 (.forced 63 6 (.contradiction 72))
  (.alt 5 (.caseSplit 77 (.alt 0 (.forced 76 2 (.forced 67 5 (.forced 23 2 (.forced 26 0 (.forced
  15 4 (.forced 6 5 (.forced 51 7 (.forced 49 1 (.forced 50 5 (.contradiction 46)))))))))) (.alt 2
  (.forced 23 0 (.forced 26 2 (.forced 5 1 (.forced 14 7 (.forced 50 5 (.forced 13 4 (.forced 15 0
  (.forced 10 1 (.forced 46 7 (.forced 51 4 (.forced 49 1 (.forced 31 7 (.forced 6 5
  (.contradiction 33)))))))))))))) .noMoreAlts))) (.alt 6 (.forced 63 1 (.contradiction 72))
  .noMoreAlts)))) (.alt 3 (.forced 34 1 (.forced 29 5 (.forced 31 7 (.forced 35 0 (.contradiction
  33))))) .noMoreAlts)))) (.alt 1 (.forced 43 8 (.forced 38 5 (.forced 46 7 (.forced 44 0
  (.contradiction 37))))) (.alt 8 (.forced 43 1 (.forced 34 3 (.forced 38 5 (.forced 44 0 (.forced
  35 5 (.forced 29 1 (.forced 31 7 (.contradiction 33)))))))) .noMoreAlts)))))) (.alt 7 (.forced
  75 2 (.forced 67 5 (.forced 30 8 (.forced 49 1 (.forced 50 5 (.forced 46 7 (.forced 51 4
  (.forced 15 0 (.forced 10 1 (.forced 14 7 (.forced 26 2 (.forced 23 0 (.contradiction
  77))))))))))))) (.alt 8 (.forced 43 1 (.forced 38 5 (.forced 44 0 (.forced 36 2 (.forced 37 7
  (.forced 46 1 (.forced 10 0 (.contradiction 1)))))))) .noMoreAlts)))) .noMoreAlts)))
  .noMoreAlts)))) (.alt 5 (.forced 18 0 (.forced 10 1 (.contradiction 1))) .noMoreAlts))) (.alt 7
  (.forced 75 2 (.forced 30 8 (.contradiction 39))) .noMoreAlts))))) (.alt 8 (.forced 59 1
  (.caseSplit 21 (.alt 2 (.forced 75 7 (.forced 30 1 (.contradiction 39))) (.alt 3 (.caseSplit 20
  (.alt 4 (.forced 25 7 (.caseSplit 14 (.alt 0 (.forced 23 2 (.contradiction 5)) (.alt 7
  (.caseSplit 77 (.alt 0 (.forced 23 2 (.contradiction 5)) (.alt 2 (.forced 23 0 (.contradiction
  5)) (.alt 5 (.forced 50 8 (.forced 67 2 (.forced 75 7 (.forced 76 0 (.caseSplit 13 (.alt 1
  (.forced 10 0 (.forced 18 5 (.forced 15 4 (.forced 1 1 (.forced 64 5 (.forced 46 7 (.forced 51 5
  (.contradiction 49)))))))) (.alt 4 (.forced 15 0 (.forced 10 1 (.forced 64 5 (.forced 46 7
  (.forced 4 1 (.forced 49 5 (.forced 31 7 (.forced 51 4 (.forced 6 5 (.contradiction 33))))))))))
  .noMoreAlts))))))) .noMoreAlts)))) .noMoreAlts)))) (.alt 5 (.forced 18 0 (.forced 10 1
  (.contradiction 1))) .noMoreAlts))) (.alt 7 (.forced 75 2 (.forced 30 1 (.contradiction 39)))
  .noMoreAlts))))) .noMoreAlts))) .noMoreAlts))) .noMoreAlts)))) .noMoreAlts))) (.alt 4
  (.caseSplit 6 (.alt 0 (.forced 15 7 (.forced 51 5 (.contradiction 33))) (.alt 2 (.caseSplit 51
  (.alt 5 (.caseSplit 33 (.alt 0 (.forced 15 7 (.caseSplit 79 (.alt 1 (.caseSplit 44 (.alt 1
  (.caseSplit 53 (.alt 3 (.forced 35 8 (.forced 34 7 (.contradiction 43))) (.alt 4 (.caseSplit 35
  (.alt 3 (.caseSplit 39 (.alt 2 (.caseSplit 21 (.alt 3 (.forced 25 4 (.forced 20 5 (.forced 18 0
  (.contradiction 26)))) (.alt 7 (.forced 75 6 (.forced 80 2 (.caseSplit 34 (.alt 7 (.forced 43 8
  (.forced 38 5 (.forced 74 4 (.forced 20 3 (.forced 36 0 (.forced 72 5 (.forced 18 4
  (.contradiction 25)))))))) (.alt 8 (.forced 30 1 (.forced 49 7 (.forced 31 5 (.contradiction
  29)))) .noMoreAlts))))) .noMoreAlts))) (.alt 7 (.forced 49 1 (.forced 50 8 (.forced 30 2
  (.forced 31 5 (.forced 75 6 (.forced 58 2 (.contradiction 67))))))) (.alt 8 (.forced 38 5
  (.forced 43 7 (.forced 34 8 (.forced 29 1 (.forced 27 2 (.forced 30 7 (.forced 31 5 (.forced 50
  1 (.contradiction 49))))))))) .noMoreAlts)))) (.alt 8 (.forced 43 7 (.forced 34 3 (.caseSplit 30
  (.alt 1 (.forced 49 7 (.forced 50 8 (.forced 29 5 (.forced 31 2 (.contradiction 39))))) (.alt 2
  (.forced 39 8 (.forced 38 5 (.forced 29 1 (.contradiction 27)))) (.alt 7 (.forced 49 1 (.forced
  50 8 (.forced 39 2 (.forced 31 5 (.forced 75 6 (.forced 58 2 (.contradiction 67)))))))
  .noMoreAlts)))))) .noMoreAlts))) (.alt 8 (.forced 35 3 (.forced 34 7 (.contradiction 43)))
  .noMoreAlts)))) (.alt 8 (.forced 43 7 (.forced 34 3 (.forced 35 1 (.caseSplit 31 (.alt 2
  (.forced 39 1 (.forced 49 7 (.forced 50 8 (.contradiction 30)))) (.alt 5 (.forced 29 8 (.forced
  27 2 (.forced 30 7 (.forced 49 1 (.forced 39 2 (.forced 75 6 (.forced 58 2 (.contradiction
  67)))))))) (.alt 7 (.forced 49 1 (.forced 50 8 (.forced 30 2 (.contradiction 39))))
  .noMoreAlts))))))) .noMoreAlts))) (.alt 6 (.caseSplit 44 (.alt 1 (.forced 80 2 (.contradiction
  71)) (.alt 8 (.caseSplit 35 (.alt 1 (.forced 80 2 (.contradiction 71)) (.alt 3 (.caseSplit 53
  (.alt 1 (.forced 80 2 (.contradiction 71)) (.alt 4 (.caseSplit 39 (.alt 1 (.forced 49 7 (.forced
  50 8 (.forced 30 2 (.forced 75 7 (.forced 21 3 (.forced 38 5 (.forced 20 4 (.contradiction
  25)))))))) (.alt 2 (.caseSplit 21 (.alt 3 (.forced 25 4 (.forced 20 5 (.forced 18 0
  (.contradiction 26)))) (.alt 7 (.forced 75 1 (.forced 80 2 (.forced 30 8 (.caseSplit 29 (.alt 1
  (.forced 38 5 (.forced 74 4 (.forced 20 3 (.forced 36 0 (.forced 72 5 (.forced 18 4
  (.contradiction 25))))))) (.alt 5 (.forced 74 4 (.forced 20 3 (.forced 72 5 (.forced 38 1
  (.forced 36 0 (.forced 18 4 (.contradiction 25))))))) .noMoreAlts)))))) .noMoreAlts))) (.alt 7
  (.forced 49 1 (.forced 50 8 (.forced 30 2 (.forced 21 3 (.forced 75 1 (.forced 43 1 (.forced 38
  5 (.forced 20 4 (.contradiction 74))))))))) .noMoreAlts)))) .noMoreAlts))) .noMoreAlts)))
  .noMoreAlts))) .noMoreAlts)))) (.alt 7 (.forced 15 0 (.caseSplit 50 (.alt 1 (.forced 49 7
  (.forced 46 3 (.forced 10 1 (.forced 55 2 (.forced 64 5 (.forced 1 0 (.forced 37 7 (.forced 5 3
  (.forced 14 7 (.forced 21 2 (.forced 30 8 (.contradiction 39)))))))))))) (.alt 7 (.forced 49 1
  (.forced 46 3 (.forced 10 1 (.forced 55 2 (.forced 58 6 (.forced 14 3 (.forced 64 5 (.forced 67
  2 (.forced 68 1 (.forced 75 7 (.forced 21 2 (.forced 30 8 (.contradiction 39))))))))))))) (.alt
  8 (.caseSplit 31 (.alt 1 (.forced 30 2 (.forced 49 7 (.contradiction 39))) (.alt 2 (.forced 30 1
  (.forced 49 7 (.contradiction 39))) (.alt 5 (.caseSplit 49 (.alt 1 (.forced 30 2 (.forced 39 7
  (.forced 21 3 (.caseSplit 58 (.alt 2 (.forced 67 6 (.forced 75 1 (.forced 79 6 (.forced 80 2
  (.forced 71 1 (.forced 59 3 (.forced 55 1 (.forced 68 5 (.forced 10 3 (.forced 64 2 (.forced 63
  3 (.forced 45 6 (.contradiction 54))))))))))))) (.alt 6 (.forced 67 2 (.forced 75 1 (.forced 3 6
  (.forced 79 6 (.forced 71 1 (.forced 59 3 (.forced 68 5 (.forced 64 3 (.forced 63 6 (.forced 10
  1 (.forced 55 2 (.forced 14 7 (.forced 13 4 (.forced 45 3 (.forced 47 6 (.forced 9 8 (.forced 16
  3 (.forced 53 4 (.forced 26 5 (.forced 20 4 (.forced 18 0 (.forced 8 8 (.forced 7 4 (.forced 74
  5 (.forced 2 3 (.forced 44 0 (.forced 37 5 (.contradiction 1))))))))))))))))))))))))))))
  .noMoreAlts)))))) (.alt 7 (.caseSplit 55 (.alt 1 (.forced 46 3 (.contradiction 10)) (.alt 2
  (.caseSplit 64 (.alt 1 (.forced 46 3 (.contradiction 10)) (.alt 3 (.forced 46 1 (.contradiction
  10)) (.alt 5 (.caseSplit 1 (.alt 0 (.caseSplit 54 (.alt 1 (.forced 58 6 (.forced 59 3 (.forced 5
  1 (.forced 13 4 (.contradiction 4))))) (.alt 3 (.forced 59 1 (.forced 58 6 (.forced 67 2
  (.forced 68 3 (.contradiction 5))))) (.alt 6 (.forced 58 1 (.forced 59 3 (.forced 68 2 (.forced
  67 6 (.forced 13 4 (.contradiction 4)))))) .noMoreAlts)))) (.alt 1 (.forced 46 3 (.contradiction
  10)) (.alt 3 (.forced 46 1 (.contradiction 10)) .noMoreAlts)))) .noMoreAlts)))) (.alt 3 (.forced
  46 1 (.contradiction 10)) .noMoreAlts)))) .noMoreAlts))) .noMoreAlts)))) .noMoreAlts)))))
  .noMoreAlts))) (.alt 7 (.forced 15 0 (.forced 33 5 (.caseSplit 55 (.alt 1 (.forced 10 3 (.forced
  46 5 (.forced 49 1 (.forced 50 8 (.forced 64 2 (.forced 1 0 (.forced 37 7 (.forced 39 2 (.forced
  31 7 (.contradiction 30)))))))))) (.alt 2 (.caseSplit 64 (.alt 1 (.forced 10 3 (.forced 46 5
  (.forced 49 1 (.forced 58 6 (.forced 50 8 (.forced 54 3 (.forced 45 6 (.forced 63 5 (.forced 67
  2 (.forced 31 7 (.forced 30 2 (.contradiction 39)))))))))))) (.alt 3 (.forced 10 1 (.forced 46 5
  (.forced 49 1 (.forced 58 6 (.forced 50 8 (.forced 54 1 (.forced 59 3 (.forced 14 7 (.forced 13
  4 (.forced 4 0 (.contradiction 1))))))))))) (.alt 5 (.caseSplit 1 (.alt 0 (.caseSplit 37 (.alt 1
  (.forced 46 3 (.contradiction 10)) (.alt 7 (.caseSplit 49 (.alt 1 (.forced 58 6 (.forced 67 2
  (.forced 31 7 (.forced 13 4 (.contradiction 4))))) (.alt 5 (.caseSplit 68 (.alt 1 (.forced 50 8
  (.forced 59 3 (.contradiction 5))) (.alt 2 (.caseSplit 63 (.alt 1 (.forced 67 6 (.contradiction
  71)) (.alt 3 (.caseSplit 45 (.alt 1 (.forced 50 8 (.forced 46 3 (.forced 10 1 (.forced 54 6
  (.forced 58 1 (.forced 67 6 (.forced 59 3 (.forced 14 7 (.forced 13 4 (.contradiction
  4)))))))))) (.alt 6 (.forced 54 1 (.forced 58 6 (.forced 67 1 (.forced 71 6 (.forced 79 1
  (.forced 72 4 (.forced 18 5 (.forced 9 8 (.forced 43 8 (.forced 34 3 (.forced 4 4 (.forced 7 6
  (.forced 13 7 (.forced 16 4 (.forced 17 3 (.contradiction 26)))))))))))))))) (.alt 8 (.forced 50
  1 (.forced 46 3 (.forced 10 1 (.forced 9 4 (.forced 18 5 (.forced 20 3 (.forced 26 4
  (.contradiction 53)))))))) .noMoreAlts)))) (.alt 6 (.forced 67 1 (.contradiction 71))
  .noMoreAlts)))) (.alt 3 (.forced 5 1 (.forced 50 8 (.contradiction 59))) .noMoreAlts))))
  .noMoreAlts))) .noMoreAlts))) (.alt 1 (.forced 46 3 (.contradiction 10)) (.alt 3 (.forced 46 1
  (.contradiction 10)) .noMoreAlts)))) .noMoreAlts)))) (.alt 3 (.forced 10 1 (.forced 46 5
  (.forced 49 1 (.forced 50 8 (.forced 64 2 (.forced 1 0 (.forced 37 7 (.forced 39 2 (.forced 31 7
  (.contradiction 30)))))))))) .noMoreAlts)))))) .noMoreAlts))) (.alt 5 (.forced 51 7 (.forced 33
  0 (.contradiction 15))) .noMoreAlts)))) .noMoreAlts))) .noMoreAlts)))

/-! ## 5. The theorem

The first theorem below is the reflection step.  `decide +kernel` hands the
statement "the checker returns `true`" straight to Lean's kernel, which
evaluates the checker on the puzzle, the solution and the certificate.  Nothing
is enumerated: the kernel replays the 2,932 steps of the certificate, once. -/

theorem hard9x9_check : checkUnique hard9x9Puzzle hard9x9Sol hard9x9Cert = true := by
  decide +kernel

/-- **The 21-clue puzzle has exactly one valid completion.** -/
theorem hard9x9_unique : HasUniqueCompletion hard9x9Puzzle := by
  obtain ⟨hv, he, hu⟩ := checkUnique_sound hard9x9Puzzle hard9x9Sol hard9x9Cert hard9x9_check
  exact ⟨hard9x9Sol, hv, he, hu⟩
