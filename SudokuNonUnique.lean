/-!
# Two structural non-uniqueness theorems for the 6×6 Sudoku

Self-contained Lean 4 (core only, no imports, no Mathlib).

* `no_unique_completion_le_four` : a puzzle with at most 4 clues never has a
  unique solution.  Witness: transpose two symbols that no clue mentions.
* `empty_band_not_unique` : a puzzle with a clue-free 2-row band never has a
  unique solution.  Witness: transpose the two rows of that band.

Neither proof searches over boards or partial boards.  Every second solution is
written down as an explicit transformation of the first.
-/

/-! ## Specification (verbatim, unchanged) -/

inductive Sym where
  | s0 | s1 | s2 | s3 | s4 | s5
  deriving DecidableEq, Repr

structure Board where
  cell : Sym → Sym → Sym

structure PartialBoard where
  given : Sym → Sym → Option Sym

def band : Sym → Fin 3
  | .s0 | .s1 => 0
  | .s2 | .s3 => 1
  | .s4 | .s5 => 2

def stack : Sym → Fin 2
  | .s0 | .s1 | .s2 => 0
  | .s3 | .s4 | .s5 => 1

def IsValid (b : Board) : Prop :=
  (∀ r c₁ c₂, b.cell r c₁ = b.cell r c₂ → c₁ = c₂) ∧
  (∀ c r₁ r₂, b.cell r₁ c = b.cell r₂ c → r₁ = r₂) ∧
  (∀ r₁ c₁ r₂ c₂, band r₁ = band r₂ → stack c₁ = stack c₂ →
    b.cell r₁ c₁ = b.cell r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)

def Extends (p : PartialBoard) (b : Board) : Prop :=
  ∀ r c v, p.given r c = some v → b.cell r c = v

def allSyms : List Sym := [.s0, .s1, .s2, .s3, .s4, .s5]

def clueCount (p : PartialBoard) : Nat :=
  allSyms.foldl (fun acc r =>
    acc + (allSyms.filter (fun c => (p.given r c).isSome)).length) 0

/-! ## The one tool both proofs share: a transposition of `Sym` -/

/-- The transposition exchanging `a` and `b` and fixing everything else. -/
def swap (a b x : Sym) : Sym :=
  if x = a then b else if x = b then a else x

theorem swap_left (a b : Sym) : swap a b a = b := by
  simp [swap]

theorem swap_of_ne {a b x : Sym} (ha : x ≠ a) (hb : x ≠ b) : swap a b x = x := by
  simp [swap, ha, hb]

/-- A transposition is its own inverse. -/
theorem swap_swap (a b x : Sym) : swap a b (swap a b x) = x := by
  unfold swap
  by_cases h1 : x = a
  · subst h1
    by_cases h2 : b = x
    · simp [h2]
    · simp [h2]
  · by_cases h2 : x = b
    · simp [h2]
    · simp [h1, h2]

/-- Hence a transposition is injective. -/
theorem swap_inj {a b x y : Sym} (h : swap a b x = swap a b y) : x = y := by
  have h' := congrArg (swap a b) h
  rwa [swap_swap, swap_swap] at h'

/-- A transposition of two rows of one band keeps every row in its band. -/
theorem band_swap {a b : Sym} (h : band a = band b) (x : Sym) :
    band (swap a b x) = band x := by
  unfold swap
  by_cases h1 : x = a
  · subst h1; simp [h]
  · by_cases h2 : x = b
    · subst h2; simp [h1, h]
    · simp [h1, h2]

/-- A transposition of two columns of one stack keeps every column in its stack. -/
theorem stack_swap {a b : Sym} (h : stack a = stack b) (x : Sym) :
    stack (swap a b x) = stack x := by
  unfold swap
  by_cases h1 : x = a
  · subst h1; simp [h]
  · by_cases h2 : x = b
    · subst h2; simp [h1, h]
    · simp [h1, h2]

/-! ## Counting: six symbols, and lists over them -/

theorem mem_allSyms (x : Sym) : x ∈ allSyms := by
  cases x <;> simp [allSyms]

/-- The six per-symbol multiplicities of a list add up to its length. -/
theorem count_sum (l : List Sym) :
    l.count .s0 + l.count .s1 + l.count .s2 + l.count .s3 + l.count .s4 + l.count .s5
      = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp <;> omega

/-- **Pigeonhole, downward.** A list of at most four symbols misses two of the six. -/
theorem two_missing (l : List Sym) (h : l.length ≤ 4) :
    ∃ a b : Sym, a ≠ b ∧ a ∉ l ∧ b ∉ l := by
  have hs := count_sum l
  have key : ∃ a b : Sym, a ≠ b ∧ l.count a = 0 ∧ l.count b = 0 := by
    by_cases h0 : l.count .s0 = 0 <;> by_cases h1 : l.count .s1 = 0 <;>
    by_cases h2 : l.count .s2 = 0 <;> by_cases h3 : l.count .s3 = 0 <;>
    by_cases h4 : l.count .s4 = 0 <;> by_cases h5 : l.count .s5 = 0 <;>
    first
      | exact ⟨.s0, .s1, Sym.noConfusion, h0, h1⟩
      | exact ⟨.s0, .s2, Sym.noConfusion, h0, h2⟩
      | exact ⟨.s0, .s3, Sym.noConfusion, h0, h3⟩
      | exact ⟨.s0, .s4, Sym.noConfusion, h0, h4⟩
      | exact ⟨.s0, .s5, Sym.noConfusion, h0, h5⟩
      | exact ⟨.s1, .s2, Sym.noConfusion, h1, h2⟩
      | exact ⟨.s1, .s3, Sym.noConfusion, h1, h3⟩
      | exact ⟨.s1, .s4, Sym.noConfusion, h1, h4⟩
      | exact ⟨.s1, .s5, Sym.noConfusion, h1, h5⟩
      | exact ⟨.s2, .s3, Sym.noConfusion, h2, h3⟩
      | exact ⟨.s2, .s4, Sym.noConfusion, h2, h4⟩
      | exact ⟨.s2, .s5, Sym.noConfusion, h2, h5⟩
      | exact ⟨.s3, .s4, Sym.noConfusion, h3, h4⟩
      | exact ⟨.s3, .s5, Sym.noConfusion, h3, h5⟩
      | exact ⟨.s4, .s5, Sym.noConfusion, h4, h5⟩
      | omega
  obtain ⟨a, b, hab, ha, hb⟩ := key
  exact ⟨a, b, hab, List.count_eq_zero.mp ha, List.count_eq_zero.mp hb⟩

/-- A list in which no symbol occurs twice has no symbol with multiplicity above one. -/
theorem count_le_one_of_inj (f : Sym → Sym) (hf : ∀ x y, f x = f y → x = y) (v : Sym) :
    (allSyms.map f).count v ≤ 1 := by
  simp only [allSyms, List.map, List.count_cons, List.count_nil, beq_iff_eq]
  by_cases h0 : f .s0 = v <;> by_cases h1 : f .s1 = v <;>
  by_cases h2 : f .s2 = v <;> by_cases h3 : f .s3 = v <;>
  by_cases h4 : f .s4 = v <;> by_cases h5 : f .s5 = v <;>
  first
    | (simp only [h0, h1, h2, h3, h4, h5, if_true, if_false]; omega)
    | exact absurd (hf _ _ (h0.trans h1.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h0.trans h2.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h0.trans h3.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h0.trans h4.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h0.trans h5.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h1.trans h2.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h1.trans h3.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h1.trans h4.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h1.trans h5.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h2.trans h3.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h2.trans h4.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h2.trans h5.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h3.trans h4.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h3.trans h5.symm)) Sym.noConfusion
    | exact absurd (hf _ _ (h4.trans h5.symm)) Sym.noConfusion

/-- **Pigeonhole, upward.** An injective map `Sym → Sym` hits every symbol:
six distinct entries of a row (or column) use all six symbols. -/
theorem surj_of_inj (f : Sym → Sym) (hf : ∀ x y, f x = f y → x = y) (a : Sym) :
    ∃ c, f c = a := by
  have hs := count_sum (allSyms.map f)
  have hlen : (allSyms.map f).length = 6 := by simp [allSyms]
  have c0 := count_le_one_of_inj f hf .s0
  have c1 := count_le_one_of_inj f hf .s1
  have c2 := count_le_one_of_inj f hf .s2
  have c3 := count_le_one_of_inj f hf .s3
  have c4 := count_le_one_of_inj f hf .s4
  have c5 := count_le_one_of_inj f hf .s5
  have hpos : 0 < (allSyms.map f).count a := by
    cases a <;> omega
  obtain ⟨c, _, hc⟩ := List.mem_map.mp (List.count_pos_iff.mp hpos)
  exact ⟨c, hc⟩

/-! ## From `clueCount` to "two symbols are never mentioned" -/

/-- The symbols written in the clues, read off row by row. -/
def clueValues (p : PartialBoard) : List Sym :=
  allSyms.flatMap (fun r => allSyms.filterMap (fun c => p.given r c))

theorem length_filterMap_eq {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length = (l.filter (fun x => (f x).isSome)).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h, ih]

/-- There are exactly `clueCount p` of them. -/
theorem clueValues_length (p : PartialBoard) :
    (clueValues p).length = clueCount p := by
  simp only [clueValues, clueCount, allSyms, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_nil, List.foldl_cons, List.foldl_nil,
    length_filterMap_eq]
  omega

/-- Every clue's symbol is on that list. -/
theorem mem_clueValues {p : PartialBoard} {r c v : Sym} (h : p.given r c = some v) :
    v ∈ clueValues p := by
  unfold clueValues
  exact List.mem_flatMap.mpr
    ⟨r, mem_allSyms r, List.mem_filterMap.mpr ⟨c, mem_allSyms c, h⟩⟩

/-- With at most four clues, two distinct symbols appear in no clue at all. -/
theorem two_unused_symbols (p : PartialBoard) (h : clueCount p ≤ 4) :
    ∃ a b : Sym, a ≠ b ∧
      (∀ r c, p.given r c ≠ some a) ∧ (∀ r c, p.given r c ≠ some b) := by
  have hlen : (clueValues p).length ≤ 4 := by
    rw [clueValues_length]; exact h
  obtain ⟨a, b, hab, ha, hb⟩ := two_missing (clueValues p) hlen
  exact ⟨a, b, hab, fun r c hg => ha (mem_clueValues hg), fun r c hg => hb (mem_clueValues hg)⟩

/-! ## Three symmetries of the solution set

Each one is an explicit map `Board → Board` together with a proof that it sends
valid boards to valid boards. -/

/-- Rename the symbols: exchange `a` and `b` wherever they are written. -/
def relabel (a b : Sym) (g : Board) : Board :=
  ⟨fun r c => swap a b (g.cell r c)⟩

/-- Exchange rows `r₁` and `r₂`. -/
def swapRows (r₁ r₂ : Sym) (g : Board) : Board :=
  ⟨fun r c => g.cell (swap r₁ r₂ r) c⟩

/-- Exchange columns `c₁` and `c₂`. -/
def swapCols (c₁ c₂ : Sym) (g : Board) : Board :=
  ⟨fun r c => g.cell r (swap c₁ c₂ c)⟩

theorem relabel_valid (a b : Sym) {g : Board} (hv : IsValid g) :
    IsValid (relabel a b g) := by
  obtain ⟨hrow, hcol, hbox⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact hrow r c₁ c₂ (swap_inj h)
  · intro c r₁ r₂ h
    exact hcol c r₁ r₂ (swap_inj h)
  · intro r₁ c₁ r₂ c₂ hb hs h
    exact hbox r₁ c₁ r₂ c₂ hb hs (swap_inj h)

theorem swapRows_valid {r₁ r₂ : Sym} (hband : band r₁ = band r₂) {g : Board}
    (hv : IsValid g) : IsValid (swapRows r₁ r₂ g) := by
  obtain ⟨hrow, hcol, hbox⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact hrow _ c₁ c₂ h
  · intro c x y h
    exact swap_inj (hcol c _ _ h)
  · intro x c₁ y c₂ hb hs h
    have hb' : band (swap r₁ r₂ x) = band (swap r₁ r₂ y) := by
      rw [band_swap hband, band_swap hband]; exact hb
    obtain ⟨e₁, e₂⟩ := hbox _ c₁ _ c₂ hb' hs h
    exact ⟨swap_inj e₁, e₂⟩

theorem swapCols_valid {c₁ c₂ : Sym} (hstack : stack c₁ = stack c₂) {g : Board}
    (hv : IsValid g) : IsValid (swapCols c₁ c₂ g) := by
  obtain ⟨hrow, hcol, hbox⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro r x y h
    exact swap_inj (hrow r _ _ h)
  · intro c x y h
    exact hcol _ x y h
  · intro r x r' y hb hs h
    have hs' : stack (swap c₁ c₂ x) = stack (swap c₁ c₂ y) := by
      rw [stack_swap hstack, stack_swap hstack]; exact hs
    obtain ⟨e₁, e₂⟩ := hbox r _ r' _ hb hs' h
    exact ⟨e₁, swap_inj e₂⟩

/-! ## Statement 1 -/

-- Statement 1: Any partial board with at most 4 givens cannot have a unique valid completion.
theorem no_unique_completion_le_four
    (p : PartialBoard)
    (h_clues : clueCount p ≤ 4)
    (b₁ : Board)
    (h_valid₁ : IsValid b₁)
    (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  -- two symbols `a ≠ b` that no clue mentions
  obtain ⟨a, b, hab, ha, hb⟩ := two_unused_symbols p h_clues
  -- the first row of `b₁` uses all six symbols, so `a` is written somewhere in it
  obtain ⟨c₀, hc₀⟩ := surj_of_inj (b₁.cell .s0) (h_valid₁.1 .s0) a
  refine ⟨relabel a b b₁, ?_, relabel_valid a b h_valid₁, ?_⟩
  · -- distinct: that cell now reads `b`
    intro heq
    have h1 : (relabel a b b₁).cell .s0 c₀ = b₁.cell .s0 c₀ := by rw [heq]
    have h2 : (relabel a b b₁).cell .s0 c₀ = b := by
      show swap a b (b₁.cell .s0 c₀) = b
      rw [hc₀]; exact swap_left a b
    exact hab (hc₀.symm.trans (h1.symm.trans h2))
  · -- clues survive: a clue's symbol is neither `a` nor `b`, so the swap fixes it
    intro r c v hg
    have hv : b₁.cell r c = v := h_ext₁ r c v hg
    have hva : v ≠ a := fun e => ha r c (e ▸ hg)
    have hvb : v ≠ b := fun e => hb r c (e ▸ hg)
    show swap a b (b₁.cell r c) = v
    rw [hv]; exact swap_of_ne hva hvb

/-! ## Statement 2 -/

/-- Row form: two clue-free rows of the same band can be exchanged. -/
theorem empty_row_pair_not_unique
    (p : PartialBoard) (r₁ r₂ : Sym) (hne : r₁ ≠ r₂) (hband : band r₁ = band r₂)
    (h₁ : ∀ c, p.given r₁ c = none) (h₂ : ∀ c, p.given r₂ c = none)
    (b₁ : Board) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  refine ⟨swapRows r₁ r₂ b₁, ?_, swapRows_valid hband h_valid₁, ?_⟩
  · -- distinct: a column never repeats a symbol, so rows `r₁`, `r₂` differ in column `s0`
    intro heq
    have h1 : (swapRows r₁ r₂ b₁).cell r₁ .s0 = b₁.cell r₁ .s0 := by rw [heq]
    have h2 : (swapRows r₁ r₂ b₁).cell r₁ .s0 = b₁.cell r₂ .s0 := by
      show b₁.cell (swap r₁ r₂ r₁) .s0 = b₁.cell r₂ .s0
      rw [swap_left]
    exact hne (h_valid₁.2.1 .s0 r₁ r₂ (h1.symm.trans h2))
  · -- clues survive: a clue sits in neither `r₁` nor `r₂`, and other rows do not move
    intro r c v hg
    have hr1 : r ≠ r₁ := by
      intro e; rw [e, h₁ c] at hg; cases hg
    have hr2 : r ≠ r₂ := by
      intro e; rw [e, h₂ c] at hg; cases hg
    show b₁.cell (swap r₁ r₂ r) c = v
    rw [swap_of_ne hr1 hr2]; exact h_ext₁ r c v hg

/-- Each band consists of two distinct rows. -/
theorem band_rows (k : Fin 3) : ∃ r₁ r₂ : Sym, r₁ ≠ r₂ ∧ band r₁ = k ∧ band r₂ = k := by
  match k with
  | 0 => exact ⟨.s0, .s1, Sym.noConfusion, rfl, rfl⟩
  | 1 => exact ⟨.s2, .s3, Sym.noConfusion, rfl, rfl⟩
  | 2 => exact ⟨.s4, .s5, Sym.noConfusion, rfl, rfl⟩

-- Statement 2: Any partial board with an entirely empty 2-row band cannot have a unique valid completion.
theorem empty_band_not_unique
    (p : PartialBoard)
    (k : Fin 3)
    (h_empty : ∀ r c, band r = k → p.given r c = none)
    (b₁ : Board)
    (h_valid₁ : IsValid b₁)
    (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  obtain ⟨r₁, r₂, hne, hk₁, hk₂⟩ := band_rows k
  exact empty_row_pair_not_unique p r₁ r₂ hne (hk₁.trans hk₂.symm)
    (fun c => h_empty r₁ c hk₁) (fun c => h_empty r₂ c hk₂) b₁ h_valid₁ h_ext₁

/-! ## Column companion (not part of the required specification)

With the `stack` function above the boxes are 2 rows × 3 columns, so the column
analogue of a band is a 3-column stack.  The same argument needs only two
clue-free columns of one stack. -/

/-- Column form: two clue-free columns of the same stack can be exchanged. -/
theorem empty_col_pair_not_unique
    (p : PartialBoard) (c₁ c₂ : Sym) (hne : c₁ ≠ c₂) (hstack : stack c₁ = stack c₂)
    (h₁ : ∀ r, p.given r c₁ = none) (h₂ : ∀ r, p.given r c₂ = none)
    (b₁ : Board) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  refine ⟨swapCols c₁ c₂ b₁, ?_, swapCols_valid hstack h_valid₁, ?_⟩
  · intro heq
    have h1 : (swapCols c₁ c₂ b₁).cell .s0 c₁ = b₁.cell .s0 c₁ := by rw [heq]
    have h2 : (swapCols c₁ c₂ b₁).cell .s0 c₁ = b₁.cell .s0 c₂ := by
      show b₁.cell .s0 (swap c₁ c₂ c₁) = b₁.cell .s0 c₂
      rw [swap_left]
    exact hne (h_valid₁.1 .s0 c₁ c₂ (h1.symm.trans h2))
  · intro r c v hg
    have hc1 : c ≠ c₁ := by
      intro e; rw [e, h₁ r] at hg; cases hg
    have hc2 : c ≠ c₂ := by
      intro e; rw [e, h₂ r] at hg; cases hg
    show b₁.cell r (swap c₁ c₂ c) = v
    rw [swap_of_ne hc1 hc2]; exact h_ext₁ r c v hg

/-- A clue-free 3-column stack also rules out uniqueness. -/
theorem empty_stack_not_unique
    (p : PartialBoard)
    (k : Fin 2)
    (h_empty : ∀ r c, stack c = k → p.given r c = none)
    (b₁ : Board)
    (h_valid₁ : IsValid b₁)
    (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  have hcols : ∃ c₁ c₂ : Sym, c₁ ≠ c₂ ∧ stack c₁ = k ∧ stack c₂ = k := by
    match k with
    | 0 => exact ⟨.s0, .s1, Sym.noConfusion, rfl, rfl⟩
    | 1 => exact ⟨.s3, .s4, Sym.noConfusion, rfl, rfl⟩
  obtain ⟨c₁, c₂, hne, hk₁, hk₂⟩ := hcols
  exact empty_col_pair_not_unique p c₁ c₂ hne (hk₁.trans hk₂.symm)
    (fun r => h_empty r c₁ hk₁) (fun r => h_empty r c₂ hk₂) b₁ h_valid₁ h_ext₁

/-! ## Statement 3: a 3×3 cyclic subsquare is an unavoidable set

Setting: three rows `r₁ r₂ r₃`, the three columns `c₁ c₂ c₃` of one stack, and a
solution that reads

      a b c
      b c a
      c a b

on those nine cells.  Exchanging two of the three symbols *on those nine cells
only* gives a second solution, so every uniquely solvable puzzle has a clue
inside the subsquare.  The general lemma `cyclic_subsquare_trade` shows more:
the clues inside must display at least two different symbols. -/

/-- `x` is one of `x₁`, `x₂`, `x₃`. -/
def OneOf (x₁ x₂ x₃ x : Sym) : Prop := x = x₁ ∨ x = x₂ ∨ x = x₃

instance (x₁ x₂ x₃ x : Sym) : Decidable (OneOf x₁ x₂ x₃ x) := by
  unfold OneOf; exact inferInstance

/-- Rewrite every cell of the sub-grid `R × C` through `σ`; leave all other cells alone. -/
def patch (R C : Sym → Prop) [DecidablePred R] [DecidablePred C]
    (σ : Sym → Sym) (g : Board) : Board :=
  ⟨fun r x => if R r ∧ C x then σ (g.cell r x) else g.cell r x⟩

theorem patch_in {R C : Sym → Prop} [DecidablePred R] [DecidablePred C]
    {σ : Sym → Sym} {g : Board} {r x : Sym} (hr : R r) (hx : C x) :
    (patch R C σ g).cell r x = σ (g.cell r x) :=
  if_pos ⟨hr, hx⟩

theorem patch_out {R C : Sym → Prop} [DecidablePred R] [DecidablePred C]
    {σ : Sym → Sym} {g : Board} {r x : Sym} (h : ¬(R r ∧ C x)) :
    (patch R C σ g).cell r x = g.cell r x :=
  if_neg h

/-- A transposition of two members of a set maps the set into itself. -/
theorem swap_closed {A : Sym → Prop} {x y v : Sym} (hx : A x) (hy : A y) (hv : A v) :
    A (swap x y v) := by
  unfold swap
  by_cases h1 : v = x
  · rw [if_pos h1]; exact hy
  · rw [if_neg h1]
    by_cases h2 : v = y
    · rw [if_pos h2]; exact hx
    · rw [if_neg h2]; exact hv

/-- **Latin-subsquare trade.**  Let `R × C` be a sub-grid whose columns lie in one
stack, and `A` a set of symbols such that the sub-grid only contains symbols of
`A` and each of its rows and columns contains every symbol of `A`.  Then
relabelling the sub-grid by an injective `σ` that maps `A` into itself keeps the
board valid. -/
theorem patch_valid (R C A : Sym → Prop) [DecidablePred R] [DecidablePred C]
    (σ : Sym → Sym) {g : Board} (hv : IsValid g)
    (σ_inj : ∀ v w, σ v = σ w → v = w)
    (σ_A : ∀ v, A v → A (σ v))
    (h_in : ∀ r x, R r → C x → A (g.cell r x))
    (h_row : ∀ r v, R r → A v → ∃ x, C x ∧ g.cell r x = v)
    (h_col : ∀ x v, C x → A v → ∃ r, R r ∧ g.cell r x = v)
    (h_stack : ∀ x y, C x → C y → stack x = stack y) :
    IsValid (patch R C σ g) := by
  obtain ⟨hrow, hcol, hbox⟩ := hv
  -- a relabelled cell of the sub-grid still shows a symbol of `A`, and that symbol
  -- already occurs in the same row (resp. column) *inside* the sub-grid
  have row_wit : ∀ r x, R r → C x → ∃ x', C x' ∧ g.cell r x' = σ (g.cell r x) :=
    fun r x hr hx => h_row r _ hr (σ_A _ (h_in r x hr hx))
  have col_wit : ∀ r x, R r → C x → ∃ r', R r' ∧ g.cell r' x = σ (g.cell r x) :=
    fun r x hr hx => h_col x _ hx (σ_A _ (h_in r x hr hx))
  refine ⟨?_, ?_, ?_⟩
  · -- rows
    intro r x y h
    by_cases hP : R r ∧ C x
    · by_cases hQ : R r ∧ C y
      · rw [patch_in hP.1 hP.2, patch_in hQ.1 hQ.2] at h
        exact hrow r x y (σ_inj _ _ h)
      · rw [patch_in hP.1 hP.2, patch_out hQ] at h
        obtain ⟨x', hx', e⟩ := row_wit r x hP.1 hP.2
        have e' : x' = y := hrow r x' y (e.trans h)
        rw [e'] at hx'
        exact absurd ⟨hP.1, hx'⟩ hQ
    · by_cases hQ : R r ∧ C y
      · rw [patch_out hP, patch_in hQ.1 hQ.2] at h
        obtain ⟨y', hy', e⟩ := row_wit r y hQ.1 hQ.2
        have e' : y' = x := hrow r y' x (e.trans h.symm)
        rw [e'] at hy'
        exact absurd ⟨hQ.1, hy'⟩ hP
      · rw [patch_out hP, patch_out hQ] at h
        exact hrow r x y h
  · -- columns
    intro x r r' h
    by_cases hP : R r ∧ C x
    · by_cases hQ : R r' ∧ C x
      · rw [patch_in hP.1 hP.2, patch_in hQ.1 hQ.2] at h
        exact hcol x r r' (σ_inj _ _ h)
      · rw [patch_in hP.1 hP.2, patch_out hQ] at h
        obtain ⟨r'', hr'', e⟩ := col_wit r x hP.1 hP.2
        have e' : r'' = r' := hcol x r'' r' (e.trans h)
        rw [e'] at hr''
        exact absurd ⟨hr'', hP.2⟩ hQ
    · by_cases hQ : R r' ∧ C x
      · rw [patch_out hP, patch_in hQ.1 hQ.2] at h
        obtain ⟨r'', hr'', e⟩ := col_wit r' x hQ.1 hQ.2
        have e' : r'' = r := hcol x r'' r (e.trans h.symm)
        rw [e'] at hr''
        exact absurd ⟨hr'', hQ.2⟩ hP
      · rw [patch_out hP, patch_out hQ] at h
        exact hcol x r r' h
  · -- boxes
    intro r x r' y hb hs h
    by_cases hP : R r ∧ C x
    · by_cases hQ : R r' ∧ C y
      · rw [patch_in hP.1 hP.2, patch_in hQ.1 hQ.2] at h
        exact hbox r x r' y hb hs (σ_inj _ _ h)
      · rw [patch_in hP.1 hP.2, patch_out hQ] at h
        obtain ⟨x', hx', e⟩ := row_wit r x hP.1 hP.2
        obtain ⟨e₁, e₂⟩ :=
          hbox r x' r' y hb ((h_stack x' x hx' hP.2).trans hs) (e.trans h)
        rw [e₂] at hx'
        have hr' : R r' := by rw [← e₁]; exact hP.1
        exact absurd ⟨hr', hx'⟩ hQ
    · by_cases hQ : R r' ∧ C y
      · rw [patch_out hP, patch_in hQ.1 hQ.2] at h
        obtain ⟨y', hy', e⟩ := row_wit r' y hQ.1 hQ.2
        obtain ⟨e₁, e₂⟩ :=
          hbox r x r' y' hb (hs.trans (h_stack y y' hQ.2 hy')) (h.trans e.symm)
        rw [← e₂] at hy'
        have hr : R r := by rw [e₁]; exact hQ.1
        exact absurd ⟨hr, hy'⟩ hP
      · rw [patch_out hP, patch_out hQ] at h
        exact hbox r x r' y hb hs h

/-- **The trade on a cyclic subsquare.**  If two of the three symbols `x ≠ y` of the
subsquare are displayed by no clue inside it, then exchanging `x` and `y` on the
nine cells yields a different valid completion. -/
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
    Extends p (patch (OneOf r₁ r₂ r₃) (OneOf c₁ c₂ c₃) (swap x y) b₁) := by
  -- the nine cells only show `a`, `b`, `c`
  have h_in : ∀ r col, OneOf r₁ r₂ r₃ r → OneOf c₁ c₂ c₃ col → OneOf a b c (b₁.cell r col) := by
    intro r col hr hc
    rcases hr with h | h | h <;> rcases hc with k | k | k <;> rw [h, k] <;>
    first
      | exact Or.inl h11 | exact Or.inr (Or.inl h12) | exact Or.inr (Or.inr h13)
      | exact Or.inr (Or.inl h21) | exact Or.inr (Or.inr h22) | exact Or.inl h23
      | exact Or.inr (Or.inr h31) | exact Or.inl h32 | exact Or.inr (Or.inl h33)
  -- each of the three rows shows all of `a`, `b`, `c` inside the subsquare
  have h_row : ∀ r v, OneOf r₁ r₂ r₃ r → OneOf a b c v →
      ∃ col, OneOf c₁ c₂ c₃ col ∧ b₁.cell r col = v := by
    intro r v hr hv
    rcases hr with h | h | h <;> rcases hv with k | k | k <;> rw [h, k] <;>
    first
      | exact ⟨c₁, Or.inl rfl, h11⟩ | exact ⟨c₂, Or.inr (Or.inl rfl), h12⟩
      | exact ⟨c₃, Or.inr (Or.inr rfl), h13⟩
      | exact ⟨c₁, Or.inl rfl, h21⟩ | exact ⟨c₂, Or.inr (Or.inl rfl), h22⟩
      | exact ⟨c₃, Or.inr (Or.inr rfl), h23⟩
      | exact ⟨c₁, Or.inl rfl, h31⟩ | exact ⟨c₂, Or.inr (Or.inl rfl), h32⟩
      | exact ⟨c₃, Or.inr (Or.inr rfl), h33⟩
  -- and so does each of the three columns
  have h_col : ∀ col v, OneOf c₁ c₂ c₃ col → OneOf a b c v →
      ∃ r, OneOf r₁ r₂ r₃ r ∧ b₁.cell r col = v := by
    intro col v hc hv
    rcases hc with h | h | h <;> rcases hv with k | k | k <;> rw [h, k] <;>
    first
      | exact ⟨r₁, Or.inl rfl, h11⟩ | exact ⟨r₁, Or.inl rfl, h12⟩
      | exact ⟨r₁, Or.inl rfl, h13⟩
      | exact ⟨r₂, Or.inr (Or.inl rfl), h21⟩ | exact ⟨r₂, Or.inr (Or.inl rfl), h22⟩
      | exact ⟨r₂, Or.inr (Or.inl rfl), h23⟩
      | exact ⟨r₃, Or.inr (Or.inr rfl), h31⟩ | exact ⟨r₃, Or.inr (Or.inr rfl), h32⟩
      | exact ⟨r₃, Or.inr (Or.inr rfl), h33⟩
  -- the three columns share a stack
  have h_stack : ∀ u w, OneOf c₁ c₂ c₃ u → OneOf c₁ c₂ c₃ w → stack u = stack w := by
    intro u w hu hw
    rcases hu with h | h | h <;> rcases hw with k | k | k <;> rw [h, k] <;>
    first
      | rfl
      | exact hstack₁₂ | exact hstack₁₂.symm
      | exact hstack₂₃ | exact hstack₂₃.symm
      | exact hstack₁₂.trans hstack₂₃ | exact (hstack₁₂.trans hstack₂₃).symm
  refine ⟨?_, ?_, ?_⟩
  · -- distinct: row `r₁` shows `x` somewhere inside the subsquare; that cell now reads `y`
    intro heq
    obtain ⟨col, hcol, e⟩ := h_row r₁ x (Or.inl rfl) hx
    have h1 : (patch (OneOf r₁ r₂ r₃) (OneOf c₁ c₂ c₃) (swap x y) b₁).cell r₁ col
        = b₁.cell r₁ col := by rw [heq]
    rw [patch_in (Or.inl rfl) hcol, e, swap_left] at h1
    exact hxy h1.symm
  · exact patch_valid _ _ (OneOf a b c) (swap x y) h_valid₁
      (fun _ _ h => swap_inj h) (fun _ hv => swap_closed hx hy hv)
      h_in h_row h_col h_stack
  · -- clues survive: outside the subsquare nothing moves; inside, a clue is neither `x` nor `y`
    intro r col v hg
    have hv : b₁.cell r col = v := h_ext₁ r col v hg
    by_cases hP : OneOf r₁ r₂ r₃ r ∧ OneOf c₁ c₂ c₃ col
    · obtain ⟨hvx, hvy⟩ := h_clue r col v hP.1 hP.2 hg
      rw [patch_in hP.1 hP.2, hv]
      exact swap_of_ne hvx hvy
    · rw [patch_out hP]; exact hv

-- The proof below uses only `hab` of the nine distinctness hypotheses: the other eight
-- (`hr₁₂ hr₁₃ hr₂₃ hc₁₂ hc₁₃ hc₂₃ hac hbc`) are forced by `h11 … h33` and validity, or
-- are simply not needed.  The signature is kept as specified; the option silences the
-- resulting "unused variable" lint for this one theorem.
set_option linter.unusedVariables false in
-- Statement 3: Any partial board with no clues inside a stack-aligned 3×3 cyclic subsquare
-- cannot have a unique valid completion.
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
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  -- exchange `a` and `b` on the nine cells of the subsquare, and nowhere else
  refine ⟨patch (OneOf r₁ r₂ r₃) (OneOf c₁ c₂ c₃) (swap a b) b₁, ?_⟩
  refine cyclic_subsquare_trade p r₁ r₂ r₃ c₁ c₂ c₃ a b c a b hab
    (Or.inl rfl) (Or.inr (Or.inl rfl)) hstack₁₂ hstack₂₃ ?_ b₁ h_valid₁ h_ext₁
    h11 h12 h13 h21 h22 h23 h31 h32 h33
  -- there is no clue inside the subsquare, so nothing to protect
  intro r col v hr hc hg
  rw [h_empty r col hr hc] at hg
  cases hg

/-! ## Sharpening (not part of the required specification): one clue is not enough

At most one cell of the subsquare, `(r₀, c₀)`, may carry a clue.  Whatever symbol
it shows, the other two symbols of the subsquare can still be exchanged. -/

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
    ∃ b₂ : Board, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  -- any clue inside the subsquare sits at `(r₀, c₀)` and shows the solution's symbol there
  have h_one : ∀ r col v, OneOf r₁ r₂ r₃ r → OneOf c₁ c₂ c₃ col →
      p.given r col = some v → v = b₁.cell r₀ c₀ := by
    intro r col v hr hc hg
    by_cases hr0 : r = r₀
    · by_cases hc0 : col = c₀
      · rw [← hr0, ← hc0]; exact (h_ext₁ r col v hg).symm
      · rw [h_empty r col hr hc (Or.inr hc0)] at hg; cases hg
    · rw [h_empty r col hr hc (Or.inl hr0)] at hg; cases hg
  -- pick two symbols of the subsquare other than that one, and exchange them
  by_cases ha : b₁.cell r₀ c₀ = a
  · exact ⟨_, cyclic_subsquare_trade p r₁ r₂ r₃ c₁ c₂ c₃ a b c b c hbc
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hstack₁₂ hstack₂₃
      (fun r col v hr hc hg => by
        rw [h_one r col v hr hc hg, ha]; exact ⟨hab, hac⟩)
      b₁ h_valid₁ h_ext₁ h11 h12 h13 h21 h22 h23 h31 h32 h33⟩
  · by_cases hb : b₁.cell r₀ c₀ = b
    · exact ⟨_, cyclic_subsquare_trade p r₁ r₂ r₃ c₁ c₂ c₃ a b c a c hac
        (Or.inl rfl) (Or.inr (Or.inr rfl)) hstack₁₂ hstack₂₃
        (fun r col v hr hc hg => by
          rw [h_one r col v hr hc hg, hb]; exact ⟨hab.symm, hbc⟩)
        b₁ h_valid₁ h_ext₁ h11 h12 h13 h21 h22 h23 h31 h32 h33⟩
    · exact ⟨_, cyclic_subsquare_trade p r₁ r₂ r₃ c₁ c₂ c₃ a b c a b hab
        (Or.inl rfl) (Or.inr (Or.inl rfl)) hstack₁₂ hstack₂₃
        (fun r col v hr hc hg => by
          rw [h_one r col v hr hc hg]; exact ⟨ha, hb⟩)
        b₁ h_valid₁ h_ext₁ h11 h12 h13 h21 h22 h23 h31 h32 h33⟩
