/-!
# Non-uniqueness theorems for the general `(m * n) × (m * n)` Sudoku

Self-contained Lean 4 (core only, no imports).

The grid has side `m * n`.  Boxes are `m` rows high and `n` columns wide, so
there are `n` horizontal bands of height `m` and `m` vertical stacks of width `n`.

Main results
* `no_unique_of_two_unused`  : two symbols that no clue mentions can be exchanged.
* `no_unique_of_clue_bound`  : in particular `clueCount p + 2 ≤ m * n` rules out uniqueness.
* `empty_band_not_unique`    : for `2 ≤ m`, two rows of a clue-free band can be exchanged.
* `empty_stack_not_unique`   : for `2 ≤ n`, two columns of a clue-free stack can be exchanged.

Necessity of the side conditions (§8)
* `empty_band_claim_iff`     : for `0 < n`, the band statement holds  ↔  `2 ≤ m`.
* `empty_stack_claim_iff`    : for `0 < m`, the stack statement holds ↔  `2 ≤ n`.

Every second completion is an explicit transformation of the first.  Nothing
here enumerates boards, partial boards, or the symbols of the alphabet.
-/

/-! ## Specification (verbatim, unchanged) -/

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

/-! ## 1. Transpositions, on any type with decidable equality -/

/-- The transposition exchanging `a` and `b` and fixing everything else. -/
def swap {α : Type} [DecidableEq α] (a b x : α) : α :=
  if x = a then b else if x = b then a else x

section Swap

variable {α : Type} [DecidableEq α]

theorem swap_left (a b : α) : swap a b a = b := by
  simp [swap]

theorem swap_of_ne {a b x : α} (ha : x ≠ a) (hb : x ≠ b) : swap a b x = x := by
  simp [swap, ha, hb]

/-- A transposition is its own inverse. -/
theorem swap_swap (a b x : α) : swap a b (swap a b x) = x := by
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
theorem swap_inj {a b x y : α} (h : swap a b x = swap a b y) : x = y := by
  have h' := congrArg (swap a b) h
  rwa [swap_swap, swap_swap] at h'

/-- A function that cannot tell `a` from `b` cannot see the transposition. -/
theorem apply_swap {β : Type} (g : α → β) {a b : α} (h : g a = g b) (x : α) :
    g (swap a b x) = g x := by
  unfold swap
  by_cases h1 : x = a
  · rw [if_pos h1, h1]; exact h.symm
  · rw [if_neg h1]
    by_cases h2 : x = b
    · rw [if_pos h2, h2]; exact h
    · rw [if_neg h2]

end Swap

/-! ## 2. Pigeonhole for lists (no case split on the alphabet) -/

/-- **Pigeonhole.** A duplicate-free list all of whose members lie in `l` is no
longer than `l`. -/
theorem length_le_of_nodup_of_subset {α : Type} [DecidableEq α] :
    ∀ (u l : List α), u.Nodup → (∀ a, a ∈ u → a ∈ l) → u.length ≤ l.length
  | [], _, _, _ => Nat.zero_le _
  | a :: u, l, hnd, hsub => by
    obtain ⟨ha, hu⟩ := List.nodup_cons.mp hnd
    have hal : a ∈ l := hsub a List.mem_cons_self
    have hsub' : ∀ b, b ∈ u → b ∈ l.erase a := by
      intro b hb
      have hba : b ≠ a := fun e => ha (e ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (hsub b (List.mem_cons_of_mem a hb))
    have ih := length_le_of_nodup_of_subset u (l.erase a) hu hsub'
    have hlen : (l.erase a).length = l.length - 1 := List.length_erase_of_mem hal
    have hpos : 0 < l.length := List.length_pos_of_mem hal
    rw [List.length_cons]
    omega

/-- An injective map keeps a list duplicate-free. -/
theorem nodup_map_of_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y) :
    ∀ (l : List α), l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj f hf l hl⟩
    intro hmem
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hmem
    exact ha (hf b a e ▸ hb)

/-- A finite alphabet: a duplicate-free list containing every element. -/
structure Listing (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x, x ∈ elems

namespace Listing

variable {α : Type} [DecidableEq α]

/-- A list shorter than the alphabet misses some symbol. -/
theorem exists_not_mem (E : Listing α) (l : List α) (h : l.length < E.elems.length) :
    ∃ a, a ∉ l :=
  Classical.byContradiction fun hno =>
    have hall : ∀ a, a ∈ E.elems → a ∈ l := fun a _ =>
      Classical.byContradiction fun ha => hno ⟨a, ha⟩
    Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le h (length_le_of_nodup_of_subset E.elems l E.nodup hall))

/-- A list at least two shorter than the alphabet misses two distinct symbols. -/
theorem two_missing (E : Listing α) (l : List α) (h : l.length + 2 ≤ E.elems.length) :
    ∃ a b : α, a ≠ b ∧ a ∉ l ∧ b ∉ l := by
  obtain ⟨a, ha⟩ := E.exists_not_mem l (by omega)
  obtain ⟨b, hb⟩ := E.exists_not_mem (a :: l) (by rw [List.length_cons]; omega)
  refine ⟨a, b, ?_, ha, ?_⟩
  · intro e
    exact hb (e ▸ List.mem_cons_self)
  · intro hbl
    exact hb (List.mem_cons_of_mem a hbl)

/-- An injective map from the alphabet to itself hits every symbol. -/
theorem surj_of_inj (E : Listing α) (f : α → α) (hf : ∀ x y, f x = f y → x = y) (a : α) :
    ∃ c, f c = a :=
  Classical.byContradiction fun hno => by
    have ha : a ∉ E.elems.map f := by
      intro hmem
      obtain ⟨c, _, hc⟩ := List.mem_map.mp hmem
      exact hno ⟨c, hc⟩
    have hnd : (a :: E.elems.map f).Nodup :=
      List.nodup_cons.mpr ⟨ha, nodup_map_of_inj f hf E.elems E.nodup⟩
    have hle := length_le_of_nodup_of_subset (a :: E.elems.map f) E.elems hnd
      (fun x _ => E.complete x)
    rw [List.length_cons, List.length_map] at hle
    omega

end Listing

/-- `Fin N` is listed by `List.finRange N`, for every `N` at once. -/
def finListing (N : Nat) : Listing (Fin N) :=
  ⟨List.finRange N, List.nodup_finRange N, List.mem_finRange⟩

theorem finListing_length (N : Nat) : (finListing N).elems.length = N :=
  List.length_finRange

/-- In a valid board each row uses every symbol. -/
theorem row_surj {m n : Nat} {g : Board m n} (hv : IsValid g) (r v : Fin (m * n)) :
    ∃ c, g.cell r c = v :=
  (finListing (m * n)).surj_of_inj (g.cell r) (hv.1 r) v

/-- In a valid board each column uses every symbol. -/
theorem col_surj {m n : Nat} {g : Board m n} (hv : IsValid g) (c v : Fin (m * n)) :
    ∃ r, g.cell r c = v :=
  (finListing (m * n)).surj_of_inj (fun r => g.cell r c) (hv.2.1 c) v

/-! ## 3. Three symmetries of the solution set -/

/-- Rename the symbols: exchange `a` and `b` wherever they are written. -/
def relabel {m n : Nat} (a b : Fin (m * n)) (g : Board m n) : Board m n :=
  ⟨fun r c => swap a b (g.cell r c)⟩

/-- Exchange rows `r₁` and `r₂`. -/
def swapRows {m n : Nat} (r₁ r₂ : Fin (m * n)) (g : Board m n) : Board m n :=
  ⟨fun r c => g.cell (swap r₁ r₂ r) c⟩

/-- Exchange columns `c₁` and `c₂`. -/
def swapCols {m n : Nat} (c₁ c₂ : Fin (m * n)) (g : Board m n) : Board m n :=
  ⟨fun r c => g.cell r (swap c₁ c₂ c)⟩

theorem relabel_valid {m n : Nat} (a b : Fin (m * n)) {g : Board m n} (hv : IsValid g) :
    IsValid (relabel a b g) := by
  obtain ⟨hrow, hcol, hbox⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact hrow r c₁ c₂ (swap_inj h)
  · intro c r₁ r₂ h
    exact hcol c r₁ r₂ (swap_inj h)
  · intro r₁ c₁ r₂ c₂ hb hs h
    exact hbox r₁ c₁ r₂ c₂ hb hs (swap_inj h)

theorem swapRows_valid {m n : Nat} {r₁ r₂ : Fin (m * n)}
    (hband : band m n r₁ = band m n r₂) {g : Board m n} (hv : IsValid g) :
    IsValid (swapRows r₁ r₂ g) := by
  obtain ⟨hrow, hcol, hbox⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact hrow _ c₁ c₂ h
  · intro c x y h
    exact swap_inj (hcol c _ _ h)
  · intro x c₁ y c₂ hb hs h
    have hb' : band m n (swap r₁ r₂ x) = band m n (swap r₁ r₂ y) := by
      rw [apply_swap (band m n) hband, apply_swap (band m n) hband]; exact hb
    obtain ⟨e₁, e₂⟩ := hbox _ c₁ _ c₂ hb' hs h
    exact ⟨swap_inj e₁, e₂⟩

theorem swapCols_valid {m n : Nat} {c₁ c₂ : Fin (m * n)}
    (hstack : stack m n c₁ = stack m n c₂) {g : Board m n} (hv : IsValid g) :
    IsValid (swapCols c₁ c₂ g) := by
  obtain ⟨hrow, hcol, hbox⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro r x y h
    exact swap_inj (hrow r _ _ h)
  · intro c x y h
    exact hcol _ x y h
  · intro r x r' y hb hs h
    have hs' : stack m n (swap c₁ c₂ x) = stack m n (swap c₁ c₂ y) := by
      rw [apply_swap (stack m n) hstack, apply_swap (stack m n) hstack]; exact hs
    obtain ⟨e₁, e₂⟩ := hbox r _ r' _ hb hs' h
    exact ⟨e₁, swap_inj e₂⟩

/-! ## 4. Statement 1: two unused symbols -/

theorem no_unique_of_two_unused {m n : Nat}
    (p : PartialBoard m n) (a b : Fin (m * n)) (hab : a ≠ b)
    (ha : ∀ r c, p.given r c ≠ some a) (hb : ∀ r c, p.given r c ≠ some b)
    (b₁ : Board m n) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  -- `a` is itself a row index, and that row of `b₁` uses every symbol, `a` included
  obtain ⟨c₀, hc₀⟩ := row_surj h_valid₁ a a
  refine ⟨relabel a b b₁, ?_, relabel_valid a b h_valid₁, ?_⟩
  · -- distinct: that cell now reads `b`
    intro heq
    have h1 : (relabel a b b₁).cell a c₀ = b₁.cell a c₀ := by rw [heq]
    have h2 : (relabel a b b₁).cell a c₀ = b := by
      show swap a b (b₁.cell a c₀) = b
      rw [hc₀]; exact swap_left a b
    exact hab (hc₀.symm.trans (h1.symm.trans h2))
  · -- clues survive: a clue's symbol is neither `a` nor `b`, so the swap fixes it
    intro r c v hg
    have hv : b₁.cell r c = v := h_ext₁ r c v hg
    have hva : v ≠ a := fun e => ha r c (e ▸ hg)
    have hvb : v ≠ b := fun e => hb r c (e ▸ hg)
    show swap a b (b₁.cell r c) = v
    rw [hv]; exact swap_of_ne hva hvb

/-! ## 5. Statement 1, counting form

The specification gives no `clueCount` for the general grid.  The definition
below is the 6×6 one with `allSyms` replaced by `List.finRange (m * n)`. -/

/-- The number of cells that carry a clue. -/
def clueCount {m n : Nat} (p : PartialBoard m n) : Nat :=
  (List.finRange (m * n)).foldl (fun acc r =>
    acc + ((List.finRange (m * n)).filter (fun c => (p.given r c).isSome)).length) 0

/-- The symbols written in the clues, read off row by row. -/
def clueValues {m n : Nat} (p : PartialBoard m n) : List (Fin (m * n)) :=
  (List.finRange (m * n)).flatMap (fun r => (List.finRange (m * n)).filterMap (fun c => p.given r c))

theorem length_filterMap_eq {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length = (l.filter (fun x => (f x).isSome)).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h, ih]

/-- Summing lengths with `foldl` measures the concatenation. -/
theorem foldl_add_length {α β : Type} (g : α → List β) (h : α → Nat)
    (hg : ∀ a, (g a).length = h a) (L : List α) :
    ∀ k : Nat, L.foldl (fun acc a => acc + h a) k = k + (L.flatMap g).length := by
  induction L with
  | nil => intro k; simp
  | cons a L ih =>
    intro k
    rw [List.foldl_cons, ih, List.flatMap_cons, List.length_append, hg]
    omega

/-- There are exactly `clueCount p` clue symbols. -/
theorem clueValues_length {m n : Nat} (p : PartialBoard m n) :
    (clueValues p).length = clueCount p := by
  have h := foldl_add_length
    (fun r => (List.finRange (m * n)).filterMap (fun c => p.given r c))
    (fun r => ((List.finRange (m * n)).filter (fun c => (p.given r c).isSome)).length)
    (fun r => length_filterMap_eq _ _) (List.finRange (m * n)) 0
  unfold clueValues clueCount
  rw [h]; omega

/-- Every clue's symbol is on that list. -/
theorem mem_clueValues {m n : Nat} {p : PartialBoard m n} {r c v : Fin (m * n)}
    (h : p.given r c = some v) : v ∈ clueValues p := by
  unfold clueValues
  exact List.mem_flatMap.mpr
    ⟨r, List.mem_finRange r, List.mem_filterMap.mpr ⟨c, List.mem_finRange c, h⟩⟩

/-- Few clues leave two symbols unmentioned. -/
theorem two_unused_of_clue_bound {m n : Nat} (p : PartialBoard m n)
    (h : clueCount p + 2 ≤ m * n) :
    ∃ a b : Fin (m * n), a ≠ b ∧
      (∀ r c, p.given r c ≠ some a) ∧ (∀ r c, p.given r c ≠ some b) := by
  have hlen : (clueValues p).length + 2 ≤ (finListing (m * n)).elems.length := by
    rw [clueValues_length, finListing_length]; exact h
  obtain ⟨a, b, hab, ha, hb⟩ := (finListing (m * n)).two_missing (clueValues p) hlen
  exact ⟨a, b, hab, fun r c hg => ha (mem_clueValues hg), fun r c hg => hb (mem_clueValues hg)⟩

theorem no_unique_of_clue_bound {m n : Nat}
    (p : PartialBoard m n) (h_clues : clueCount p + 2 ≤ m * n)
    (b₁ : Board m n) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  obtain ⟨a, b, hab, ha, hb⟩ := two_unused_of_clue_bound p h_clues
  exact no_unique_of_two_unused p a b hab ha hb b₁ h_valid₁ h_ext₁

/-! ## 6. Statement 2: a clue-free band -/

/-- Row form: two clue-free rows of the same band can be exchanged. -/
theorem empty_row_pair_not_unique {m n : Nat}
    (p : PartialBoard m n) (r₁ r₂ : Fin (m * n)) (hne : r₁ ≠ r₂)
    (hband : band m n r₁ = band m n r₂)
    (h₁ : ∀ c, p.given r₁ c = none) (h₂ : ∀ c, p.given r₂ c = none)
    (b₁ : Board m n) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  refine ⟨swapRows r₁ r₂ b₁, ?_, swapRows_valid hband h_valid₁, ?_⟩
  · -- distinct: a column never repeats a symbol, so the two rows differ in column `r₁`
    intro heq
    have h1 : (swapRows r₁ r₂ b₁).cell r₁ r₁ = b₁.cell r₁ r₁ := by rw [heq]
    have h2 : (swapRows r₁ r₂ b₁).cell r₁ r₁ = b₁.cell r₂ r₁ := by
      show b₁.cell (swap r₁ r₂ r₁) r₁ = b₁.cell r₂ r₁
      rw [swap_left]
    exact hne (h_valid₁.2.1 r₁ r₁ r₂ (h1.symm.trans h2))
  · -- clues survive: a clue sits in neither row, and the other rows do not move
    intro r c v hg
    have hr1 : r ≠ r₁ := by
      intro e; rw [e, h₁ c] at hg; cases hg
    have hr2 : r ≠ r₂ := by
      intro e; rw [e, h₂ c] at hg; cases hg
    show b₁.cell (swap r₁ r₂ r) c = v
    rw [swap_of_ne hr1 hr2]; exact h_ext₁ r c v hg

/-- **This is where `2 ≤ m` is used.** Band `k` starts at row `k * m`; its second
row `k * m + 1` is still inside the band exactly because the band is at least
two rows high. -/
theorem band_two_rows {m n : Nat} (hm : 2 ≤ m) (k : Fin n) :
    ∃ r₁ r₂ : Fin (m * n), r₁ ≠ r₂ ∧ band m n r₁ = k.val ∧ band m n r₂ = k.val := by
  have h1 : (k.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m k.isLt
  have hlt : k.val * m + 1 < m * n := by
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.mul_comm m n]; omega
  refine ⟨⟨k.val * m, by omega⟩, ⟨k.val * m + 1, hlt⟩, ?_, ?_, ?_⟩
  · intro e
    have e' : k.val * m = k.val * m + 1 := congrArg Fin.val e
    omega
  · show k.val * m / m = k.val
    exact Nat.mul_div_cancel _ (by omega)
  · show (k.val * m + 1) / m = k.val
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]; omega

theorem empty_band_not_unique {m n : Nat} (hm : 2 ≤ m)
    (p : PartialBoard m n) (k : Fin n)
    (h_empty : ∀ r c, band m n r = k.val → p.given r c = none)
    (b₁ : Board m n) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  obtain ⟨r₁, r₂, hne, hk₁, hk₂⟩ := band_two_rows hm k
  exact empty_row_pair_not_unique p r₁ r₂ hne (hk₁.trans hk₂.symm)
    (fun c => h_empty r₁ c hk₁) (fun c => h_empty r₂ c hk₂) b₁ h_valid₁ h_ext₁

/-! ## 7. Statement 3: a clue-free stack -/

/-- Column form: two clue-free columns of the same stack can be exchanged. -/
theorem empty_col_pair_not_unique {m n : Nat}
    (p : PartialBoard m n) (c₁ c₂ : Fin (m * n)) (hne : c₁ ≠ c₂)
    (hstack : stack m n c₁ = stack m n c₂)
    (h₁ : ∀ r, p.given r c₁ = none) (h₂ : ∀ r, p.given r c₂ = none)
    (b₁ : Board m n) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  refine ⟨swapCols c₁ c₂ b₁, ?_, swapCols_valid hstack h_valid₁, ?_⟩
  · -- distinct: a row never repeats a symbol, so the two columns differ in row `c₁`
    intro heq
    have h1 : (swapCols c₁ c₂ b₁).cell c₁ c₁ = b₁.cell c₁ c₁ := by rw [heq]
    have h2 : (swapCols c₁ c₂ b₁).cell c₁ c₁ = b₁.cell c₁ c₂ := by
      show b₁.cell c₁ (swap c₁ c₂ c₁) = b₁.cell c₁ c₂
      rw [swap_left]
    exact hne (h_valid₁.1 c₁ c₁ c₂ (h1.symm.trans h2))
  · intro r c v hg
    have hc1 : c ≠ c₁ := by
      intro e; rw [e, h₁ r] at hg; cases hg
    have hc2 : c ≠ c₂ := by
      intro e; rw [e, h₂ r] at hg; cases hg
    show b₁.cell r (swap c₁ c₂ c) = v
    rw [swap_of_ne hc1 hc2]; exact h_ext₁ r c v hg

/-- **This is where `2 ≤ n` is used.** Stack `k` starts at column `k * n`; its
second column `k * n + 1` is still inside the stack exactly because the stack is
at least two columns wide. -/
theorem stack_two_cols {m n : Nat} (hn : 2 ≤ n) (k : Fin m) :
    ∃ c₁ c₂ : Fin (m * n), c₁ ≠ c₂ ∧ stack m n c₁ = k.val ∧ stack m n c₂ = k.val := by
  have h1 : (k.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n k.isLt
  have hlt : k.val * n + 1 < m * n := by
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  refine ⟨⟨k.val * n, by omega⟩, ⟨k.val * n + 1, hlt⟩, ?_, ?_, ?_⟩
  · intro e
    have e' : k.val * n = k.val * n + 1 := congrArg Fin.val e
    omega
  · show k.val * n / n = k.val
    exact Nat.mul_div_cancel _ (by omega)
  · show (k.val * n + 1) / n = k.val
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]; omega

theorem empty_stack_not_unique {m n : Nat} (hn : 2 ≤ n)
    (p : PartialBoard m n) (k : Fin m)
    (h_empty : ∀ r c, stack m n c = k.val → p.given r c = none)
    (b₁ : Board m n) (h_valid₁ : IsValid b₁) (h_ext₁ : Extends p b₁) :
    ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂ := by
  obtain ⟨c₁, c₂, hne, hk₁, hk₂⟩ := stack_two_cols hn k
  exact empty_col_pair_not_unique p c₁ c₂ hne (hk₁.trans hk₂.symm)
    (fun r => h_empty r c₁ hk₁) (fun r => h_empty r c₂ hk₂) b₁ h_valid₁ h_ext₁

/-! ## 8. The hypotheses `2 ≤ m` and `2 ≤ n` cannot be dropped

With `m = 1` a band is a single row.  A single missing row of a valid grid is
forced: each column already shows every symbol but one.  So the puzzle "all of
a solution except one row" has a clue-free band and a unique completion.  The
same holds for a single missing column when `n = 1`.  With `m = 0` (or `n = 0`)
the grid has no cells, hence exactly one board, and nothing to exchange. -/

/-- The statement of `empty_band_not_unique` without the hypothesis `2 ≤ m`. -/
def EmptyBandClaim (m n : Nat) : Prop :=
  ∀ (p : PartialBoard m n) (k : Fin n),
    (∀ r c, band m n r = k.val → p.given r c = none) →
    ∀ b₁ : Board m n, IsValid b₁ → Extends p b₁ →
      ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂

/-- The statement of `empty_stack_not_unique` without the hypothesis `2 ≤ n`. -/
def EmptyStackClaim (m n : Nat) : Prop :=
  ∀ (p : PartialBoard m n) (k : Fin m),
    (∀ r c, stack m n c = k.val → p.given r c = none) →
    ∀ b₁ : Board m n, IsValid b₁ → Extends p b₁ →
      ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂

theorem board_ext {m n : Nat} {g h : Board m n} (e : ∀ r c, g.cell r c = h.cell r c) :
    g = h :=
  match g, h, e with
  | ⟨_⟩, ⟨_⟩, e => congrArg Board.mk (funext fun r => funext fun c => e r c)

/-! ### One missing row, or one missing column, is forced -/

/-- The puzzle that reveals every cell of `g` except those of row `r₀`. -/
def allButRow {m n : Nat} (g : Board m n) (r₀ : Fin (m * n)) : PartialBoard m n :=
  ⟨fun r c => if r = r₀ then none else some (g.cell r c)⟩

/-- The puzzle that reveals every cell of `g` except those of column `c₀`. -/
def allButCol {m n : Nat} (g : Board m n) (c₀ : Fin (m * n)) : PartialBoard m n :=
  ⟨fun r c => if c = c₀ then none else some (g.cell r c)⟩

theorem allButRow_extends {m n : Nat} (g : Board m n) (r₀ : Fin (m * n)) :
    Extends (allButRow g r₀) g := by
  intro r c v hg
  by_cases hr : r = r₀
  · have hnone : (allButRow g r₀).given r c = none := if_pos hr
    rw [hnone] at hg; cases hg
  · have hsome : (allButRow g r₀).given r c = some (g.cell r c) := if_neg hr
    rw [hsome] at hg
    exact Option.some.inj hg

theorem allButCol_extends {m n : Nat} (g : Board m n) (c₀ : Fin (m * n)) :
    Extends (allButCol g c₀) g := by
  intro r c v hg
  by_cases hc : c = c₀
  · have hnone : (allButCol g c₀).given r c = none := if_pos hc
    rw [hnone] at hg; cases hg
  · have hsome : (allButCol g c₀).given r c = some (g.cell r c) := if_neg hc
    rw [hsome] at hg
    exact Option.some.inj hg

/-- **A missing row is forced**, for every `m` and `n`.  If `h` showed `v` at
`(r₀, c)`, find the row `r'` where `g` shows `v` in column `c`.  Were `r' ≠ r₀`,
`h` would show `v` twice in column `c`. -/
theorem unique_of_allButRow {m n : Nat} {g h : Board m n} (hg : IsValid g) (hh : IsValid h)
    (r₀ : Fin (m * n)) (hext : Extends (allButRow g r₀) h) : h = g := by
  have off : ∀ r c, r ≠ r₀ → h.cell r c = g.cell r c := fun r c hr =>
    hext r c _ (if_neg hr)
  apply board_ext
  intro r c
  by_cases hr : r = r₀
  · obtain ⟨r', hr'⟩ := col_surj hg c (h.cell r c)
    by_cases e : r' = r
    · rw [e] at hr'; exact hr'.symm
    · have e' : r' ≠ r₀ := fun k => e (k.trans hr.symm)
      exact absurd (hh.2.1 c r' r ((off r' c e').trans hr')) e
  · exact off r c hr

/-- **A missing column is forced**, for every `m` and `n`. -/
theorem unique_of_allButCol {m n : Nat} {g h : Board m n} (hg : IsValid g) (hh : IsValid h)
    (c₀ : Fin (m * n)) (hext : Extends (allButCol g c₀) h) : h = g := by
  have off : ∀ r c, c ≠ c₀ → h.cell r c = g.cell r c := fun r c hc =>
    hext r c _ (if_neg hc)
  apply board_ext
  intro r c
  by_cases hc : c = c₀
  · obtain ⟨c', hc'⟩ := row_surj hg r (h.cell r c)
    by_cases e : c' = c
    · rw [e] at hc'; exact hc'.symm
    · have e' : c' ≠ c₀ := fun k => e (k.trans hc.symm)
      exact absurd (hh.1 r c' c ((off r c' e').trans hc')) e
  · exact off r c hc

/-! ### A valid board to start from: the cyclic Latin square -/

/-- Addition modulo `N` is cancellative on residues. -/
theorem add_mod_inj {N a b c : Nat} (ha : a < N) (hb : b < N) (hc : c < N)
    (h : (a + b) % N = (a + c) % N) : b = c := by
  have red : ∀ x, x < N + N → (x % N = x ∧ x < N) ∨ (x % N = x - N ∧ N ≤ x) := by
    intro x hx
    by_cases hlt : x < N
    · exact Or.inl ⟨Nat.mod_eq_of_lt hlt, hlt⟩
    · have hge : N ≤ x := Nat.le_of_not_lt hlt
      refine Or.inr ⟨?_, hge⟩
      rw [Nat.mod_eq_sub_mod hge]
      exact Nat.mod_eq_of_lt (by omega)
  rcases red (a + b) (by omega) with ⟨e₁, _⟩ | ⟨e₁, _⟩ <;>
  rcases red (a + c) (by omega) with ⟨e₂, _⟩ | ⟨e₂, _⟩ <;>
  omega

/-- The board whose cell `(r, c)` shows `r + c` modulo the side length. -/
def cyclic (m n : Nat) : Board m n :=
  ⟨fun r c => ⟨(r.val + c.val) % (m * n),
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩⟩

theorem cyclic_row_inj (m n : Nat) (r c₁ c₂ : Fin (m * n))
    (h : (cyclic m n).cell r c₁ = (cyclic m n).cell r c₂) : c₁ = c₂ :=
  Fin.ext (add_mod_inj r.isLt c₁.isLt c₂.isLt (congrArg Fin.val h))

theorem cyclic_col_inj (m n : Nat) (c r₁ r₂ : Fin (m * n))
    (h : (cyclic m n).cell r₁ c = (cyclic m n).cell r₂ c) : r₁ = r₂ := by
  have h' : (r₁.val + c.val) % (m * n) = (r₂.val + c.val) % (m * n) := congrArg Fin.val h
  rw [Nat.add_comm r₁.val, Nat.add_comm r₂.val] at h'
  exact Fin.ext (add_mod_inj c.isLt r₁.isLt r₂.isLt h')

/-- With bands of height one, a box is part of a row, so the cyclic square is valid. -/
theorem cyclic_valid_of_height_one (n : Nat) : IsValid (cyclic 1 n) := by
  refine ⟨cyclic_row_inj 1 n, cyclic_col_inj 1 n, ?_⟩
  intro r₁ c₁ r₂ c₂ hb _ h
  have hr : r₁ = r₂ := by
    apply Fin.ext
    have hb' : r₁.val / 1 = r₂.val / 1 := hb
    rwa [Nat.div_one, Nat.div_one] at hb'
  refine ⟨hr, ?_⟩
  rw [hr] at h
  exact cyclic_row_inj 1 n r₂ c₁ c₂ h

/-- With stacks of width one, a box is part of a column, so the cyclic square is valid. -/
theorem cyclic_valid_of_width_one (m : Nat) : IsValid (cyclic m 1) := by
  refine ⟨cyclic_row_inj m 1, cyclic_col_inj m 1, ?_⟩
  intro r₁ c₁ r₂ c₂ _ hs h
  have hc : c₁ = c₂ := by
    apply Fin.ext
    have hs' : c₁.val / 1 = c₂.val / 1 := hs
    rwa [Nat.div_one, Nat.div_one] at hs'
  refine ⟨?_, hc⟩
  rw [hc] at h
  exact cyclic_col_inj m 1 c₂ r₁ r₂ h

/-! ### The counterexamples -/

/-- `m = 1`: reveal everything but row `0`.  Band `0` is that row, so it is
clue-free, yet the completion is unique. -/
theorem empty_band_claim_fails_of_height_one {n : Nat} (hn : 0 < n) :
    ¬ EmptyBandClaim 1 n := by
  intro H
  have hpos : 0 < 1 * n := by omega
  have h_empty : ∀ (r c : Fin (1 * n)), band 1 n r = (⟨0, hn⟩ : Fin n).val →
      (allButRow (cyclic 1 n) ⟨0, hpos⟩).given r c = none := by
    intro r c hb
    have hb' : r.val / 1 = 0 := hb
    rw [Nat.div_one] at hb'
    exact if_pos (Fin.ext hb')
  obtain ⟨b₂, hne, hv₂, hext₂⟩ :=
    H (allButRow (cyclic 1 n) ⟨0, hpos⟩) ⟨0, hn⟩ h_empty (cyclic 1 n)
      (cyclic_valid_of_height_one n) (allButRow_extends _ _)
  exact hne (unique_of_allButRow (cyclic_valid_of_height_one n) hv₂ _ hext₂)

/-- `n = 1`: reveal everything but column `0`. -/
theorem empty_stack_claim_fails_of_width_one {m : Nat} (hm : 0 < m) :
    ¬ EmptyStackClaim m 1 := by
  intro H
  have hpos : 0 < m * 1 := by omega
  have h_empty : ∀ (r c : Fin (m * 1)), stack m 1 c = (⟨0, hm⟩ : Fin m).val →
      (allButCol (cyclic m 1) ⟨0, hpos⟩).given r c = none := by
    intro r c hs
    have hs' : c.val / 1 = 0 := hs
    rw [Nat.div_one] at hs'
    exact if_pos (Fin.ext hs')
  obtain ⟨b₂, hne, hv₂, hext₂⟩ :=
    H (allButCol (cyclic m 1) ⟨0, hpos⟩) ⟨0, hm⟩ h_empty (cyclic m 1)
      (cyclic_valid_of_width_one m) (allButCol_extends _ _)
  exact hne (unique_of_allButCol (cyclic_valid_of_width_one m) hv₂ _ hext₂)

/-- A grid of side `0` has exactly one board, the empty one: valid, and unique. -/
theorem claim_fails_of_side_zero {m n : Nat} (h0 : m * n = 0)
    (H : ∀ (p : PartialBoard m n) (b₁ : Board m n), IsValid b₁ → Extends p b₁ →
      ∃ b₂ : Board m n, b₂ ≠ b₁ ∧ IsValid b₂ ∧ Extends p b₂) : False := by
  have elim : ∀ (x : Fin (m * n)), False := fun x => by
    have := x.isLt; omega
  obtain ⟨b₂, hne, _, _⟩ := H ⟨fun _ _ => none⟩ ⟨fun r _ => r⟩
    ⟨fun r => (elim r).elim, fun c => (elim c).elim, fun r => (elim r).elim⟩
    (fun r => (elim r).elim)
  exact hne (board_ext fun r => (elim r).elim)

theorem empty_band_claim_fails_of_height_zero {n : Nat} (hn : 0 < n) :
    ¬ EmptyBandClaim 0 n := fun H =>
  claim_fails_of_side_zero (Nat.zero_mul n) fun p b₁ hv hext =>
    H p ⟨0, hn⟩ (fun r => (by have := r.isLt; omega : False).elim) b₁ hv hext

theorem empty_stack_claim_fails_of_width_zero {m : Nat} (hm : 0 < m) :
    ¬ EmptyStackClaim m 0 := fun H =>
  claim_fails_of_side_zero (Nat.mul_zero m) fun p b₁ hv hext =>
    H p ⟨0, hm⟩ (fun r => (by have := r.isLt; omega : False).elim) b₁ hv hext

/-! ### The hypotheses are exactly right -/

/-- As soon as there is a band at all (`0 < n`), the band statement holds
if and only if `2 ≤ m`. -/
theorem empty_band_claim_iff {m n : Nat} (hn : 0 < n) : EmptyBandClaim m n ↔ 2 ≤ m := by
  constructor
  · intro H
    match m, H with
    | 0, H => exact absurd H (empty_band_claim_fails_of_height_zero hn)
    | 1, H => exact absurd H (empty_band_claim_fails_of_height_one hn)
    | m + 2, _ => omega
  · intro hm p k h_empty b₁ hv hext
    exact empty_band_not_unique hm p k h_empty b₁ hv hext

/-- As soon as there is a stack at all (`0 < m`), the stack statement holds
if and only if `2 ≤ n`. -/
theorem empty_stack_claim_iff {m n : Nat} (hm : 0 < m) : EmptyStackClaim m n ↔ 2 ≤ n := by
  constructor
  · intro H
    match n, H with
    | 0, H => exact absurd H (empty_stack_claim_fails_of_width_zero hm)
    | 1, H => exact absurd H (empty_stack_claim_fails_of_width_one hm)
    | n + 2, _ => omega
  · intro hn p k h_empty b₁ hv hext
    exact empty_stack_not_unique hn p k h_empty b₁ hv hext

/-! ## 9. Standardising the top row preserves uniqueness

Rename the symbols so that the top row of a solution reads `0, 1, 2, …`.  The
renaming is a bijection of the symbols, applied to the solution and to the
clues alike.  It maps valid completions of the puzzle to valid completions of
the renamed puzzle, one to one, so the puzzle has a unique completion exactly
when the renamed puzzle does.  This is the step that lets a search fix the top
row and divide the number of grids by `(m * n)!`. -/

/-- Rename the symbols of a board by `σ`. -/
def Board.relabelBy {m n : Nat} (σ : Fin (m * n) → Fin (m * n)) (g : Board m n) : Board m n :=
  ⟨fun r c => σ (g.cell r c)⟩

/-- Rename the symbols of the clues by `σ`. -/
def PartialBoard.relabelBy {m n : Nat} (σ : Fin (m * n) → Fin (m * n))
    (p : PartialBoard m n) : PartialBoard m n :=
  ⟨fun r c => (p.given r c).map σ⟩

/-- `p` has exactly one valid completion. -/
def HasUniqueCompletion {m n : Nat} (p : PartialBoard m n) : Prop :=
  ∃ b : Board m n, IsValid b ∧ Extends p b ∧
    ∀ b' : Board m n, IsValid b' → Extends p b' → b' = b

/-- A bijection of the symbols, given together with its inverse. -/
structure SymPerm (N : Nat) where
  toFun : Fin N → Fin N
  invFun : Fin N → Fin N
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

theorem SymPerm.inj {N : Nat} (e : SymPerm N) (x y : Fin N) (h : e.toFun x = e.toFun y) :
    x = y := by
  have h' := congrArg e.invFun h
  rwa [e.left_inv, e.left_inv] at h'

/-- Renaming by an injective map keeps a board valid. -/
theorem relabelBy_valid {m n : Nat} {σ : Fin (m * n) → Fin (m * n)}
    (hσ : ∀ x y, σ x = σ y → x = y) {g : Board m n} (hv : IsValid g) :
    IsValid (g.relabelBy σ) := by
  obtain ⟨hrow, hcol, hbox⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact hrow r c₁ c₂ (hσ _ _ h)
  · intro c r₁ r₂ h
    exact hcol c r₁ r₂ (hσ _ _ h)
  · intro r₁ c₁ r₂ c₂ hb hs h
    exact hbox r₁ c₁ r₂ c₂ hb hs (hσ _ _ h)

/-- Renaming board and clues together keeps the board a completion. -/
theorem relabelBy_extends {m n : Nat} (σ : Fin (m * n) → Fin (m * n))
    {p : PartialBoard m n} {g : Board m n} (he : Extends p g) :
    Extends (p.relabelBy σ) (g.relabelBy σ) := by
  intro r c v hg
  have hg' : (p.given r c).map σ = some v := hg
  cases hp : p.given r c with
  | none => rw [hp] at hg'; cases hg'
  | some w =>
    rw [hp] at hg'
    have hw : σ w = v := Option.some.inj hg'
    show σ (g.cell r c) = v
    rw [he r c w hp]; exact hw

/-- A completion of the renamed clues, renamed back, completes the original clues. -/
theorem extends_of_relabelBy {m n : Nat} {σ τ : Fin (m * n) → Fin (m * n)}
    (hl : ∀ x, τ (σ x) = x) {p : PartialBoard m n} {g : Board m n}
    (he : Extends (p.relabelBy σ) g) : Extends p (g.relabelBy τ) := by
  intro r c w hp
  have hg : (p.relabelBy σ).given r c = some (σ w) := by
    show (p.given r c).map σ = some (σ w)
    rw [hp]; rfl
  show τ (g.cell r c) = w
  rw [he r c (σ w) hg]; exact hl w

/-- Renaming there and back again changes nothing. -/
theorem relabelBy_relabelBy {m n : Nat} {σ τ : Fin (m * n) → Fin (m * n)}
    (hl : ∀ x, τ (σ x) = x) (g : Board m n) : (g.relabelBy σ).relabelBy τ = g :=
  board_ext fun r c => hl (g.cell r c)

/-- **Renaming the symbols preserves uniqueness of the completion**: one direction. -/
theorem unique_relabelBy {m n : Nat} (e : SymPerm (m * n)) {p : PartialBoard m n} {b : Board m n}
    (hu : ∀ b' : Board m n, IsValid b' → Extends p b' → b' = b) :
    ∀ b' : Board m n, IsValid b' → Extends (p.relabelBy e.toFun) b' →
      b' = b.relabelBy e.toFun := by
  intro b' hv' he'
  -- rename `b'` back; it completes `p`, so it is `b`; rename forward again
  have hinv : ∀ x y, e.invFun x = e.invFun y → x = y := by
    intro x y h
    have h' := congrArg e.toFun h
    rwa [e.right_inv, e.right_inv] at h'
  have hb : b'.relabelBy e.invFun = b :=
    hu _ (relabelBy_valid hinv hv') (extends_of_relabelBy e.left_inv he')
  rw [← hb]
  exact (relabelBy_relabelBy e.right_inv b').symm

/-- **Renaming the symbols preserves uniqueness of the completion**: both directions. -/
theorem hasUniqueCompletion_relabelBy_iff {m n : Nat} (e : SymPerm (m * n))
    (p : PartialBoard m n) :
    HasUniqueCompletion p ↔ HasUniqueCompletion (p.relabelBy e.toFun) := by
  constructor
  · rintro ⟨b, hv, he, hu⟩
    exact ⟨b.relabelBy e.toFun, relabelBy_valid e.inj hv, relabelBy_extends _ he,
      unique_relabelBy e hu⟩
  · rintro ⟨B, hv, he, hu⟩
    refine ⟨B.relabelBy e.invFun, ?_, extends_of_relabelBy e.left_inv he, ?_⟩
    · refine relabelBy_valid ?_ hv
      intro x y h
      have h' := congrArg e.toFun h
      rwa [e.right_inv, e.right_inv] at h'
    · intro b' hv' he'
      have hB : b'.relabelBy e.toFun = B :=
        hu _ (relabelBy_valid e.inj hv') (relabelBy_extends _ he')
      rw [← hB]
      exact (relabelBy_relabelBy e.left_inv b').symm

/-- **The standardising bijection exists.**  For any row `r₀` of a valid board, the
map sending the symbol in column `c` of that row to `c` is a bijection of the
symbols: its inverse is the row itself. -/
theorem exists_standardising {m n : Nat} {b : Board m n} (hv : IsValid b)
    (r₀ : Fin (m * n)) : ∃ e : SymPerm (m * n), ∀ c, e.toFun (b.cell r₀ c) = c := by
  have spec : ∀ v, b.cell r₀ (Classical.choose (row_surj hv r₀ v)) = v :=
    fun v => Classical.choose_spec (row_surj hv r₀ v)
  have key : ∀ c, Classical.choose (row_surj hv r₀ (b.cell r₀ c)) = c :=
    fun c => hv.1 r₀ _ _ (spec (b.cell r₀ c))
  exact ⟨⟨fun v => Classical.choose (row_surj hv r₀ v), fun c => b.cell r₀ c, spec, key⟩, key⟩

/-- **Standardising a row preserves uniqueness.**  Given a valid completion `b` of
`p` and a row `r₀`, there is a bijection of the symbols after which

* row `r₀` of the solution reads `c` in every column `c`,
* the renamed board is a valid completion of the renamed puzzle,
* `b` is the only completion of `p` iff the renamed board is the only completion
  of the renamed puzzle, and
* `p` has a unique completion iff the renamed puzzle has. -/
theorem standardise_row {m n : Nat} (p : PartialBoard m n) (b : Board m n)
    (hv : IsValid b) (he : Extends p b) (r₀ : Fin (m * n)) :
    ∃ e : SymPerm (m * n),
      (∀ c, (b.relabelBy e.toFun).cell r₀ c = c) ∧
      IsValid (b.relabelBy e.toFun) ∧
      Extends (p.relabelBy e.toFun) (b.relabelBy e.toFun) ∧
      ((∀ b' : Board m n, IsValid b' → Extends p b' → b' = b) ↔
        (∀ b' : Board m n, IsValid b' → Extends (p.relabelBy e.toFun) b' →
          b' = b.relabelBy e.toFun)) ∧
      (HasUniqueCompletion p ↔ HasUniqueCompletion (p.relabelBy e.toFun)) := by
  obtain ⟨e, hstd⟩ := exists_standardising hv r₀
  refine ⟨e, hstd, relabelBy_valid e.inj hv, relabelBy_extends _ he, ⟨unique_relabelBy e, ?_⟩,
    hasUniqueCompletion_relabelBy_iff e p⟩
  -- uniqueness of the renamed board gives uniqueness of `b`
  intro hu b' hv' he'
  have h1 : b'.relabelBy e.toFun = b.relabelBy e.toFun :=
    hu _ (relabelBy_valid e.inj hv') (relabelBy_extends _ he')
  have h2 := congrArg (Board.relabelBy e.invFun) h1
  rwa [relabelBy_relabelBy e.left_inv, relabelBy_relabelBy e.left_inv] at h2

/-- The top-row form: `b.cell 0 c = c` for every column `c`, on any non-empty grid. -/
theorem standardise_top_row {m n : Nat} (h0 : 0 < m * n) (p : PartialBoard m n)
    (b : Board m n) (hv : IsValid b) (he : Extends p b) :
    ∃ e : SymPerm (m * n),
      (∀ c, (b.relabelBy e.toFun).cell ⟨0, h0⟩ c = c) ∧
      IsValid (b.relabelBy e.toFun) ∧
      Extends (p.relabelBy e.toFun) (b.relabelBy e.toFun) ∧
      ((∀ b' : Board m n, IsValid b' → Extends p b' → b' = b) ↔
        (∀ b' : Board m n, IsValid b' → Extends (p.relabelBy e.toFun) b' →
          b' = b.relabelBy e.toFun)) ∧
      (HasUniqueCompletion p ↔ HasUniqueCompletion (p.relabelBy e.toFun)) :=
  standardise_row p b hv he ⟨0, h0⟩

/-! ## 10. A pruning backtracking solver and its worst-case bound

`solveBlanks blanks p` fills the listed blank cells one at a time.  At each
blank it tries every symbol, drops a symbol at once if it clashes with a clue in
the same row, column or box, and recurses.  At the end it keeps a board only if
it is full and valid.

Proved below
* `solveBlanks_sound`     : every returned board is a valid completion of `p`.
* `solveBlanks_length_le` : at most `(m * n) ^ blanks.length` boards are returned.
* `solveBlanks_complete`  : if `blanks` covers every empty cell, every valid
                            completion is returned (pruning loses nothing).
* `hasUniqueCompletion_iff_solveBlanks` : so the solver settles uniqueness.
* `searchNodes_le`        : the search makes at most `(m * n + 1) ^ blanks.length` calls.
* `solveBlanks_length_le_searchNodes` : and returns at most one board per call. -/

/-- Write `v` into cell `(r, c)`. -/
def PartialBoard.set {m n : Nat} (p : PartialBoard m n) (r c v : Fin (m * n)) :
    PartialBoard m n :=
  ⟨fun r' c' => if r' = r ∧ c' = c then some v else p.given r' c'⟩

/-- Read a board off a partial board.  A blank cell gets an arbitrary symbol (its
row index); `Solved` below only accepts partial boards without blanks. -/
def PartialBoard.toBoard {m n : Nat} (p : PartialBoard m n) : Board m n :=
  ⟨fun r c => (p.given r c).getD r⟩

/-- **The pruning test.** `v` clashes with no clue in the row, the column or the
box of `(r, c)`. -/
def NoConflict {m n : Nat} (p : PartialBoard m n) (r c v : Fin (m * n)) : Prop :=
  (∀ c', p.given r c' ≠ some v) ∧
  (∀ r', p.given r' c ≠ some v) ∧
  (∀ r' c', band m n r' = band m n r → stack m n c' = stack m n c → p.given r' c' ≠ some v)

/-- The leaf test: no blank is left and the board is valid. -/
def Solved {m n : Nat} (p : PartialBoard m n) : Prop :=
  (∀ r c, p.given r c ≠ none) ∧ IsValid p.toBoard

instance {m n : Nat} (p : PartialBoard m n) (r c v : Fin (m * n)) :
    Decidable (NoConflict p r c v) := by
  unfold NoConflict; exact inferInstance

instance {m n : Nat} (p : PartialBoard m n) : Decidable (Solved p) := by
  unfold Solved IsValid; exact inferInstance

/-- The pruning backtracking solver. -/
def solveBlanks {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) : List (Board m n) :=
  match blanks with
  | [] => if Solved p then [p.toBoard] else []
  | (r, c) :: rest =>
    if p.given r c = none then
      (List.finRange (m * n)).flatMap fun v =>
        if NoConflict p r c v then solveBlanks rest (p.set r c v) else []
    else
      solveBlanks rest p

/-! ### Unfolding lemmas -/

theorem solveBlanks_nil {m n : Nat} (p : PartialBoard m n) :
    solveBlanks [] p = if Solved p then [p.toBoard] else [] := by
  rw [solveBlanks]

theorem solveBlanks_cons_blank {m n : Nat} {r c : Fin (m * n)}
    (rest : List (Fin (m * n) × Fin (m * n))) {p : PartialBoard m n}
    (h : p.given r c = none) :
    solveBlanks ((r, c) :: rest) p =
      (List.finRange (m * n)).flatMap fun v =>
        if NoConflict p r c v then solveBlanks rest (p.set r c v) else [] := by
  rw [solveBlanks, if_pos h]

theorem solveBlanks_cons_filled {m n : Nat} {r c : Fin (m * n)}
    (rest : List (Fin (m * n) × Fin (m * n))) {p : PartialBoard m n}
    (h : p.given r c ≠ none) :
    solveBlanks ((r, c) :: rest) p = solveBlanks rest p := by
  rw [solveBlanks, if_neg h]

/-! ### Soundness -/

/-- A full partial board is completed by the board read off it. -/
theorem toBoard_extends {m n : Nat} (p : PartialBoard m n) : Extends p p.toBoard := by
  intro r c v h
  show (p.given r c).getD r = v
  rw [h]; rfl

/-- Filling a blank only adds a clue, so a completion of the fuller puzzle
completes the original one. -/
theorem extends_of_set {m n : Nat} {p : PartialBoard m n} {r c v : Fin (m * n)}
    (hblank : p.given r c = none) {b : Board m n} (he : Extends (p.set r c v) b) :
    Extends p b := by
  intro r' c' w h
  apply he r' c' w
  show (if r' = r ∧ c' = c then some v else p.given r' c') = some w
  by_cases hrc : r' = r ∧ c' = c
  · rw [hrc.1, hrc.2, hblank] at h; cases h
  · rw [if_neg hrc]; exact h

theorem solveBlanks_sound {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) (b : Board m n)
    (hb : b ∈ solveBlanks blanks p) :
    IsValid b ∧ Extends p b := by
  induction blanks generalizing p with
  | nil =>
    rw [solveBlanks_nil] at hb
    by_cases hs : Solved p
    · rw [if_pos hs] at hb
      have e : b = p.toBoard := List.mem_singleton.mp hb
      rw [e]
      exact ⟨hs.2, toBoard_extends p⟩
    · rw [if_neg hs] at hb; cases hb
  | cons x rest ih =>
    obtain ⟨r, c⟩ := x
    by_cases hblank : p.given r c = none
    · rw [solveBlanks_cons_blank rest hblank] at hb
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hb
      by_cases hok : NoConflict p r c v
      · rw [if_pos hok] at hv
        obtain ⟨hvalid, hext⟩ := ih (p.set r c v) hv
        exact ⟨hvalid, extends_of_set hblank hext⟩
      · rw [if_neg hok] at hv; cases hv
    · rw [solveBlanks_cons_filled rest hblank] at hb
      exact ih p hb

/-! ### The exponential bound -/

/-- Concatenating at most `k` items for each element of `L` gives at most
`L.length * k` items. -/
theorem length_flatMap_le {α β : Type} (f : α → List β) (k : Nat)
    (h : ∀ a, (f a).length ≤ k) : ∀ L : List α, (L.flatMap f).length ≤ L.length * k := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a
    omega

theorem solveBlanks_length_le {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) :
    (solveBlanks blanks p).length ≤ (m * n) ^ blanks.length := by
  induction blanks generalizing p with
  | nil =>
    rw [solveBlanks_nil]
    by_cases hs : Solved p
    · rw [if_pos hs]; exact Nat.le_refl 1
    · rw [if_neg hs]; exact Nat.zero_le _
  | cons x rest ih =>
    obtain ⟨r, c⟩ := x
    rw [List.length_cons, Nat.pow_succ]
    by_cases hblank : p.given r c = none
    · -- one branch per symbol, each with at most `(m * n) ^ rest.length` results
      rw [solveBlanks_cons_blank rest hblank]
      have hbranch : ∀ v : Fin (m * n),
          (if NoConflict p r c v then solveBlanks rest (p.set r c v) else []).length
            ≤ (m * n) ^ rest.length := by
        intro v
        by_cases hok : NoConflict p r c v
        · rw [if_pos hok]; exact ih _
        · rw [if_neg hok]; exact Nat.zero_le _
      have h := length_flatMap_le _ _ hbranch (List.finRange (m * n))
      rw [List.length_finRange] at h
      exact Nat.le_trans h (Nat.le_of_eq (Nat.mul_comm _ _))
    · -- nothing to choose; the grid has at least one symbol because `r` exists
      rw [solveBlanks_cons_filled rest hblank]
      have hpos : 0 < m * n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
      exact Nat.le_trans (ih p) (Nat.le_mul_of_pos_right _ hpos)

/-! ### Completeness: pruning never discards a solution -/

/-- The symbol a valid completion shows in a blank cell passes the pruning test. -/
theorem noConflict_of_completion {m n : Nat} {p : PartialBoard m n} {b : Board m n}
    (hv : IsValid b) (he : Extends p b) {r c : Fin (m * n)} (hblank : p.given r c = none) :
    NoConflict p r c (b.cell r c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c' h
    have e : c' = c := hv.1 r c' c (he r c' _ h)
    rw [e, hblank] at h; cases h
  · intro r' h
    have e : r' = r := hv.2.1 c r' r (he r' c _ h)
    rw [e, hblank] at h; cases h
  · intro r' c' hb hs h
    obtain ⟨e₁, e₂⟩ := hv.2.2 r' c' r c hb hs (he r' c' _ h)
    rw [e₁, e₂, hblank] at h; cases h

/-- A completion of `p` also completes `p` with one blank filled in from it. -/
theorem extends_set_of_extends {m n : Nat} {p : PartialBoard m n} {b : Board m n}
    (he : Extends p b) (r c : Fin (m * n)) : Extends (p.set r c (b.cell r c)) b := by
  intro r' c' w h
  have h' : (if r' = r ∧ c' = c then some (b.cell r c) else p.given r' c') = some w := h
  by_cases hrc : r' = r ∧ c' = c
  · rw [if_pos hrc] at h'
    rw [hrc.1, hrc.2]; exact Option.some.inj h'
  · rw [if_neg hrc] at h'
    exact he r' c' w h'

theorem solveBlanks_complete {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) (b : Board m n)
    (hv : IsValid b) (he : Extends p b)
    (hcover : ∀ r c, p.given r c = none → (r, c) ∈ blanks) :
    b ∈ solveBlanks blanks p := by
  induction blanks generalizing p with
  | nil =>
    -- no blank is left, so the board read off `p` is `b`
    have hfull : ∀ r c, p.given r c ≠ none := fun r c h => by cases hcover r c h
    have hb : p.toBoard = b := by
      apply board_ext
      intro r c
      cases hg : p.given r c with
      | none => exact absurd hg (hfull r c)
      | some w =>
        show (p.given r c).getD r = b.cell r c
        rw [hg, he r c w hg]; rfl
    have hs : Solved p := ⟨hfull, by rw [hb]; exact hv⟩
    rw [solveBlanks_nil, if_pos hs, hb]
    exact List.mem_singleton.mpr rfl
  | cons x rest ih =>
    obtain ⟨r, c⟩ := x
    by_cases hblank : p.given r c = none
    · rw [solveBlanks_cons_blank rest hblank]
      refine List.mem_flatMap.mpr ⟨b.cell r c, List.mem_finRange _, ?_⟩
      rw [if_pos (noConflict_of_completion hv he hblank)]
      apply ih _ (extends_set_of_extends he r c)
      -- the blanks that remain are still covered
      intro r' c' h
      have h' : (if r' = r ∧ c' = c then some (b.cell r c) else p.given r' c') = none := h
      by_cases hrc : r' = r ∧ c' = c
      · rw [if_pos hrc] at h'; cases h'
      · rw [if_neg hrc] at h'
        rcases List.mem_cons.mp (hcover r' c' h') with e | hmem
        · exact absurd ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩ hrc
        · exact hmem
    · rw [solveBlanks_cons_filled rest hblank]
      apply ih p he
      intro r' c' h
      rcases List.mem_cons.mp (hcover r' c' h) with e | hmem
      · have e₁ : r' = r := congrArg Prod.fst e
        have e₂ : c' = c := congrArg Prod.snd e
        rw [e₁, e₂] at h
        exact absurd h hblank
      · exact hmem

/-- **The solver settles uniqueness.**  When `blanks` covers every empty cell, the
puzzle has a unique completion exactly when the solver's answers are all one
and the same board. -/
theorem hasUniqueCompletion_iff_solveBlanks {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n))) (p : PartialBoard m n)
    (hcover : ∀ r c, p.given r c = none → (r, c) ∈ blanks) :
    HasUniqueCompletion p ↔ ∃ b, ∀ b', b' ∈ solveBlanks blanks p ↔ b' = b := by
  constructor
  · rintro ⟨b, hv, he, hu⟩
    refine ⟨b, fun b' => ⟨fun hmem => ?_, fun e => ?_⟩⟩
    · obtain ⟨hv', he'⟩ := solveBlanks_sound blanks p b' hmem
      exact hu b' hv' he'
    · rw [e]; exact solveBlanks_complete blanks p b hv he hcover
  · rintro ⟨b, hb⟩
    obtain ⟨hv, he⟩ := solveBlanks_sound blanks p b ((hb b).mpr rfl)
    exact ⟨b, hv, he, fun b' hv' he' =>
      (hb b').mp (solveBlanks_complete blanks p b' hv' he' hcover)⟩

/-! ### Counting the work, not just the answers

`searchNodes` follows the recursion of `solveBlanks` call for call, with the same
blank test and the same pruning test, and counts the calls. -/

/-- The number of calls `solveBlanks blanks p` makes, itself included. -/
def searchNodes {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) : Nat :=
  match blanks with
  | [] => 1
  | (r, c) :: rest =>
    if p.given r c = none then
      1 + ((List.finRange (m * n)).map fun v =>
        if NoConflict p r c v then searchNodes rest (p.set r c v) else 0).sum
    else
      1 + searchNodes rest p

/-- Adding up at most `k` for each element of `L` gives at most `L.length * k`. -/
theorem sum_map_le {α : Type} (f : α → Nat) (k : Nat) (h : ∀ a, f a ≤ k) :
    ∀ L : List α, (L.map f).sum ≤ L.length * k := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h a
    omega

/-- **Worst-case work.** The search makes at most `(m * n + 1) ^ blanks.length` calls. -/
theorem searchNodes_le {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) :
    searchNodes blanks p ≤ (m * n + 1) ^ blanks.length := by
  induction blanks generalizing p with
  | nil => rw [searchNodes]; exact Nat.le_refl 1
  | cons x rest ih =>
    obtain ⟨r, c⟩ := x
    have hpos : 0 < (m * n + 1) ^ rest.length := Nat.pow_pos (Nat.succ_pos _)
    have hN : 0 < m * n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
    rw [List.length_cons, Nat.pow_succ, Nat.mul_succ]
    by_cases hblank : p.given r c = none
    · rw [searchNodes, if_pos hblank]
      have hbranch : ∀ v : Fin (m * n),
          (if NoConflict p r c v then searchNodes rest (p.set r c v) else 0)
            ≤ (m * n + 1) ^ rest.length := by
        intro v
        by_cases hok : NoConflict p r c v
        · rw [if_pos hok]; exact ih _
        · rw [if_neg hok]; exact Nat.zero_le _
      have h := sum_map_le _ _ hbranch (List.finRange (m * n))
      rw [List.length_finRange] at h
      have e := Nat.mul_comm (m * n) ((m * n + 1) ^ rest.length)
      omega
    · rw [searchNodes, if_neg hblank]
      have h1 := ih p
      have h2 : (m * n + 1) ^ rest.length ≤ (m * n + 1) ^ rest.length * (m * n) :=
        Nat.le_mul_of_pos_right _ hN
      omega

/-- Termwise comparison of two sums over the same list. -/
theorem sum_map_le_sum_map {α : Type} (f g : α → Nat) (h : ∀ a, f a ≤ g a) :
    ∀ L : List α, (L.map f).sum ≤ (L.map g).sum := by
  intro L
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have := h a
    omega

/-- Every board returned is produced by a call of its own, so the number of
answers is at most the number of calls. -/
theorem solveBlanks_length_le_searchNodes {m n : Nat}
    (blanks : List (Fin (m * n) × Fin (m * n)))
    (p : PartialBoard m n) :
    (solveBlanks blanks p).length ≤ searchNodes blanks p := by
  induction blanks generalizing p with
  | nil =>
    rw [solveBlanks_nil, searchNodes]
    by_cases hs : Solved p
    · rw [if_pos hs]; exact Nat.le_refl 1
    · rw [if_neg hs]; exact Nat.zero_le _
  | cons x rest ih =>
    obtain ⟨r, c⟩ := x
    by_cases hblank : p.given r c = none
    · rw [solveBlanks_cons_blank rest hblank, searchNodes, if_pos hblank]
      have hterm : ∀ v : Fin (m * n),
          (if NoConflict p r c v then solveBlanks rest (p.set r c v) else []).length
            ≤ (if NoConflict p r c v then searchNodes rest (p.set r c v) else 0) := by
        intro v
        by_cases hok : NoConflict p r c v
        · rw [if_pos hok, if_pos hok]; exact ih _
        · rw [if_neg hok, if_neg hok]; exact Nat.le_refl _
      exact Nat.le_trans (Nat.le_of_eq List.length_flatMap)
        (Nat.le_trans (sum_map_le_sum_map _ _ hterm (List.finRange (m * n)))
          (Nat.le_add_left _ _))
    · rw [solveBlanks_cons_filled rest hblank, searchNodes, if_neg hblank]
      exact Nat.le_trans (ih p) (Nat.le_add_left _ _)
