/-!
# Pigeonhole without splitting on every symbol

Self-contained Lean 4 (core only, no imports).

`SudokuNonUnique.lean` proves its two counting facts, `two_missing` and
`surj_of_inj` (via `count_le_one_of_inj`), by a `by_cases` on every symbol of
the alphabet.  That is `2 ^ n` goals and `n * (n - 1) / 2` hand-written
alternatives for an alphabet of `n` symbols.

This file proves the same facts once, for any type, from a single list lemma.
The alphabet enters only through a `Listing`: a duplicate-free list that
contains every element.  Moving from 6 symbols to 9 (or 16, or 25) then costs
one new `Listing` and nothing else.

Contents
* `length_le_of_nodup_of_subset` : the pigeonhole principle for lists
* `Listing`                      : a finite alphabet, presented as a list
* `Listing.two_missing`          : a list two short of the alphabet misses two symbols
* `Listing.surj_of_inj`          : an injective self-map of the alphabet is onto
* §4 : drop-in replacements for the 6-symbol lemmas, with identical statements
* §5 : the 9-symbol instance
-/

/-! ## 1. Pigeonhole for lists -/

/-- **Pigeonhole.** A duplicate-free list all of whose members lie in `l` is no
longer than `l`.  Induction on the duplicate-free list: remove its head from
`l` and recurse.  The alphabet is never inspected. -/
theorem length_le_of_nodup_of_subset {α : Type} [DecidableEq α] :
    ∀ (u l : List α), u.Nodup → (∀ a, a ∈ u → a ∈ l) → u.length ≤ l.length
  | [], _, _, _ => Nat.zero_le _
  | a :: u, l, hnd, hsub => by
    obtain ⟨ha, hu⟩ := List.nodup_cons.mp hnd
    have hal : a ∈ l := hsub a List.mem_cons_self
    -- every member of the tail is in `l` and is not `a`, so it survives the erasure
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

/-! ## 2. A finite alphabet, presented as a list -/

/-- A duplicate-free list containing every element of `α`. -/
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

/-! ## 3. The two counting facts, for every alphabet at once -/

/-- **Replaces `two_missing`.** A list at least two shorter than the alphabet
misses two distinct symbols.  Find one missing symbol, add it to the list, and
find another. -/
theorem two_missing (E : Listing α) (l : List α) (h : l.length + 2 ≤ E.elems.length) :
    ∃ a b : α, a ≠ b ∧ a ∉ l ∧ b ∉ l := by
  obtain ⟨a, ha⟩ := E.exists_not_mem l (by omega)
  obtain ⟨b, hb⟩ := E.exists_not_mem (a :: l) (by rw [List.length_cons]; omega)
  refine ⟨a, b, ?_, ha, ?_⟩
  · intro e
    exact hb (e ▸ List.mem_cons_self)
  · intro hbl
    exact hb (List.mem_cons_of_mem a hbl)

/-- **Replaces `count_le_one_of_inj` and `surj_of_inj`.** An injective map from
the alphabet to itself hits every symbol.  If it missed `a`, then `a` followed
by the image of the alphabet would be a duplicate-free list one longer than the
alphabet. -/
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

/-! ## 4. Six symbols: drop-in replacements

`Sym` and `allSyms` are copied from the specification.  The two theorems below
have exactly the statements of `two_missing` and `surj_of_inj` in
`SudokuNonUnique.lean`, so they can replace them there without touching anything
downstream; `count_sum` and `count_le_one_of_inj` are then no longer needed. -/

inductive Sym where
  | s0 | s1 | s2 | s3 | s4 | s5
  deriving DecidableEq, Repr

def allSyms : List Sym := [.s0, .s1, .s2, .s3, .s4, .s5]

theorem mem_allSyms (x : Sym) : x ∈ allSyms := by
  cases x <;> simp [allSyms]

/-- The only facts about the alphabet the counting needs. -/
def symListing : Listing Sym :=
  ⟨allSyms, by simp [allSyms], mem_allSyms⟩

theorem two_missing (l : List Sym) (h : l.length ≤ 4) :
    ∃ a b : Sym, a ≠ b ∧ a ∉ l ∧ b ∉ l :=
  symListing.two_missing l (Nat.add_le_add_right h 2)

theorem surj_of_inj (f : Sym → Sym) (hf : ∀ x y, f x = f y → x = y) (a : Sym) :
    ∃ c, f c = a :=
  symListing.surj_of_inj f hf a

/-! ## 5. Nine symbols: the same three lines -/

inductive Sym9 where
  | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8
  deriving DecidableEq, Repr

def allSyms9 : List Sym9 := [.t0, .t1, .t2, .t3, .t4, .t5, .t6, .t7, .t8]

theorem mem_allSyms9 (x : Sym9) : x ∈ allSyms9 := by
  cases x <;> simp [allSyms9]

def sym9Listing : Listing Sym9 :=
  ⟨allSyms9, by simp [allSyms9], mem_allSyms9⟩

/-- With nine symbols the clue bound becomes seven. -/
theorem two_missing9 (l : List Sym9) (h : l.length ≤ 7) :
    ∃ a b : Sym9, a ≠ b ∧ a ∉ l ∧ b ∉ l :=
  sym9Listing.two_missing l (Nat.add_le_add_right h 2)

theorem surj_of_inj9 (f : Sym9 → Sym9) (hf : ∀ x y, f x = f y → x = y) (a : Sym9) :
    ∃ c, f c = a :=
  sym9Listing.surj_of_inj f hf a
