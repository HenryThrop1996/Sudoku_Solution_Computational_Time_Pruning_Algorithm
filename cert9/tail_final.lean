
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
