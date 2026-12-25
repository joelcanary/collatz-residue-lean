/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import CollatzResidue

/-! # The statements of `Challenge.lean`, proved -/

public section

namespace CollatzResidue

/-- **The finite part.** Every `N < 65536` reaches `1`, and its residue is at most that of `993`. -/
theorem residue_le_993 (N : ℕ) (hN : 1 ≤ N) (h : N < 65536) : Reaches N ∧ Res N ≤ Res 993 :=
  res_le_993 N hN h

/-- **From a bound below `M` to a bound for every `N`.** -/
theorem residue_le_of_bound (M : ℕ) (hM : 3 ≤ M) (R : ℝ)
    (hR : ∀ m, 1 ≤ m → m < M → Reaches m → Res m ≤ R) (N : ℕ) (hN : 1 ≤ N) (h : Reaches N) :
    Res N ≤ R * Real.exp (1 / ((M : ℝ) - 1)) *
      (1 + 3 * oddsFrom M N / ((M : ℝ) - 1)) ^ (1 / 9 : ℝ) :=
  res_le_of_bound hM hR hN h

/-- **An explicit bound for every `N` whose orbit reaches `1`.** The count may be restricted to the odd
terms `≥ 65536`. -/
theorem residue_le (N : ℕ) (hN : 1 ≤ N) (h : Reaches N) :
    Res N ≤ Res 993 * Real.exp (1 / 65535) * (1 + oddsFrom 65536 N / 21845) ^ (1 / 9 : ℝ) :=
  res_le hN h

/-- **The weak residue conjecture holds when the orbit has at most `1445000` odd terms.** -/
theorem residue_lt_two (N : ℕ) (hN : 1 ≤ N) (h : Reaches N) (hO : odds N ≤ 1445000) :
    1 ≤ Res N ∧ Res N < 2 :=
  ⟨one_le_res hN h, res_lt_two hN h hO⟩

/-- **The same fact in integers.** The number of halvings is determined by `N` and by the number of
odd terms: `2 ^ E` is the first power of two that is not below `3 ^ O * N`. -/
theorem two_pow_evens_bounds (N : ℕ) (hN : 1 ≤ N) (h : Reaches N) (hO : odds N ≤ 1445000) :
    3 ^ odds N * N ≤ 2 ^ evens N ∧ 2 ^ evens N < 2 * (3 ^ odds N * N) :=
  two_pow_evens hN h hO

end CollatzResidue
