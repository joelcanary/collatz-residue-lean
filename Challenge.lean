/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib

/-!
# A bound for the residue in the `3x + 1` problem

For a positive integer `N` whose Collatz orbit reaches `1`, let `O(N)` and `E(N)` be the numbers of odd
and of even terms before the first `1`. E. Roosendaal's *residue* is `Res(N) = 2 ^ E(N) / (3 ^ O(N) * N)`.
He conjectures `Res(N) ≤ Res(993) = 1.2531...` (strong) and that `Res` is bounded (weak).
Y. Luo (arXiv:2506.23070) states the weak conjecture as `Res(N) < 2` and gives a proof for `O(N) ≤ 512`.
Neither conjecture is proved here, and nothing here says that an orbit reaches `1` beyond the finite part.
-/

@[expose] public section

namespace CollatzResidue

/-- The Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The orbit of `N` reaches `1`. -/
def Reaches (N : ℕ) : Prop := ∃ d, T^[d] N = 1

/-- The number of steps before the first `1` (and `0` if the orbit never reaches `1`). -/
noncomputable def delay (N : ℕ) : ℕ := sInf {d | T^[d] N = 1}

/-- The number of odd terms of the orbit before its first `1`. -/
noncomputable def odds (N : ℕ) : ℕ := ((Finset.range (delay N)).filter fun i => T^[i] N % 2 = 1).card

/-- The number of even terms of the orbit before its first `1`. -/
noncomputable def evens (N : ℕ) : ℕ := ((Finset.range (delay N)).filter fun i => T^[i] N % 2 = 0).card

/-- The number of odd terms `≥ M` of the orbit before its first `1`. -/
noncomputable def oddsFrom (M N : ℕ) : ℕ :=
  ((Finset.range (delay N)).filter fun i => T^[i] N % 2 = 1 ∧ M ≤ T^[i] N).card

/-- Roosendaal's residue, `2 ^ E(N) / (3 ^ O(N) * N)`. -/
noncomputable def Res (N : ℕ) : ℝ := 2 ^ evens N / (3 ^ odds N * N)

/-- **The finite part.** Every `N < 65536` reaches `1`, and its residue is at most that of `993`. -/
theorem residue_le_993 (N : ℕ) (hN : 1 ≤ N) (h : N < 65536) : Reaches N ∧ Res N ≤ Res 993 := by
  sorry

/-- **From a bound below `M` to a bound for every `N`.** -/
theorem residue_le_of_bound (M : ℕ) (hM : 3 ≤ M) (R : ℝ)
    (hR : ∀ m, 1 ≤ m → m < M → Reaches m → Res m ≤ R) (N : ℕ) (hN : 1 ≤ N) (h : Reaches N) :
    Res N ≤ R * Real.exp (1 / ((M : ℝ) - 1)) *
      (1 + 3 * oddsFrom M N / ((M : ℝ) - 1)) ^ (1 / 9 : ℝ) := by
  sorry

/-- **An explicit bound for every `N` whose orbit reaches `1`.** The count may be restricted to the odd
terms `≥ 65536`. -/
theorem residue_le (N : ℕ) (hN : 1 ≤ N) (h : Reaches N) :
    Res N ≤ Res 993 * Real.exp (1 / 65535) * (1 + oddsFrom 65536 N / 21845) ^ (1 / 9 : ℝ) := by
  sorry

/-- **The weak residue conjecture holds when the orbit has at most `1445000` odd terms.** -/
theorem residue_lt_two (N : ℕ) (hN : 1 ≤ N) (h : Reaches N) (hO : odds N ≤ 1445000) :
    1 ≤ Res N ∧ Res N < 2 := by
  sorry

/-- **The same fact in integers.** The number of halvings is determined by `N` and by the number of
odd terms: `2 ^ E` is the first power of two that is not below `3 ^ O * N`. -/
theorem two_pow_evens_bounds (N : ℕ) (hN : 1 ≤ N) (h : Reaches N) (hO : odds N ≤ 1445000) :
    3 ^ odds N * N ≤ 2 ^ evens N ∧ 2 ^ evens N < 2 * (3 ^ odds N * N) := by
  sorry

end CollatzResidue
