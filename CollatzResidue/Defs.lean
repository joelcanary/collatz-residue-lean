/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib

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

end CollatzResidue
