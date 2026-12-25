/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module


@[expose] public section

/-! The finite computation. `go` follows the orbit of an odd number with the shortcut map, keeping
`u = 2 ^ E * (3 ^ 32 * 993)` and `w = 3 ^ O * (m * 2 ^ 61)`, and compares them when it meets `1`. -/

namespace CollatzResidue

def go : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, x, u, w =>
    bif Nat.beq x 1 then Nat.ble u w
    else bif Nat.beq (x % 2) 0 then go f (x / 2) (u * 2) w
    else go f ((3 * x + 1) / 2) (u * 2) (w * 3)

/-- The odd numbers `2 * (lo + i) + 1` with `i < n`. -/
def chunk (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => go 400 (2 * (lo + n) + 1) (3 ^ 32 * 993) ((2 * (lo + n) + 1) * 2 ^ 61) && chunk lo n

theorem go_of_chunk {lo n i : Nat} (h : chunk lo n = true) (hi : i < n) :
    go 400 (2 * (lo + i) + 1) (3 ^ 32 * 993) ((2 * (lo + i) + 1) * 2 ^ 61) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chunk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact ih h.2 h1
    · subst h1; exact h.1

end CollatzResidue
