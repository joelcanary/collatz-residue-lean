/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import CollatzResidue.Check

@[expose] public section

namespace CollatzResidue

theorem c16 : chunk 4096 256 = true := by decide +kernel
theorem c17 : chunk 4352 256 = true := by decide +kernel
theorem c18 : chunk 4608 256 = true := by decide +kernel
theorem c19 : chunk 4864 256 = true := by decide +kernel
theorem c20 : chunk 5120 256 = true := by decide +kernel
theorem c21 : chunk 5376 256 = true := by decide +kernel
theorem c22 : chunk 5632 256 = true := by decide +kernel
theorem c23 : chunk 5888 256 = true := by decide +kernel
theorem c24 : chunk 6144 256 = true := by decide +kernel
theorem c25 : chunk 6400 256 = true := by decide +kernel
theorem c26 : chunk 6656 256 = true := by decide +kernel
theorem c27 : chunk 6912 256 = true := by decide +kernel
theorem c28 : chunk 7168 256 = true := by decide +kernel
theorem c29 : chunk 7424 256 = true := by decide +kernel
theorem c30 : chunk 7680 256 = true := by decide +kernel
theorem c31 : chunk 7936 256 = true := by decide +kernel

end CollatzResidue
