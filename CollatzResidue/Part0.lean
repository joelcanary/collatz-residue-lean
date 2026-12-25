/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import CollatzResidue.Check

@[expose] public section

namespace CollatzResidue

theorem c0 : chunk 0 256 = true := by decide +kernel
theorem c1 : chunk 256 256 = true := by decide +kernel
theorem c2 : chunk 512 256 = true := by decide +kernel
theorem c3 : chunk 768 256 = true := by decide +kernel
theorem c4 : chunk 1024 256 = true := by decide +kernel
theorem c5 : chunk 1280 256 = true := by decide +kernel
theorem c6 : chunk 1536 256 = true := by decide +kernel
theorem c7 : chunk 1792 256 = true := by decide +kernel
theorem c8 : chunk 2048 256 = true := by decide +kernel
theorem c9 : chunk 2304 256 = true := by decide +kernel
theorem c10 : chunk 2560 256 = true := by decide +kernel
theorem c11 : chunk 2816 256 = true := by decide +kernel
theorem c12 : chunk 3072 256 = true := by decide +kernel
theorem c13 : chunk 3328 256 = true := by decide +kernel
theorem c14 : chunk 3584 256 = true := by decide +kernel
theorem c15 : chunk 3840 256 = true := by decide +kernel

end CollatzResidue
