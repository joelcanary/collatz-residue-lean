/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import CollatzResidue.Check

@[expose] public section

namespace CollatzResidue

theorem c80 : chunk 20480 256 = true := by decide +kernel
theorem c81 : chunk 20736 256 = true := by decide +kernel
theorem c82 : chunk 20992 256 = true := by decide +kernel
theorem c83 : chunk 21248 256 = true := by decide +kernel
theorem c84 : chunk 21504 256 = true := by decide +kernel
theorem c85 : chunk 21760 256 = true := by decide +kernel
theorem c86 : chunk 22016 256 = true := by decide +kernel
theorem c87 : chunk 22272 256 = true := by decide +kernel
theorem c88 : chunk 22528 256 = true := by decide +kernel
theorem c89 : chunk 22784 256 = true := by decide +kernel
theorem c90 : chunk 23040 256 = true := by decide +kernel
theorem c91 : chunk 23296 256 = true := by decide +kernel
theorem c92 : chunk 23552 256 = true := by decide +kernel
theorem c93 : chunk 23808 256 = true := by decide +kernel
theorem c94 : chunk 24064 256 = true := by decide +kernel
theorem c95 : chunk 24320 256 = true := by decide +kernel

end CollatzResidue
