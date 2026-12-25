/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import CollatzResidue.Check

@[expose] public section

namespace CollatzResidue

theorem c64 : chunk 16384 256 = true := by decide +kernel
theorem c65 : chunk 16640 256 = true := by decide +kernel
theorem c66 : chunk 16896 256 = true := by decide +kernel
theorem c67 : chunk 17152 256 = true := by decide +kernel
theorem c68 : chunk 17408 256 = true := by decide +kernel
theorem c69 : chunk 17664 256 = true := by decide +kernel
theorem c70 : chunk 17920 256 = true := by decide +kernel
theorem c71 : chunk 18176 256 = true := by decide +kernel
theorem c72 : chunk 18432 256 = true := by decide +kernel
theorem c73 : chunk 18688 256 = true := by decide +kernel
theorem c74 : chunk 18944 256 = true := by decide +kernel
theorem c75 : chunk 19200 256 = true := by decide +kernel
theorem c76 : chunk 19456 256 = true := by decide +kernel
theorem c77 : chunk 19712 256 = true := by decide +kernel
theorem c78 : chunk 19968 256 = true := by decide +kernel
theorem c79 : chunk 20224 256 = true := by decide +kernel

end CollatzResidue
