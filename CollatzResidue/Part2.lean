/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import CollatzResidue.Check

@[expose] public section

namespace CollatzResidue

theorem c32 : chunk 8192 256 = true := by decide +kernel
theorem c33 : chunk 8448 256 = true := by decide +kernel
theorem c34 : chunk 8704 256 = true := by decide +kernel
theorem c35 : chunk 8960 256 = true := by decide +kernel
theorem c36 : chunk 9216 256 = true := by decide +kernel
theorem c37 : chunk 9472 256 = true := by decide +kernel
theorem c38 : chunk 9728 256 = true := by decide +kernel
theorem c39 : chunk 9984 256 = true := by decide +kernel
theorem c40 : chunk 10240 256 = true := by decide +kernel
theorem c41 : chunk 10496 256 = true := by decide +kernel
theorem c42 : chunk 10752 256 = true := by decide +kernel
theorem c43 : chunk 11008 256 = true := by decide +kernel
theorem c44 : chunk 11264 256 = true := by decide +kernel
theorem c45 : chunk 11520 256 = true := by decide +kernel
theorem c46 : chunk 11776 256 = true := by decide +kernel
theorem c47 : chunk 12032 256 = true := by decide +kernel

end CollatzResidue
