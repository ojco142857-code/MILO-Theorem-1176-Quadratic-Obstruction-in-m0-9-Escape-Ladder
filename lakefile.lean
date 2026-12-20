import Lake
open Lake DSL

package «Teorema1176ObstruccionM0Nueve» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1176ObstruccionM0Nueve» where
  roots := #[`Teorema1176ObstruccionM0Nueve, `Teorema1176ObstruccionM0NueveVerificado]
