import Lake

open Lake DSL

package freiwire

require freigen from ".."
require "leanprover-community" / "mathlib"

@[default_target]
lean_lib Freiwire where
  roots := #[]
  globs := #[.submodules `Freiwire]

lean_exe sha256_fast_witgen_bench where
  root := `BenchSha256FastWitgen
