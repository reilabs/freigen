import Lake

open Lake DSL

package freiwire where
  -- Mathlib is built for the module system; until these files adopt `module`, silence the
  -- per-import warnings (Lake replays them along every import path, producing gigabytes of log).
  allowNonModules := true

require freigen from ".."
require "leanprover-community" / "mathlib" @ git "v4.37.0-rc2"

@[default_target]
lean_lib Freiwire where
  roots := #[]
  globs := #[.submodules `Freiwire]

lean_exe sha256_fast_witgen_bench where
  root := `BenchSha256FastWitgen
