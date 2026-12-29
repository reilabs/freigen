import Lake

open Lake DSL

package freigen
require "leanprover-community" / "Qq" @ git "7a1919c71246628c549c802b971212a21af77eb3"

@[default_target]
lean_lib Freigen where
  -- Include every `Freigen.*` module, even when the umbrella does not import it.
  globs := #[.andSubmodules `Freigen]

@[default_target]
lean_exe freigen where
  root := `Main
