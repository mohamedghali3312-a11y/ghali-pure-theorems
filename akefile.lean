import Lake
open Lake DSL

package «ghali-pure-theorems» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «Theorems» where
