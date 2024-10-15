import Lake
open Lake DSL

package "LeanLambda" where
  -- add package configuration options here

lean_lib «LeanLambda» where
  -- add library configuration options here

@[default_target]
lean_exe "leanlambda" where
  root := `Main
