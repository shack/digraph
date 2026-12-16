import Lake
open System Lake DSL

package DiGraph

@[default_target]
lean_lib DiGraph where
  -- Compile the modules to native code and load them into the editor/`#eval`, so that the
  -- `@[extern]` functions (inline C, which the interpreter cannot run) also work interactively.
  precompileModules := true

/-- Examples and tests. `lake test` builds this library; its `#guard`s are checked during the
build, so a failing test is a build error. -/
@[test_driver]
lean_lib DiGraphTest

/-- BFS/DFS benchmark against plain C; run with `bench/run.sh`. -/
lean_exe bench where
  srcDir := "bench"
  root := `Bench
