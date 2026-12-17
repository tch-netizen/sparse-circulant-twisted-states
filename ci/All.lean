import Lean
import Twist

open Lean

-- Read every logical constant, including anonymous instances, private lemmas
-- and auxiliary declarations. Fail inside Lean, independent of pretty-printing.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Twist).isPrefixOf mod then
      IO.println s!"MODULE {mod}"
      for info in data.constants do
        let decl := info.name
        -- Discard only internal unsafe compiler products, never a safe proof.
        if info.isUnsafe && decl.isInternal then continue
        if info.isUnsafe then throwError "unsafe declaration {decl}"
        let axs ← collectAxioms decl
        IO.println s!"CHECK {decl}: {axs}"
        for ax in axs do
          unless allowed.contains ax do
            throwError "unexpected axiom {ax} in {decl}"
        count := count + 1
  if count == 0 then throwError "no Twist declarations found"
  IO.println s!"CHECKED {count} constants"

