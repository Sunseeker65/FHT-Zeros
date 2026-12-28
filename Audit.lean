import Lean.Elab.Command
import FHTZeros

/-!
Audit after the build. Every constant of every module of this library is examined: which axioms
does it use? Allowed are the three standard axioms of Lean. A gap in a proof shows up as `sorryAx`,
`native_decide` as an axiom of its own; both make the run fail.
-/

open Lean in
run_cmd do
  let env ← _root_.Lean.MonadEnv.getEnv
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`FHTZeros).isPrefixOf m then
      let mut here : Nat := 0
      for n in d.constNames do
        constants := constants + 1
        if let some (.thmInfo _) := env.find? n then
          unless n.isInternalDetail do
            here := here + 1
        for x in ← _root_.Lean.collectAxioms n do
          unless ([`propext, `Classical.choice, `Quot.sound] : List Name).contains x do
            bad := bad.push (n, x)
      theorems := theorems + here
      logInfo m!"AUDIT {m}: {here} theorems"
  if theorems == 0 || !bad.isEmpty then
    throwError m!"AUDIT FAILED: {theorems} theorems, not allowed: {bad.toList.take 50}"
  logInfo m!"AUDIT PASS: {theorems} theorems, {constants} constants, only the three standard axioms"

/-! The two aims, with their statements from `FHTZeros/Definitions.lean`. -/
example : FHTZeros.AimFive := FHTZeros.aim_five
example : FHTZeros.AimSeven := FHTZeros.aim_seven
