module
import Padovan
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let claims := #[``Padovan.recurrence, ``Padovan.Prime23.branch_congr,
    ``Padovan.Prime23.tower_bijective, ``Padovan.Prime23.same_digits, ``Padovan.Prime23.root_digits,
    ``Padovan.LocalHeight.two_height, ``Padovan.Phase.certificate, ``Padovan.Phase.separation,
    ``Padovan.Binet.phase_model, ``Padovan.window_iff, ``Padovan.positive_table,
    ``Padovan.full_table, ``Padovan.two_nonunit_factorials]
  for decl in claims do
    let deps ← collectAxioms decl
    for dep in deps do
      unless allowed.contains dep do
        throwError "{decl}: unexpected axiom {dep}"
    logInfo m!"{decl}: {deps}"

#check Padovan.positive_table
#check Padovan.full_table
#print Padovan.Bravo36
