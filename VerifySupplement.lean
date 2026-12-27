import ChristoffelMinkowski.Supplement

open Lean ChristoffelMinkowski

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    unless ci.isTheorem do continue
    let some m := env.getModuleFor? n | continue
    unless (`ChristoffelMinkowski.Supplement).isPrefixOf m do continue
    for ax in (← collectAxioms n) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    count := count + 1
  unless count > 0 do throwError "No theorems found"
  logInfo m!"Checked {count} supplementary theorem declarations including auxiliary lemmas."

#print axioms Nonnecessity.guan_ma_not_necessary
#print axioms StationaryEmbedding.stationary_embedding_example
#print axioms StationaryEmbedding.no_unscaled_gauss_limit
#print axioms StationaryEmbedding.unscaled_statement_false
