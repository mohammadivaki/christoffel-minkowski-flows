import ChristoffelMinkowski.PaperResult

/-!
Run with `lake env lean VerifyStrict.lean`. This file imports only the
proof of Theorem 1.1. It excludes the modules containing the entropy
minimization, elliptic homotopy, weak limit and constant rank argument.
The two proofs share the elementary geometry of the support functions,
the Newton identities and the convergence of ordered radii.
-/

open Lean ChristoffelMinkowski

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for m in env.header.moduleNames do
    unless (`ChristoffelMinkowski).isPrefixOf m do continue
    count := count + 1
    if m.toString.startsWith "ChristoffelMinkowski.GuanMa"
        || [`ChristoffelMinkowski.WeakCase, `ChristoffelMinkowski.WeakCompactness,
            `ChristoffelMinkowski.Homotopy, `ChristoffelMinkowski.Approximation,
            `ChristoffelMinkowski.WeakLimit, `ChristoffelMinkowski.SolutionLimit,
            `ChristoffelMinkowski.LimitReductions, `ChristoffelMinkowski.InterpolatedBody,
            `ChristoffelMinkowski.EntropyExistence, `ChristoffelMinkowski.EntropyContinuity,
            `ChristoffelMinkowski.LemmaSeven, `ChristoffelMinkowski.FullHomotopy,
            `ChristoffelMinkowski.Theorem, `ChristoffelMinkowski.Statements].contains m
        || (`ChristoffelMinkowski.Supplement).isPrefixOf m then
      throwError "Unexpected module {m} in Theorem 1.1"
  for d in [`ChristoffelMinkowski.GuanMa.constant_rank,
      `ChristoffelMinkowski.WeakLimit.solve_limit_family,
      `ChristoffelMinkowski.WeakLimit.solve_limit,
      `ChristoffelMinkowski.Homotopy.lemma_7_1_of_minimizer,
      `ChristoffelMinkowski.Approximation.lemma_7_1,
      `ChristoffelMinkowski.Approximation.corollary_1_2,
      `ChristoffelMinkowski.Spherical.corollary_1_2,
      `ChristoffelMinkowski.Paper.corollary_1_2] do
    if env.contains d then throwError "Unexpected declaration {d} in Theorem 1.1"
  for ax in (← collectAxioms ``Paper.theorem_1_1_normalized) do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in Theorem 1.1"
  logInfo m!"Checked {count} project modules for Theorem 1.1 without the weak case or constant rank theorem."

#print axioms Paper.theorem_1_1_normalized
#print axioms Paper.Flow.volume_constant
