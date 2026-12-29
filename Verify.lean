import ChristoffelMinkowski

/-!
Run with `lake env lean Verify.lean`. The axiom test concerns Lean declarations.
The geometric and analytic assumptions of each statement are parameters,
which must be inspected in its type. The dependency test follows the compiled
declarations and checks key steps in the two proofs.
-/

open Lean

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleFor? n with
  | none => false
  | some m => (`ChristoffelMinkowski).isPrefixOf m

private partial def dependencies (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  if !inProject env n then return seen.insert n
  let some decl := env.find? n | return seen
  let mut result := seen.insert n
  for d in decl.getUsedConstantsAsSet do
    result := dependencies env d result
  return result

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "ChristoffelMinkowski.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `ChristoffelMinkowski
  for path in (← System.FilePath.walkDir "ChristoffelMinkowski") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      unless (`ChristoffelMinkowski.Supplement).isPrefixOf stem.toName do
        modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`ChristoffelMinkowski).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    if (`ChristoffelMinkowski.Supplement).isPrefixOf m then
      throwError "Unexpected import in the proof of the paper {m}"
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

open ChristoffelMinkowski

run_cmd do
  let env ← getEnv
  let common := [``Embedding.flowAt_of_embedding, ``Spherical.NewtonTensor.symmetricVariation,
    ``Spherical.injOn_of_centroid, ``lemma_4_1, ``Andrews.rate_formula,
    ``Andrews.generalized_holder, ``TranslatedFlow.mixed_constant,
    ``stationary_scale, ``tendsto_stationary_of_unique, ``Spherical.CompactFlow.limit]
  let convergence := [``Spherical.GlobalFlow.centered_image, ``Spherical.CompactFlow.gauss_limit,
    ``Spherical.CompactFlow.smooth_limit, ``Compactness.continuous_derivatives,
    ``Compactness.smooth_subseq]
  let approximation := [``Approximation.isSupport_interpolate_root,
    ``Approximation.lemma_7_1, ``Homotopy.lemma_7_1_of_minimizer,
    ``Homotopy.moment_eq_zero_of_isLocalMin, ``Approximation.tendsto_hausdorff,
    ``Approximation.endpoint, ``Homotopy.smooth_convergence, ``WeakLimit.solve_limit_family,
    ``WeakLimit.FamilyEstimates.precompact, ``Compactness.sphere_subseq,
    ``WeakLimit.frame_limit, ``WeakLimit.SmoothLimit.radius_uniform,
    ``GuanMa.admissible, ``GuanMa.constant_rank, ``GuanMa.full_rank_smooth,
    ``GuanMa.least_radius_test, ``GuanMa.strict_of_test, ``GuanMa.positive_point, ``GuanMa.rank_step,
    ``GuanMa.Barrier.contact_pos, ``GuanMa.Barrier.incompatible,
    ``GuanMa.Parallel.commutator, ``GuanMa.Parallel.variation, ``GuanMa.Parallel.root_test,
    ``GuanMa.error_bound, ``GuanMa.inverse_test, ``GuanMa.speed_concave, ``GuanMa.Inverse.second_inv,
    ``GuanMa.trace_estimate, ``GuanMa.second_order, ``GuanMa.data_bounds,
    ``Spherical.ProductSupport.estimates, ``Spherical.ProductSupport.uniform,
    ``Spherical.ProductSupport.uniform_of_data_bounds,
    ``Spherical.ProductSupport.stationary_equation, ``Spherical.ProductSupport.density_hessian,
    ``Spherical.ProductSupport.matrices_strict, ``Spherical.Cone.first, ``Spherical.Cone.second,
    ``Spherical.Hessian.stationary, ``Spherical.Hessian.ellipticity,
    ``Spherical.Hessian.linearization, ``Spherical.Hessian.concave,
    `TauCeti.PDE.evansKrylov_positiveTime_regularity, `TauCeti.PDE.concaveOn_rpow_elemSymmMatrix,
    `TauCeti.PDE.exists_uniform_ellipticity_newtonTensor_on_compact,
    ``Spherical.minkowski_identity_of_support, ``Spherical.pk_derivative_one]
  let powers := [``Parabolic.Harnack.maximum_lp, ``Parabolic.Harnack.weighted_maximum,
    ``Parabolic.Harnack.radius_for, ``Parabolic.Harnack.center_le_power,
    ``Parabolic.Subsolution.compare_powers]
  let localFlow := powers ++ [``Spherical.InitialEmbedding.start, ``Spherical.continuation,
    ``Continuation.exists_unique_on_nonnegative, ``Continuation.proposition_6_3,
    ``Continuation.global_of_restart, ``Continuation.union_solution, ``Continuation.restart,
    ``Continuation.final_interval, ``Spherical.finite_pinching, ``Pinching.preserve_pinching,
    ``Pinching.Frame.reaction_pos, ``Spherical.anisotropy_bounds, ``Spherical.finite_size,
    ``Spherical.FiniteSupports.integrals, ``Spherical.centroidInclusion,
    ``Spherical.width_comparison, ``Spherical.curve_width_comparison,
    ``Spherical.mixed_outer, ``multiplier_uniform_bounds,
    ``Continuation.Geometry.interior_center, ``Continuation.Geometry.upper_bound,
    ``Continuation.Geometry.curvature_bounds, ``Curvature.lemma_5_1, ``Curvature.speed_upper,
    ``Curvature.quotient_from_evolution, ``Curvature.reciprocal_from_evolution,
    ``Continuation.Estimates.lemma_6_1, ``Continuation.Estimates.lemma_6_2,
    ``Continuation.Estimates.bootstrap, ``Continuation.local_harnack, ``LowerSpeed.lemma_6_4,
    ``Parabolic.local_estimates, ``Parabolic.graph_estimates, ``Parabolic.spatial_operator,
    ``Parabolic.both_weights, ``Parabolic.pointwise_weight, ``Parabolic.operator_multiple,
    ``Parabolic.sphere_estimates, ``Parabolic.Harnack.maximum_on_interval,
    ``Parabolic.Harnack.angular, ``Parabolic.Harnack.sphere,
    ``Parabolic.Harnack.propagate, ``Parabolic.chain_sphere, ``Parabolic.Angular.moment_eq,
    ``Parabolic.shell_integral,
    ``Continuation.lemma_6_5, ``Continuation.angular_of_solution, ``Continuation.interior_jets]
  let geometry := [``Spherical.Space.model, ``Spherical.Space.derivative,
    ``Spherical.Newton.density_derivative, ``Spherical.Newton.stokes,
    ``Spherical.Newton.Stokes.guanMa, ``Spherical.AFJ.of_area,
    ``Introduction.areaMeasure_eq_withDensity, ``Introduction.solution_translate,
    ``Introduction.energy_minimum, ``Introduction.minimum_1_5, ``Introduction.ratio_eq,
    ``Spherical.support_path_of_finite, ``Spherical.range_eq_frontier,
    ``Spherical.SupportPath.Represents.compact_range_of_pinched,
    ``Spherical.SupportSpace.compact_of_bounds, ``Spherical.SupportSpace.Bounds.limit_support,
    ``Spherical.continuousAt_centroid, ``Spherical.SupportPath.converges]
  let differential := [
    ``Spherical.smooth_normal_parameters, ``Spherical.smooth_left_inverse,
    ``Spherical.gauss_immersed, ``Spherical.immersed_inverse, ``Spherical.normal_parameters, ``Spherical.SpatialData.point,
    ``Spherical.anisotropy_constants, ``Continuation.Estimates.speed_pos,
    ``Continuation.SolvesAt.eq_of_position, ``Continuation.ShortEmbeddingUniqueness.unique,
    ``Continuation.SolvesAt.strictConvex, ``Continuation.SolvesAt.normal_motion,
    ``Spherical.FiniteFrames.maximum, ``Pinching.tensor_maximum,
    ``Pinching.first_null_test, ``Evolution.tensorMaximumPrinciple,
    ``Evolution.Normal.weingarten, ``Evolution.Normal.curvature,
    ``Evolution.Normal.support, ``Evolution.Normal.variation, ``Evolution.Normal.at_contact,
    ``Evolution.SpeedDerivatives.hessian, ``Spherical.Space.finiteSupports,
    ``Spherical.Space.lift_path, ``Continuation.SolvesAt.interior,
    ``Continuation.IntegralCoordinates.variations, ``Continuation.IntegralCoordinates.transform,
    ``Continuation.IntegralCoordinates.radial_time, ``Continuation.IntegralCoordinates.mass_lower,
    ``Continuation.Planes.agrees, ``Continuation.Planes.bellman,
    ``Continuation.mu_holder, ``Spherical.smooth_solution, ``WeakLimit.Support.gauss_embedding]
  let frames := [``Spherical.principal_charts, ``Spherical.PrincipalFields.Charts.spatial,
    ``Spherical.temporal_basis, ``Spherical.distance_tube, ``Spherical.Signed.eigenframe,
    ``Spherical.Signed.nondegenerate, ``Spherical.UnitGradient.parallel_exists,
    ``Pinching.andrews_inequality, ``Pinching.curvature_concave, ``Pinching.curvature_inverse_concave]
  let uniqueness := [``Spherical.short_embedding_uniqueness, ``Continuation.SolvesAt.smooth_support,
    ``Spherical.SmoothMaximum.smooth, ``Continuation.position_eq_of_support,
    ``Spherical.Space.common_interval, ``MultiplierFamily.parameter_bounds,
    ``Spherical.Space.radius_near, ``Spherical.Space.lift_roots, ``Spherical.Space.contDiff_P]
  let radial := [``Continuation.Radial.uniform_second, ``Continuation.Radial.change,
    ``Continuation.Radial.evolves, ``Continuation.Radial.Shape.symmetric_at,
    ``Continuation.Radial.weight_lipschitz, ``Continuation.Radial.FirstOrder.temporal_coords,
    ``Continuation.Radial.lower_order, ``Continuation.Radial.Data.estimates,
    ``Continuation.Radial.uniform_coordinates, ``Continuation.Radial.coordinate_change,
    ``Pinching.pinched_ellipticity, ``Continuation.Radial.Speed.material,
    ``Continuation.Radial.Speed.principal, ``Continuation.Radial.diagonalize,
    ``Continuation.Radial.Coeff.connection, ``Continuation.Radial.Coeff.lower_order,
    ``Continuation.round_linear_on,
    ``Continuation.Radial.finite_speed_holder, ``Continuation.Radial.uniform_speed_holder,
    ``Continuation.Radial.compact_speed_holder, ``Continuation.Radial.Regular.smooth_allRadii,
    ``Parabolic.speed_equation, ``Parabolic.lift_operator, ``Parabolic.sphere_estimate,
    ``Parabolic.Harnack.interior, ``Parabolic.Harnack.decay, ``TauCeti.PDE.parabolic_weak_harnack, ``Spherical.chart_theory, ``Spherical.StrictInitial.initial, ``Spherical.initial_of_embedding]
  let bellman := [``Continuation.Radial.BellmanChart.finite_of_speed,
    ``Continuation.Radial.BellmanChart.windows_of_speed,
    ``Continuation.Radial.BellmanChart.spatial_estimate,
    ``Continuation.Radial.BellmanChart.family,
    ``Continuation.Radial.BellmanChart.Annular.estimate,
    ``Continuation.Radial.BellmanChart.Annular.supported,
    ``Continuation.Radial.BellmanChart.Annular.plane, ``Continuation.Radial.BellmanChart.supporting,
    ``Continuation.Radial.BellmanChart.Bounds.elliptic,
    ``Continuation.Radial.BellmanChart.exists_uniform,
    ``Continuation.Radial.BellmanChart.exists_segments,
    ``Continuation.Radial.BellmanChart.segment_mem, ``Continuation.Radial.BellmanChart.speed_integral,
    ``Continuation.Radial.BellmanChart.time_from_spatial,
    ``Continuation.Radial.AndrewsTime.of_segments, ``Continuation.Radial.AndrewsTime.step_time,
    ``Continuation.Radial.AndrewsTime.gradient_sphere,
    ``Continuation.Radial.AndrewsTime.hessian_sphere, ``Continuation.Radial.AndrewsTime.compare,
    ``Cabre.Parameters.center, ``Cabre.estimate, ``Cabre.Parameters.interior, ``Cabre.Parameters.improvement,
    ``Cabre.Supported.difference, ``Cabre.Frame.decay, ``Cabre.Frame.reconstruct,
    ``Cabre.simultaneous]
  let schauder := [``SpatialSchauder.linear_step, ``SpatialSchauder.differentiate,
    ``SpatialSchauder.shifts_deriv, ``SpatialSchauder.Setting.step,
    ``SpatialSchauder.Setting.next_order, ``SpatialSchauder.Setting.all_orders,
    ``SpatialSchauder.Setting.estimates, ``SpatialSchauder.Bounds.norm,
    ``Continuation.Radial.Expansion.control, ``Continuation.Radial.Expansion.at_ray,
    ``Continuation.Radial.Expansion.canonical_control, ``Continuation.Radial.Expansion.interior,
    ``Continuation.Radial.Expansion.finite, ``Continuation.Radial.Expansion.windows,
    ``Continuation.Radial.SmoothSymbol.exists_setting,
    ``Continuation.Radial.SmoothSymbol.state_equation,
    ``Continuation.Radial.SmoothSymbol.Diagonal.linearization]
  let shortTime := [``Short.short_time, ``Short.scalar_short_time, ``Short.uniform_time,
    ``Short.sphere_solver, ``Short.project_solver, ``Short.angular_average, ``Short.Problem.evolution,
    ``Short.Evolution.normalized_equation, ``Short.Evolution.normalized_smooth,
    ``Short.Evolution.equation, ``Short.Evolution.mu_eq, ``Short.Evolution.smooth_path,
    ``Short.Evolution.smooth_orbit, ``Short.Evolution.rotated_equation,
    ``Short.Contraction.Frozen.exists_solution, ``Short.Contraction.Frozen.smooth_parameter,
    ``Short.CoefficientBounds.mu_lip, ``Short.short_perturbation, ``Short.uniform_symbol,
    ``Short.state_solver, ``LabelFlow.of_closed, ``LabelFlow.of_scalar,
    ``LabelFlow.ScalarSolution.lift, ``LabelFlow.ScalarSolution.cancel,
    ``LabelFlow.ScalarSolution.parameters, ``LabelFlow.Parameters.velocity,
    ``LabelFlow.temporal_bootstrap, ``LabelFlow.initial_bounds, ``LabelFlow.sphere_unique,
    ``LabelFlow.response_unique, ``LabelFlow.density_rotate, ``LabelFlow.ClosedSolution.extend]
  let strict := shortTime ++ bellman ++ schauder ++ frames ++ uniqueness ++ radial ++ differential ++ common ++ localFlow ++ geometry ++ convergence
  let fixed := [``Spherical.AFJ.of_newton, ``Spherical.normal_limit, ``Spherical.speed_regularity, ``Spherical.normal_drift,
    ``Spherical.decay_interpolation, ``Spherical.label_composition_scaled,
    ``Spherical.SmoothSolution.labeled_embedding, ``Spherical.normal_labels,
    ``Spherical.Composition.uniform_comp, ``Spherical.Composition.jets_at_moving_point,
    ``Spherical.Composition.taylor_limit, ``Spherical.NormalDrift.field_decay,
    ``Spherical.NormalDrift.equation, ``Spherical.Stability.orbit,
    ``Spherical.Stability.velocity_decay, ``Spherical.Stability.flow_estimate,
    ``Spherical.Stability.compare_family, ``Spherical.Stability.deficit,
    ``Spherical.Stability.dissipate, ``Spherical.Stability.power_compare,
    ``Spherical.Stability.exp_speed, ``Spherical.Stability.exp_bound,
    ``Spherical.Stability.factor_power, ``Spherical.Stability.first_error,
    ``Spherical.Stability.mass_error, ``Spherical.Stability.compare_sq,
    ``Spherical.Stability.integrated, ``Spherical.Stability.trace_excess,
    ``Spherical.Stability.trace_lower, ``Spherical.Stability.comparison,
    ``Spherical.Stability.residual_le, ``Spherical.Stability.density_moment,
    ``Spherical.AFJ.Trace.estimate, ``Spherical.AFJ.Trace.vector, ``Spherical.AFJ.Trace.poincare,
    ``LabelFlow.label_limit, ``LabelFlow.Decay.sphere_limit, ``LabelFlow.Decay.Orbit.smooth_limit,
    ``LabelFlow.Decay.limit_chords, ``LabelFlow.Decay.late_chords, ``LabelFlow.Decay.kernel_limit,
    ``LabelFlow.Decay.homeo_limit, `TauCeti.sphere_poincare_tangentialGrad]
  let fullChart := [``Spherical.FullInterval.from_initial,
    ``Spherical.FullInterval.finite_from_initial, ``Spherical.FullInterval.finite_motion,
    ``Spherical.FullInterval.finite_geometry, ``Spherical.FullInterval.chart_bounds,
    ``Spherical.FullInterval.FiniteInterval.congr, ``Spherical.FullInterval.FiniteGeometry.intervals,
    ``Spherical.FullInterval.FiniteGeometry.charts, ``Spherical.FullInterval.FiniteGeometry.forward,
    ``Spherical.FullInterval.FiniteGeometry.backward,
    ``Spherical.FullInterval.FiniteGeometry.estimates,
    ``Spherical.FullInterval.FiniteGeometry.full_speed, ``Continuation.Radial.speed_interior,
    ``Continuation.Radial.BellmanChart.family, ``Continuation.Radial.AndrewsTime.of_segments,
    ``Continuation.union_solution, ``Spherical.initial_estimates, ``Spherical.flow_uniqueness]
  let scaled := strict ++ [``Spherical.theorem_1_1, ``Spherical.Converges.rescaled,
    ``Spherical.gauss_deriv_dilate, ``Spherical.unscaled_iff]
  let weak := strict ++ approximation ++ [``Spherical.theorem_1_1, ``Spherical.strict_sphere,
    ``Spherical.weak_case_from_strict, ``Spherical.weak_case_of_sequence,
    ``Spherical.strict_parameters, ``Spherical.lemma_7_1,
    ``Approximation.interiorMinimizers_root, ``Approximation.entropyContinuity_root,
    ``WeakLimit.midpoint_positive]
  let path := [``Spherical.lemma_7_1, ``Spherical.initial_entropy_point, ``Spherical.sphere_moment_zero,
    ``Spherical.smooth_family, ``Approximation.continuousOn_entropy, ``Homotopy.uniform_partial_derivative]
  let measure := [``Spherical.first_moment, ``Spherical.hemisphere_mass_pos,
    ``Spherical.NewtonTensor.symmetricVariation, ``translation_kernel, ``euler_density]
  let minkowski := [``Introduction.necessary, ``Introduction.exists_interior_minimum,
    ``Introduction.exists_normalized_minimum, ``Introduction.normalized_compact,
    ``Introduction.normalized_bounded, ``Introduction.segment_lower, ``Introduction.segment_positive,
    ``Introduction.J_lower, ``Introduction.minimum_normalized_iff, ``Introduction.normalized_nonempty,
    ``Introduction.normalize, ``Introduction.Balanced.J_vadd, ``Introduction.scale_minimizer,
    ``Introduction.first_variation_minimum, ``Introduction.wulffVolume_derivative,
    ``Introduction.wulff_local_minimum, ``Introduction.wulff_support_le,
    ``Introduction.area_measure_scale, ``Introduction.scale_slots,
    ``Convex.hasDerivAt_volumeReal_wulffShape, ``Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure,
    ``ConvexBody.measure_eq_of_integral_innerSupportFun_eq, ``ConvexBody.isCompact_setOf_subset,
    ``ConvexBody.mixedAreaMeasure_update_smul]
  let zhang := [``Zhang.isOpen_realizable, ``Zhang.neighborhood, ``Zhang.BodyClass.unique,
    ``Zhang.bodyClass_iff_gauge_boundary, ``Zhang.admissible_iff_gauge_boundary,
    ``Zhang.admissible_polar_iff, ``Zhang.support_open, ``Zhang.inverse, ``Zhang.solve_path,
    ``Zhang.ball_solvable, ``Zhang.approximate_trace, ``Zhang.uniform_inverse, ``Zhang.uniform_sup,
    ``Zhang.kernel, ``Zhang.bound_subseq, ``Zhang.path_schauder, ``Zhang.schauder,
    ``Zhang.Local.solve]
  let gaussEq := [``Spherical.PrincipalBasis.gauss_inner, ``Spherical.PrincipalBasis.gauss_commutator,
    ``Spherical.UnitGradient.gauss_curvature, ``Spherical.UnitGradient.gauss_formula,
    ``Spherical.UnitGradient.covDeriv_iterate, ``Spherical.DistanceTube.gradient,
    ``Spherical.DistanceTube.coordinate_frame, ``Spherical.UnitGradient.CoordinateFrame.commute,
    ``Spherical.UnitGradient.curvature_eq_tangentField]
  let preservation := [``Paper.SmoothMotion.isOpen_initial, ``Paper.SmoothMotion.eventually_initial,
    ``Paper.SmoothMotion.preservation, ``Paper.SmoothMotion.convexity_at,
    ``Paper.SmoothMotion.lift_before, ``Spherical.remark_3_3]
  for (target, required) in [(``Zhang.zhang_6_8, zhang),
      (``Paper.guan_ma_not_necessary, zhang ++ [``Zhang.zhang_6_8, ``Paper.Quartic.neighborhood,
        ``Paper.Quartic.no_support, ``Paper.Quartic.pole, ``Paper.Quartic.latitude,
        ``Paper.Quartic.fails, ``Paper.Quartic.smooth_datum, ``Paper.Quartic.prescribed]),
      (``Spherical.gauss_equation, gaussEq),
      (``Paper.support_radius_criterion, [``Support.IsSupport.radius_nonneg]),
      (``Paper.principal_radii_curvatures, [``Paper.normal_extension, ``Paper.normal_derivative,
        ``Paper.radius_spectrum, ``Introduction.Area.hasRadius]),
      (``Paper.principal_radii_of_curvatures, [``Paper.normal_derivative, ``Introduction.Area.hasRadius]),
      (``Introduction.minkowski_iff, minkowski),
      (``Spherical.equation_6_5, powers ++ [``Parabolic.Harnack.windows,
        ``Spherical.peak_in_radial_chart, ``Parabolic.both_weights]),
      (``Paper.lemma_7_1_closed, [``Spherical.lemma_7_1, ``Approximation.EntropyPoint.closed_iff,
        ``Approximation.EntropyPoint.strict_closed, ``Approximation.closedEnergy_lt_top_iff,
        ``Approximation.continuousOn_entropy]),
      (``Paper.quermass_identity, [``Paper.integral_density, ``Paper.areaOf,
        ``Introduction.areaMeasure_scaled_of_prescribed, ``Introduction.Area.diagonal_mixed,
        ``Introduction.mixed_quermass_integral]),
      (``Introduction.quermass_measure, [``Introduction.quermass_limit,
        ``Introduction.quermass_first_variation, ``Introduction.mixed_quermass_integral]),
      (``Introduction.parallel_volume_derivative, [``Introduction.quermass_first_variation,
        ``Introduction.quermass_surface_area, ``Introduction.area_measure_frontier]),
      (``Introduction.solution_translate, [``Introduction.energy_minimum,
        ``Introduction.minimum_1_5, ``Introduction.ratio_min, ``Introduction.ratio_eq]),
      (``Introduction.necessary_all, [``Introduction.translate_of_support_eq,
        ``Introduction.ratio_min, ``Introduction.ratio_eq]),
      (``Spherical.continuous_homotopy, path),
      (``Spherical.measure_conditions, measure), (``Spherical.theorem_1_1, strict),
      (``Spherical.theorem_1_1_rescaled, scaled), (``Spherical.flow_uniqueness, uniqueness),
      (``Spherical.theorem_1_1_fixed_labels, strict ++ fixed ++
        [``Spherical.theorem_1_1, ``Spherical.label_composition]),
      (``Spherical.theorem_1_1_fixed_labels_rescaled, scaled ++ fixed ++
        [``Spherical.theorem_1_1_rescaled]),
      (``Spherical.lemma_2_1_initial, [``Spherical.lemma_2_1, ``Spherical.Endpoint.equations,
        ``Spherical.Endpoint.moving_exists, ``Spherical.Endpoint.spatial_exists]),
      (``Spherical.stationary_motion, [``Spherical.lemma_4_1, ``Spherical.multiplier_at_equality,
        ``Spherical.stationary_slice, ``Andrews.rate_and_equality]),
      (``Spherical.strict_at_endpoint, [``Spherical.finite_estimates, ``Spherical.initial_estimates,
        ``Continuation.Geometry.interior_ball, ``Curvature.lemma_5_3, ``Spherical.finite_pinching,
        ``Continuation.Geometry.upper_bound]),
      (``Spherical.remark_3_2, [``Pinching.uniform_pinching_nonneg, ``Pinching.preserve_pinching_nonneg,
        ``Pinching.preserve_moving, ``Pinching.AndrewsSpeed.applies, ``Pinching.GeneralCoordinates.evolution,
        ``Pinching.TensorEvolution.moving_contact, ``Pinching.moving_null_test]),
      (``Paper.section_7_estimates, scaled ++ [``Spherical.theorem_1_1_rescaled, ``Spherical.uniform_homotopy,
        ``Paper.lemma_7_1_closed, ``Spherical.ProductSupport.uniform_compact, ``GuanMa.second_order]),
      (``Spherical.remark_3_3, [``Spherical.strict_of_smooth_limit, ``Spherical.strict_limit_at_endpoint,
        ``Spherical.Endpoint.estimates, ``Spherical.Endpoint.initial_of_balls, ``Spherical.Endpoint.limiting_balls,
        ``Spherical.FiniteEstimates.enclosing_balls, ``Spherical.FiniteEstimates.limit_chord_bound,
        ``Spherical.Endpoint.immersed_of_chords, ``Spherical.Endpoint.injective_of_chords,
        ``Curvature.lemma_5_3, ``Spherical.finite_pinching]),
      (``Spherical.lemma_6_1, fullChart), (``Spherical.lemma_6_2, fullChart),
      (``Spherical.lemma_6_5, [``Spherical.lemma_6_4, ``LowerSpeed.uniform_lower_of_contact,
        ``LowerSpeed.contact_radii, ``Continuation.lemma_6_5, ``Continuation.local_harnack]),
      (``Paper.theorem_1_1, strict ++ fixed ++ [``Spherical.theorem_1_1_fixed_labels,
        ``Spherical.InitialHypersurface.strictInitial, ``Spherical.StrictInitial.initialHypersurface,
        ``Paper.strict_data, ``Paper.root_radius]),
      (``Paper.theorem_1_1_embeddings, strict ++ fixed ++ [``Paper.theorem_1_1,
        ``Paper.Flow.lift, ``Paper.Flow.velocity, ``Paper.motion_flow, ``Paper.components]),
      (``Paper.Flow.unique_on, preservation ++ [``Paper.agree_on, ``Spherical.flow_uniqueness]),
      (``Paper.theorem_1_1_normalized, strict ++ fixed ++ preservation ++ [``Paper.theorem_1_1_embeddings,
        ``Paper.flow_of_equation,
        ``Paper.Flow.quermass_constant, ``Paper.Flow.integral_constant, ``Spherical.lemma_4_1_of_positive,
        ``Paper.quermass_identity, ``Paper.factor_6_6, ``Paper.original_density_iff, ``Paper.scale_limit,
        ``Paper.scale_hypersurface, ``Paper.scaled_density, ``Paper.bodyOf_prescribed]),
      (``Paper.unique_limit_6_6, [``Paper.theorem_1_1_normalized, ``Paper.unique_6_6,
        ``Paper.centered_unique, ``Introduction.solution_translate, ``Paper.bodyOf_measure]),
      (``Paper.dilation_ratio, [``Paper.body_dilation, ``Paper.centroid_smul,
        ``Paper.measure_dilate, ``Paper.centered_unique, ``Introduction.solution_translate]),
      (``Paper.corollary_1_2_measure, weak ++ [``Paper.corollary_1_2_centered,
        ``Paper.regular_of_same_measure, ``Paper.corollary_1_2, ``Paper.solution_center,
        ``Paper.support_measure, ``Introduction.solution_translate]),
      (``Paper.corollary_1_2, weak ++ [``Spherical.corollary_1_2, ``Paper.root_radius]),
      (``Spherical.corollary_1_2, weak)] do
    let used := dependencies env target
    if !([``Spherical.corollary_1_2, ``Paper.corollary_1_2, ``Paper.corollary_1_2_measure,
         ``Paper.corollary_1_2_centered].contains target) && used.contains ``GuanMa.constant_rank then
      logError m!"Unexpected use of the constant rank theorem in {target}"
    if [``Spherical.lemma_6_1, ``Spherical.lemma_6_2, ``Spherical.remark_3_3,
        ``Paper.Flow.unique_on].contains target then
      for step in [``Continuation.proposition_6_3, ``Continuation.global_of_restart,
          ``Continuation.restart, ``Spherical.continuation, ``Spherical.theorem_1_1] do
        if used.contains step then logError m!"Unexpected use of {step} in {target}"
    for step in required do
      unless used.contains step do logError m!"Missing proof dependency {step} in {target}"
    logInfo m!"Checked {required.length} dependencies of {target}."

#print axioms Spherical.gauss_equation
#print axioms Spherical.UnitGradient.CoordinateFrame.gauss_inner
#print axioms Paper.support_radius_criterion
#print axioms Paper.principal_radii_curvatures
#print axioms Paper.principal_radii_of_curvatures
#print axioms Paper.guan_ma_not_necessary
#print axioms Zhang.zhang_6_8
#print axioms Zhang.boundary_neighborhood
#print axioms Zhang.range_radial_eq_frontier
#print axioms Paper.theorem_1_1_normalized
#print axioms Paper.SmoothMotion.preservation
#print axioms Paper.Flow.unique_on
#print axioms Paper.existsUnique_equation
#print axioms Paper.unique_limit_6_6
#print axioms Paper.dilation_ratio
#print axioms Paper.bodyOf_dilate
#print axioms Paper.corollary_1_2_centered
#print axioms Paper.corollary_1_2_measure
#print axioms Paper.Flow.volume_constant
#print axioms Spherical.remark_3_2
#print axioms Pinching.AndrewsSpeed.meanCurvature
#print axioms Pinching.AndrewsSpeed.quotient
#print axioms Paper.section_7_estimates
#print axioms Paper.normalized_homotopy
#print axioms Spherical.steinerPoint_eq
#print axioms Spherical.remark_3_3
#print axioms Paper.theorem_1_1
#print axioms Paper.theorem_1_1_embeddings
#print axioms Paper.existsUnique_flow
#print axioms Paper.flow_iff
#print axioms Paper.lemma_7_1_closed
#print axioms Spherical.equation_6_5
#print axioms Introduction.prescribed_iff_areaMeasure
#print axioms Paper.quermass_identity
#print axioms Paper.corollary_1_2
#print axioms Introduction.steiner_formula
#print axioms Introduction.parallel_volume_derivative
#print axioms Introduction.quermass_measure
#print axioms Introduction.minimum_1_5
#print axioms Introduction.minkowski_iff
#print axioms Introduction.necessary_all
#print axioms Introduction.solution_translate
#print axioms Spherical.lemma_2_1
#print axioms Spherical.lemma_4_1
#print axioms Spherical.finite_estimates
#print axioms Spherical.lemma_6_1
#print axioms Spherical.lemma_6_1_fixed_labels
#print axioms Spherical.lemma_6_2
#print axioms Spherical.lemma_6_4
#print axioms Spherical.lemma_6_5
#print axioms Spherical.theorem_1_1
#print axioms Spherical.theorem_1_1_rescaled
#print axioms Spherical.theorem_1_1_fixed_labels
#print axioms Spherical.theorem_1_1_fixed_labels_rescaled
#print axioms Short.short_time
#print axioms Spherical.chart_theory
#print axioms Spherical.flow_uniqueness
#print axioms GuanMa.constant_rank
#print axioms Spherical.ProductSupport.estimates
#print axioms Spherical.weak_case_from_strict
#print axioms Spherical.corollary_1_2
#print axioms Spherical.corollary_1_2_smooth
#print axioms Spherical.lemma_7_1
#print axioms Spherical.measure_conditions
#print axioms Spherical.continuous_homotopy
