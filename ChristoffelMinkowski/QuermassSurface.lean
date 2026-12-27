module

public import ChristoffelMinkowski.QuermassSteiner
public import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea

/-!
# Surface area in Section 1

For a body containing the origin in its interior, the area measure
and Euclidean Hausdorff measure have the same radial integral. The
identity for an arbitrary convex body follows by translation.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology ConvexBody
open scoped RealInnerProductSpace Pointwise

namespace ChristoffelMinkowski.Introduction

variable {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin (n+1))))

open Convex

private theorem radial_support (h0 : (0 : EuclideanSpace ℝ (Fin (n+1))) ∈ interior
    (K : Set (EuclideanSpace ℝ (Fin (n+1)))))
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (hd : DifferentiableAt ℝ (radialExt (K : Set _)) u.val) :
    K.innerSupportFun (radialGaussMap K u).val =
      radialFun (K : Set _) u.val * radialCosAngle (K : Set _) u := by
  let v := radialGaussMap K u
  have hn := isOuterNormal_radialGaussMap K h0 u
  have he : ⟪radialBoundaryMap (K : Set _) u,v.val⟫ = K.innerSupportFun v.val := by
    refine le_antisymm (K.inner_le_innerSupportFun _ hn.mem) ?_
    obtain ⟨y,hy,hy'⟩ := K.exists_mem_inner_eq_innerSupportFun v.val
    rw [← hy',real_inner_comm,real_inner_comm v.val (radialBoundaryMap (K : Set _) u)]
    exact hn.inner_le hy
  have hc : radialCosAngle (K : Set _) u = ⟪u.val,v.val⟫ :=
    radialCosAngle_eq_inner_of_support K.isCompact h0 hd (norm_eq_of_mem_sphere v)
      (fun z hz => by
        rw [inner_sub_left,sub_nonpos,real_inner_comm,real_inner_comm v.val
          (radialBoundaryMap (K : Set _) u)]
        exact hn.inner_le hz)
  rw [hc,← real_inner_smul_left,← radialBoundaryMap_def,he]

private theorem surface_radial (h0 : (0 : EuclideanSpace ℝ (Fin (n+1))) ∈ interior
    (K : Set (EuclideanSpace ℝ (Fin (n+1))))) :
    (areaMeasure n K).real univ =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
        radialFun (K : Set _) u.val ^ n / radialCosAngle (K : Set _) u
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).toSphere := by
  have he := lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K h0
  rw [Nat.add_sub_cancel] at he
  let E := EuclideanSpace ℝ (Fin (n+1))
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := by simp [E]; positivity
  calc
    _ = ∫ _ : sphere (0 : E) 1, (1:ℝ) ∂lpSurfaceAreaMeasure 1 K := by
      rw [he,integral_const,smul_eq_mul,mul_one]
    _ = _ := by
      rw [lpSurfaceAreaMeasure_def,integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
        integral_lpDualCurvatureMeasure _ _ K h0 (isStarBody_closedBall zero_lt_one)
          aestronglyMeasurable_const,mul_inv_cancel_left₀ hd]
      refine integral_congr_ae ?_
      filter_upwards [ae_differentiableAt_radialExt K.isCompact K.convex h0] with u hu
      have hr := radialFun_pos_of_zero_mem_interior K.isCompact h0
        (norm_ne_zero_iff.mp (by simp : ‖u.val‖ ≠ 0))
      have hc := radialCosAngle_pos K.isCompact h0 u
      rw [one_mul,Real.rpow_neg_one,sub_self,Real.rpow_zero,mul_one,Real.rpow_natCast,
        show Module.finrank ℝ E = n+1 by simp [E],pow_succ,radial_support K h0 u hu]
      field_simp


private theorem area_measure_frontier_of_pos (hn : 1 ≤ n)
    (hi : (interior (K : Set (EuclideanSpace ℝ (Fin (n+1))))).Nonempty) :
    (areaMeasure n K).real univ =
      (μHE[n] (frontier (K : Set (EuclideanSpace ℝ (Fin (n+1)))))).toReal := by
  obtain ⟨x,hx⟩ := hi
  let L := -x +ᵥ K
  have h0 : (0 : EuclideanSpace ℝ (Fin (n+1))) ∈ interior (L : Set _) := by
    unfold L
    rw [coe_vadd,interior_vadd]
    exact Set.mem_vadd_set.mpr ⟨x,hx,by simp⟩
  have he := euclideanHausdorffMeasure_frontier_eq_integral_radial
    (by omega) L.isCompact L.convex h0
  rw [Nat.add_sub_cancel,← surface_radial L h0] at he
  have hf : frontier (L : Set _) = (fun z => -x + z) '' frontier (K : Set _) :=
    by
      unfold L
      rw [coe_vadd,frontier,frontier,closure_vadd,interior_vadd,← Set.vadd_set_sdiff]
      rfl
  rw [hf,(isometry_add_left (-x)).euclideanHausdorffMeasure_image,
    show areaMeasure n L = areaMeasure n K from areaMeasure_vadd _ _ _] at he
  exact he.symm

private theorem endpoints (J : ConvexBody (EuclideanSpace ℝ (Fin 1)))
    (hi : (interior (J : Set (EuclideanSpace ℝ (Fin 1)))).Nonempty) :
    (μHE[0] (frontier (J : Set (EuclideanSpace ℝ (Fin 1))))).toReal = 2 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.piUnique fun _ => ℝ)
  have hc := J.isCompact.image e.continuous
  obtain ⟨a,ha⟩ := hc.exists_isLeast (J.nonempty.image e)
  obtain ⟨b,hb⟩ := hc.exists_isGreatest (J.nonempty.image e)
  have he : e '' (J : Set _) = Icc a b :=
    Subset.antisymm (fun _ hx => ⟨ha.2 hx,hb.2 hx⟩)
      ((J.convex.isPreconnected.image _ e.continuous.continuousOn).Icc_subset ha.1 hb.1)
  have hab : a < b := by
    have hh := hi.image e
    rw [e.image_interior,he,interior_Icc] at hh
    exact nonempty_Ioo.mp hh
  have hf : frontier (J : Set _) = {e.symm a} ∪ {e.symm b} := by
    apply (Set.image_injective.mpr e.injective)
    rw [e.image_frontier,he,frontier_Icc hab.le]
    ext x
    simp [or_comm]
  rw [Measure.euclideanHausdorffMeasure_zero,hf,
    measure_union (by simp [hab.ne]) (measurableSet_singleton _),
    Measure.hausdorffMeasure_zero_singleton,Measure.hausdorffMeasure_zero_singleton]
  norm_num

/-- The area of the frontier is the total mass of S₀ in the paper. -/
theorem area_measure_frontier
    (hi : (interior (K : Set (EuclideanSpace ℝ (Fin (n+1))))).Nonempty) :
    (areaMeasure n K).real univ =
      (μHE[n] (frontier (K : Set (EuclideanSpace ℝ (Fin (n+1)))))).toReal := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [endpoints K hi,← quermass_one,quermassintegralMixed_self,unitBallVol_one]
    norm_num
  exact area_measure_frontier_of_pos K hn hi

/-- The classical identity (n + 1) W₁(K) = S(K) with S(K) defined by
Euclidean n-dimensional Hausdorff measure. -/
theorem quermass_surface_area
    (hi : (interior (K : Set (EuclideanSpace ℝ (Fin (n+1))))).Nonempty) :
    ((n:ℝ) + 1) * quermassintegralMixed 1 K =
      (μHE[n] (frontier (K : Set (EuclideanSpace ℝ (Fin (n+1)))))).toReal :=
  (quermass_one K).trans (area_measure_frontier K hi)

end ChristoffelMinkowski.Introduction
