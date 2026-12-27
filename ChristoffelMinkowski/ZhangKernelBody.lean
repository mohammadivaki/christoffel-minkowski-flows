module

public import ChristoffelMinkowski.ZhangPositive

/-!
# The convex body in the local prescription problem

The Euler identity identifies the radius form with the restriction of the
Euclidean Hessian. Its positivity and the width inequality imply subadditivity
of the homogeneous extension. The body cut out by the support planes then
contains the origin in its interior.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise Pointwise ENNReal

namespace ChristoffelMinkowski.Zhang

open Spherical Introduction ConvexBody TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}

theorem Regular.c2_on (hf : Regular f) : ContDiffOn ℝ 2 f {0}ᶜ :=
  fun x hx => (hf.c2 x hx).contDiffWithinAt

theorem Regular.homogeneous (hf : Regular f) :
    ∀ x (a : ℝ), 0 ≤ a → f (a • x) = a * f x :=
  fun x a ha => hf.hom a ha x

theorem Regular.gradient_derivative (hf : Regular f) (u : Directions n) (v w : Ambient n) :
    ⟪fderiv ℝ (gradient f) u.val v, w⟫ = fderiv ℝ (fderiv ℝ f) u.val v w := by
  let L := (toDual ℝ (Ambient n)).toContinuousLinearEquiv
  have hd := hf.dsnd u
  have he : fderiv ℝ (gradient f) u.val =
      L.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) u.val) :=
    (L.symm.toContinuousLinearMap.hasFDerivAt.comp u.val hd.hasFDerivAt).fderiv
  rw [he, ContinuousLinearMap.comp_apply]
  exact toDual_symm_apply

theorem Positive.gradient_pos (hp : Positive f) (hf : Regular f)
    (u : Directions n) (w : Tangent u) (hw : w ≠ 0) :
    0 < ⟪fderiv ℝ (gradient f) u.val w.val, w.val⟫ := by
  let a := ‖w‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hw)
  have hn : ‖a • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let v : Directions n := ⟨(a • w).val, by rw [mem_sphere, dist_zero_right]; exact hn⟩
  have ho : ⟪u.val, v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (a • w).prop
  have hpos := hp.tangent u v ho
  rw [← hf.gradient_derivative] at hpos
  change 0 < ⟪fderiv ℝ (gradient f) u.val (a • w.val), a • w.val⟫ at hpos
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hpos
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos ha.le) ha.le

/-- A positive admissible homogeneous function is the support function
of a convex body of class $C^2_+$ with nonempty interior. -/
theorem body_of_positive (hf : Regular f) (hp : Positive f) :
    ∃ K : ConvexBody (Ambient n), K.IsC2Plus ∧ Full K ∧ K.innerSupportFun = f := by
  have hsub := subadd_of_tangentialHessian_nonneg_of_width_nonneg hf.c2_on hf.homogeneous
    (fun u v => by
      by_cases hv : v = 0
      · simp [hv]
      exact (hp.gradient_pos hf u v hv).le)
    (fun u => add_nonneg (hp.value u).le (hp.value (-u)).le)
  let K := ofInnerSupportFun f hf.homogeneous hsub
  have he : K.innerSupportFun = f := innerSupportFun_ofInnerSupportFun _ _ _
  refine ⟨K, isC2Plus_iff.mpr ?_, ?_, he⟩
  · rw [he]
    exact ⟨hf.c2_on, hp.gradient_pos hf⟩
  have h₀ : (0 : Ambient n) ∈ interior (Approximation.body (fun u => f u.val)) := by
    apply (Approximation.mem_interior_iff hf.cont_value).mpr
    exact fun u => by simpa [Homotopy.gap] using hp.value u
  refine ⟨0, interior_mono ?_ h₀⟩
  intro x hx
  refine mem_ofInnerSupportFun.mpr fun y => ?_
  by_cases hy : y = 0
  · have hzero : f 0 = 0 := by simpa using hf.hom 0 le_rfl 0
    simp [hy, hzero]
  rw [← Cone.norm_unit hy, real_inner_smul_right, hf.hom _ (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hx ⟨_, Continuation.unit_mem hy⟩) (norm_nonneg _)

/-- Evenness of the homogeneous support is symmetry of the body about the origin. -/
theorem Regular.origin_symmetric {K : ConvexBody (Ambient n)}
    (hf : Regular K.innerSupportFun) : K.IsOriginSymmetric := by
  have he : -K = K := eq_iff_innerSupportFun_eq.mpr (funext fun u =>
    (innerSupportFun_neg K u).trans (hf.even u))
  apply isOriginSymmetric_iff.mpr
  intro x hx
  exact ConvexBody.mem_neg.mp (show x ∈ -K by rw [he]; exact hx)

/-- The support formulation of admissibility agrees with the geometric one.
The Hölder estimate on the Hessian is imposed separately. -/
theorem regular_positive_iff (K : ConvexBody (Ambient n)) :
    Regular K.innerSupportFun ∧ Positive K.innerSupportFun ↔
      K.IsOriginSymmetric ∧ K.IsC2Plus ∧ Full K := by
  constructor
  · rintro ⟨hf, hp⟩
    obtain ⟨L, hL, hF, hs⟩ := body_of_positive hf hp
    have h : L = K := eq_iff_innerSupportFun_eq.mpr hs
    subst L
    exact ⟨hf.origin_symmetric, hL, hF⟩
  rintro ⟨hs, hK, hF⟩
  have hf : Regular K.innerSupportFun :=
    ⟨hs.innerSupportFun_neg, fun _ ha x => K.innerSupportFun_smul_of_nonneg x ha,
      fun _ hx => (isC2Plus_iff.mp hK).1.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hx)⟩
  refine ⟨hf, fun u => (innerSupportFun_pos_iff (hs.zero_mem_interior hF)).mpr (dir_ne u),
    fun u v ho => ?_⟩
  rw [← hf.gradient_derivative]
  exact (isC2Plus_iff.mp hK).2 u (tangentVector u v ho)
    (fun h => dir_ne v (congrArg Subtype.val h))

end ChristoffelMinkowski.Zhang
