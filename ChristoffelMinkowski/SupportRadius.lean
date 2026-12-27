module

public import ChristoffelMinkowski.SupportRadiusCriterion
public import ChristoffelMinkowski.SupportRadiusPrincipal

/-!
# Support functions and principal curvatures on p. 2378

Conversely, start with any orthonormal principal frame for the differential
of the outer unit normal. The support equation in this frame has the
reciprocals of the principal curvatures as its principal radii.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski

open Spherical ConvexBody Homotopy

variable {n : ℕ} {K : ConvexBody (Ambient n)} {u v : Directions n}
    {ho : ⟪u.val,v.val⟫ = 0} {r : ℝ}

namespace Paper

/-- The passage from the classical principal curvatures to the support
radii used in (1.1) and (1.8). The normal field can be any differentiable
extension of the Gauss map near the contact point. -/
theorem principal_radii_of_curvatures (hK : K.IsC2Plus) (hs : K.IsSmooth) (u : Directions n)
    {N : Ambient n → Ambient n} {κ : Fin n → ℝ} {a : Fin n → Ambient n}
    (hN : DifferentiableAt ℝ N (gradient K.innerSupportFun u.val))
    (he : N =ᶠ[𝓝[frontier (K : Set (Ambient n))] (gradient K.innerSupportFun u.val)]
      K.outerNormal hs)
    (ha : PrincipalBasis N (gradient K.innerSupportFun u.val) κ a) :
    (∀ i, 0 < κ i) ∧ PrincipalRadii (bodySupport K) u (fun i => (κ i)⁻¹) := by
  let A := tangentialHessian K.innerSupportFun u.val
  have hn := normal_at_gradient hK u
  have hu : N (gradient K.innerSupportFun u.val) = u.val :=
    (he.eq_of_nhdsWithin hn.mem_frontier).trans (K.eq_outerNormal_of_isOuterNormal hs hn).symm
  let b := fun i => (⟨a i, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by rw [← hu]; exact ha.tangent i)⟩ : Tangent u)
  have ho : Orthonormal ℝ b := orthonormal_iff_ite.mpr fun i j => ha.orthogonal i j
  have hd : Fintype.card (Fin n) = Module.finrank ℝ (Tangent u) := by
    rw [Fintype.card_fin]
    exact (finrank_orth_span_sphere (Nat.succ_pos n) u).symm
  let e := OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hd).ge
  have ht (w : Tangent u) : ⟪N (gradient K.innerSupportFun u.val),w.val⟫ = 0 := by
    rw [hu]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
  have hw (w : Tangent u) (i : Fin n) : ⟪w,b i⟫ = ⟪A w,b i⟫ * κ i := by
    change ⟪w.val, a i⟫ = ⟪(A w).val, a i⟫ * κ i
    have hh := normal_derivative hK hs u hN he w
    rw [← hh, ha.weingarten _ (ht (A w))]
    simp only [sum_inner, real_inner_smul_left, ha.orthogonal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hp (i : Fin n) : 0 < κ i := by
    have hb : ⟪b i,b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ho.1 i, one_pow]
    have hpos : 0 < ⟪A (b i), b i⟫ := hK.tangentialHessian_pos u
      (norm_ne_zero_iff.mp ((ho.1 i).trans_ne one_ne_zero))
    exact pos_of_mul_pos_right (zero_lt_one.trans_eq (hb.symm.trans (hw (b i) i))) hpos.le
  refine ⟨hp, fun i => inv_pos.mpr (hp i), e, fun v hv => ?_⟩
  let w := tangentVector u v hv
  have hform : ⟪A w,w⟫ = ∑ i, (κ i)⁻¹ * ⟪e i,w⟫ ^ 2 := by
    change ⟪(A w).val,w.val⟫ = _
    rw [ha.inner _ _ (ht (A w))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hwi : ⟪A w,b i⟫ = ⟪w,b i⟫ / κ i := (eq_div_iff (hp i).ne').mpr (hw w i).symm
    simp only [e, OrthonormalBasis.coe_mk]
    change ⟪A w,b i⟫ * ⟪w,b i⟫ = (κ i)⁻¹ * ⟪b i,w⟫ ^ 2
    rw [hwi, real_inner_comm w (b i), div_eq_mul_inv]
    ring
  rw [← hform]
  exact Introduction.Area.hasRadius (isC2Plus_iff.mp hK).1 u v hv

end Paper
end ChristoffelMinkowski
