module

public import ChristoffelMinkowski.SupportRadiusGauss
public import ChristoffelMinkowski.PrincipalBasis

/-!
# Principal radii and the differential of the Gauss map

The eigenvalues of the radius form are nonnegative. For a body of class
$C^2_+$ the differential of the outer normal has reciprocal eigenvalues
in the same orthonormal frame.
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

/-- Diagonalization in the weakly convex case, allowing zero radii. -/
theorem radius_spectrum (hK : ContDiffOn ℝ 2 K.innerSupportFun {0}ᶜ)
    (u : Directions n) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (r : Fin n → ℝ),
      (∀ i, 0 ≤ r i) ∧
      (∀ i, tangentialHessian K.innerSupportFun u.val (e i) = r i • e i) ∧
      ∀ (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
        HasRadius u v ho (bodySupport K) (∑ i, r i * ⟪e i,tangentVector u v ho⟫ ^ 2) := by
  let A := tangentialHessian K.innerSupportFun u.val
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hs : A.IsSymmetric := tangentialHessian_isSymmetric hK hu
  have hn : Module.finrank ℝ (Tangent u) = n := finrank_orth_span_sphere (Nat.succ_pos n) u
  let e := hs.eigenvectorBasis hn
  let r := hs.eigenvalues hn
  have he (i : Fin n) : A (e i) = r i • e i := hs.apply_eigenvectorBasis hn i
  refine ⟨e, r, ?_, he, fun v ho => ?_⟩
  · intro i
    have h : 0 ≤ ⟪A (e i), e i⟫ := by
      rw [inner_tangentialHessian_eq]
      exact inner_fderiv_gradient_nonneg_of_subadd hK
        (fun z _ ha => K.innerSupportFun_smul_of_nonneg z ha)
        K.innerSupportFun_add_le hu _
    rwa [he i, real_inner_smul_left, real_inner_self_eq_norm_sq,
      e.norm_eq_one, one_pow, mul_one] at h
  · let w := tangentVector u v ho
    have hw : ⟪A w,w⟫ = ∑ i, r i * ⟪e i,w⟫ ^ 2 := by
      rw [← e.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs w (e i), he, real_inner_smul_right, real_inner_comm w (e i), sq, mul_assoc]
    rw [← hw]
    exact Introduction.Area.hasRadius hK u v ho

/-- A common principal frame for the radius form and the classical
Weingarten map, with the latter defined by differentiating an extension
of the outer normal. -/
theorem principal_radii_curvatures (hK : K.IsC2Plus) (hF : Introduction.Full K)
    (u : Directions n) :
    ∃ (hs : K.IsSmooth) (N : Ambient n → Ambient n)
        (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (r : Fin n → ℝ),
      ContDiffAt ℝ 1 N (gradient K.innerSupportFun u.val) ∧
      N =ᶠ[𝓝[frontier (K : Set (Ambient n))] (gradient K.innerSupportFun u.val)]
        K.outerNormal hs ∧
      (∀ i, tangentialHessian K.innerSupportFun u.val (e i) = r i • e i) ∧
      PrincipalRadii (bodySupport K) u r ∧
      PrincipalBasis N (gradient K.innerSupportFun u.val) (fun i => (r i)⁻¹)
        (fun i => (e i).val) := by
  have hs := smooth_of_c2Plus hK hF
  obtain ⟨N,hN,hu,hN'⟩ := normal_extension hK hs u
  obtain ⟨e,r,_,he,hr⟩ := radius_spectrum (isC2Plus_iff.mp hK).1 u
  have hp (i : Fin n) : 0 < r i := by
    have h := hK.tangentialHessian_pos u (v := e i)
      (norm_ne_zero_iff.mp (by rw [e.norm_eq_one]; exact one_ne_zero))
    rwa [he i, real_inner_smul_left, real_inner_self_eq_norm_sq, e.norm_eq_one,
      one_pow, mul_one] at h
  refine ⟨hs,N,e,r,hN,hN',he,⟨hp,e,hr⟩,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · rw [hu, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
  · intro i
    rw [hu]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  · intro i j
    exact OrthonormalBasis.inner_eq_ite e i j
  · intro i
    have h := normal_derivative hK hs u (hN.differentiableAt one_ne_zero) hN' (e i)
    rw [he i, Submodule.coe_smul_of_tower, map_smul] at h
    exact (inv_smul_eq_iff₀ (hp i).ne').mpr h.symm |>.symm

end Paper
end ChristoffelMinkowski
