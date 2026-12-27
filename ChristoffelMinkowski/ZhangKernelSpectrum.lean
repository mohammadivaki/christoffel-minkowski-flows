module

public import ChristoffelMinkowski.ZhangKernelBody

/-!
# Density and admissibility in the local prescription problem

In a principal frame the Hessian of the homogeneous extension has the
principal radii as its tangential eigenvalues and vanishes on the radial
line. Its elementary symmetric polynomial agrees with that in (1.1).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise Pointwise ENNReal

namespace ChristoffelMinkowski.Zhang

open Spherical Introduction ConvexBody TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}

private theorem spectral_second (hf : Regular f) (u : Directions n)
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (r : Fin n → ℝ)
    (he : ∀ i, tangentialHessian f u.val (e i) = r i • e i) (v w : Ambient n) :
    fderiv ℝ (fderiv ℝ f) u.val v w =
      ∑ i, r i * ⟪v, (e i).val⟫ * ⟪w, (e i).val⟫ := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have ho : ⟪fderiv ℝ (gradient f) u.val v, u.val⟫ = 0 := by
    rw [inner_fderiv_gradient_symm hf.c2_on hu,
      fderiv_gradient_self hf.c2_on hf.homogeneous hu, inner_zero_right]
  let q : Tangent u := ⟨_, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ho⟩
  rw [← hf.gradient_derivative]
  change ⟪q.val, w⟫ = _
  rw [← e.sum_repr' q, Submodule.coe_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul_of_tower, real_inner_smul_left, real_inner_comm q (e i),
    real_inner_comm w (e i).val]
  change ⟪fderiv ℝ (gradient f) u.val v, (e i).val⟫ * ⟪w, (e i).val⟫ = _
  rw [inner_fderiv_gradient_symm hf.c2_on hu, ← coe_tangentialHessian_eq hf.c2_on
    hf.homogeneous hu, he, Submodule.coe_smul_of_tower, real_inner_smul_right]

theorem P_eq_pk (hkn : k ≤ n) (hf : Regular f) (u : Directions n)
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (r : Fin n → ℝ)
    (he : ∀ i, tangentialHessian f u.val (e i) = r i • e i) :
    P k f u = pk k r := by
  let b := fun i => (e i).val
  have hframe : b ∈ ProductSupport.frames (n+1) n := by
    apply Matrix.ext
    intro i j
    rw [ProductSupport.gram_apply, Matrix.one_apply]
    change ⟪e j, e i⟫ = _
    rw [OrthonormalBasis.inner_eq_ite]
    simp [eq_comm]
  have hm : hessianMatrix f u.val = ProductSupport.spectral b r := by
    ext i j
    rw [hessianMatrix_apply, spectral_second hf u e r he, ProductSupport.spectral_apply]
    simp [b, EuclideanSpace.inner_single_left]
  rw [P, hm, ProductSupport.density_spectral hframe r hkn]

theorem P_eq_density (hkn : k ≤ n) (hf : Regular f) {K : ConvexBody (Ambient n)}
    (hK : K.innerSupportFun = f) :
    P k f = (fun u => (n.choose k : ℝ) * Area.density k K u) := by
  subst f
  funext u
  let A := tangentialHessian K.innerSupportFun u.val
  have hs : A.IsSymmetric :=
    tangentialHessian_isSymmetric hf.c2_on (norm_ne_zero_iff.mp (by simp))
  have hn : Module.finrank ℝ (Tangent u) = n := finrank_orth_span_sphere (Nat.succ_pos n) u
  let e := hs.eigenvectorBasis hn
  let r := hs.eigenvalues hn
  have he (i : Fin n) : A (e i) = r i • e i := hs.apply_eigenvectorBasis hn i
  rw [P_eq_pk hkn hf u e r he, Area.density_eq hkn u e r he,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')]

/-- The support and the density solve (1.1), with the unnormalized $p_k$. -/
theorem prescribed_of_positive (_hk : 0 < k) (hkn : k ≤ n) (hf : Regular f) (hp : Positive f) :
    Prescribed k (fun u : Directions n => f u.val) (P k f) := by
  obtain ⟨K, hK, _, rfl⟩ := body_of_positive hf hp
  rw [P_eq_density hkn hf (K := K) rfl]
  exact Area.prescribed hK hkn

theorem in_cone (hkn : k ≤ n) (hf : Regular f) (hp : Positive f) (u : Directions n) :
    hessianMatrix f u.val ∈ Hessian.cone (n+1) k := by
  intro j hj hjk
  obtain ⟨r, hr, he⟩ := prescribed_of_positive hj (hjk.trans hkn) hf hp u
  exact (pk_pos (hjk.trans hkn) hr.1).trans_eq he

theorem P_pos (hk : 0 < k) (hkn : k ≤ n) (hf : Regular f) (hp : Positive f)
    (u : Directions n) : 0 < P k f u :=
  in_cone hkn hf hp u k hk le_rfl

end ChristoffelMinkowski.Zhang
