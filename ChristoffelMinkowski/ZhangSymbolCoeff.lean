module

public import ChristoffelMinkowski.ZhangSchauder
import TauCeti.Analysis.PDE.Ellipticity.PosDef
/-!
# Ellipticity of the linearized prescription equation

For a symmetric matrix the coefficient field of the linearization is
the Newton tensor. Its positivity on the open cone gives uniform
ellipticity on every compact family of admissible Hessians.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}

/-- The matrix of first partial derivatives of the unnormalized polynomial. -/
def coeff (k : ℕ) (H : Mat n) : Mat n :=
  Matrix.of fun i j => fderiv ℝ (elemSymmMatrix (N := n+1) k) H (Matrix.single i j 1)

theorem coeff_smooth (k n : ℕ) : ContDiff ℝ ∞ (coeff (n := n) k) := by
  let L : (Mat n →L[ℝ] ℝ) →ₗ[ℝ] Mat n :=
    { toFun := fun h => Matrix.of fun i j => h (Matrix.single i j 1)
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  exact L.toContinuousLinearMap.contDiff.comp
    ((Hessian.density_smooth k).fderiv_right (m := ∞) (by simp))

theorem coeff_apply (k : ℕ) (H V : Mat n) :
    (∑ i, ∑ j, coeff k H i j * V i j) = fderiv ℝ (elemSymmMatrix k) H V := by
  let L := fderiv ℝ (elemSymmMatrix k) H
  have he : (∑ i, ∑ j, V i j • Matrix.single i j (1 : ℝ)) = V := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single V).symm
  have hd := congrArg L he
  simp only [map_sum, map_smul, smul_eq_mul] at hd
  simpa only [coeff, Matrix.of_apply, mul_comm, L] using hd

theorem coeff_contract (k : ℕ) (f g : Ambient n → ℝ) (u : Directions n) :
    (∑ i, ∑ j, coeff k (hessianMatrix f u.val) i j * hessianMatrix g u.val i j) =
      D k f g u :=
  coeff_apply k _ _

theorem derivative_trace (hk : 0 < k) (H V : Mat n) :
    fderiv ℝ (elemSymmMatrix k) H V = (kwNewtonTensor (k-1) H * V).trace := by
  have h := kw_hasDerivAt_elemSymm_add (k-1) H V 0
  rw [Nat.sub_add_cancel hk, zero_smul, add_zero] at h
  exact (((Hessian.density_smooth k).differentiable (by simp) H).hasFDerivAt.hasLineDerivAt V).unique h

theorem coeff_eq_newton (hk : 0 < k) {H : Mat n} (hs : H.IsSymm) :
    coeff k H = kwNewtonTensor (k-1) H := by
  have h := (kwNewtonTensor_isHermitian (k-1) (Matrix.isHermitian_iff_isSymm.mpr hs)).isSymm
  ext i j
  rw [coeff, Matrix.of_apply, derivative_trace hk, Matrix.trace_mul_single,
    MulOpposite.op_one, one_smul, h.apply i j]

theorem coeff_elliptic (hk : 0 < k) (hkn : k ≤ n) {K : Set (Mat n)} (hK : IsCompact K)
    (hmem : ∀ M ∈ K, M.IsSymm ∧ M ∈ Hessian.cone (n+1) k) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ A : Directions n → Mat n, (∀ u, A u ∈ K) →
      UniformlyEllipticOn univ (fun u => coeff k (A u)) l L := by
  obtain ⟨l,L,h⟩ := exists_uniformlyEllipticOn_of_isCompact hK
    (coeff_smooth k n).continuous.continuousOn (by
      intro M hM ξ hξ
      obtain ⟨hs,hc⟩ := hmem M hM
      rw [coeff_eq_newton hk hs, Matrix.toQuadraticForm'_apply]
      exact newtonTensor_posDef_of_isStrictKAdmissible (hkn.trans (Nat.le_succ n))
        ((Hessian.mem_cone hs).mp hc) (by omega) ξ.ofLp
        (fun h => hξ (by simpa using congrArg (WithLp.toLp 2) h)))
  exact ⟨l,L,h.pos,h.pos.trans_le h.le,fun A hA => h.comp (g := A) (fun u _ => hA u)⟩

end ChristoffelMinkowski.Zhang
