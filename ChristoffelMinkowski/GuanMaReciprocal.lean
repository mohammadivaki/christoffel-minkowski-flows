module

public import ChristoffelMinkowski.GuanMaInverseMatrix
public import ChristoffelMinkowski.MatrixSpeed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The reciprocal root of the prescribed density

On positive definite forms, the reciprocal k-th root of pₖ equals
the curvature speed on the inverse form. The curvature speed is concave
on symmetric matrices by the spectral second derivative formula of §3.
We use its second derivative along the inverse of an affine variation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open Finset hiding diag
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Newton Pinching Evolution

variable {n k : ℕ} {x : Fin n → ℝ} {M : Entries n}

def reciprocal (k : ℕ) (M : Entries n) := (matrixPk k M) ^ (-(1 : ℝ) / k)

def scale (k : ℕ) (x : Fin n → ℝ) := (pk k x) ^ (-(1 : ℝ) / k) / ((k : ℝ) * pk k x)

theorem scale_pos (hk : 0 < k) (hx : 0 < pk k x) : 0 < scale k x :=
  div_pos (Real.rpow_pos_of_pos hx _) (mul_pos (Nat.cast_pos.mpr hk) hx)

theorem reciprocal_smooth (hx : 0 < pk k x) : ContDiffAt ℝ ∞ (reciprocal k) (diag x) :=
  (matrixPk_smooth k).contDiffAt.rpow_const_of_ne (by rw [matrixPk_diag]; exact hx.ne')

theorem reciprocal_diag (k : ℕ) (x : Fin n → ℝ) :
    reciprocal k (diag x) = (pk k x) ^ (-(1 : ℝ) / k) := by
  rw [reciprocal,matrixPk_diag]

theorem reciprocal_derivative (hx : 0 < pk k x) (M : Entries n) :
    fderiv ℝ (reciprocal k) (diag x) M = -scale k x * fderiv ℝ (pk k) x (diagonal M) := by
  have ha := ((reciprocal_smooth hx).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt M
  have hh : matrixPk k (diag x + (0 : ℝ) • M) = pk k x := by simp [matrixPk_diag]
  have h := (pk_prime x M k).rpow_const (p := -(1 : ℝ) / k)
    (Or.inl (by rw [hh]; exact hx.ne'))
  refine ha.unique (h.congr_deriv ?_)
  rw [hh,Real.rpow_sub_one hx.ne',scale]
  ring

theorem derivative_sum (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = ∑ i, L (Pi.single i 1) * v i := by
  have he : v = ∑ i, v i • (Pi.single i 1 : Fin n → ℝ) := by
    funext j
    simp [Pi.single_apply]
  conv_lhs => rw [he,map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]

/-- At the reciprocal diagonal, express the linearization of the
curvature speed in terms of the derivative of pₖ. -/
theorem inverse_derivative (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) (M : Entries n) :
    fderiv ℝ (matrixSpeed k) (diag x⁻¹) M = scale k x *
      fderiv ℝ (pk k) x (fun i => M i i * x i ^ 2) := by
  have h (i) : 0 < x⁻¹ i := inv_pos.mpr (hx i)
  rw [matrixSpeed_derivative k h,(dual_contact hk hkn h (diagonal M)).1,
    dualLinear,smul_apply,smul_eq_mul,curvatureSpeed_eq hkn h,inv_inv]
  simp only [Pi.inv_apply,inv_inv,inv_pow,div_inv_eq_mul,scale,Newton.diagonal]

theorem speed_concave (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (hm : ∀ i j, M i j = M j i) :
    fderiv ℝ (fderiv ℝ (matrixSpeed k)) (diag x) M M ≤ 0 := by
  let P := principalFrame k x 0 0 0 0
  let S := matrixSpeed_derivatives k x 0 0 0 0 hx
  have hpos (i) : 0 < P.dF i := curvature_elliptic hk hkn hx i
  have hD : S.D ≠ 0 := by
    let i : Fin n := ⟨0,hk.trans_le hkn⟩
    intro he
    have hh := S.diagonal (diagonalMatrix (Pi.single i 1))
    change _ = ∑ p, P.dF p * _ at hh
    simp [he, diagonalMatrix, Pi.single_apply, mul_ite, (hpos i).ne] at hh
  have hn := divided_ineq S (matrixSpeed_spectral k) hk hkn hx hD (fun _ => rfl)
  change S.D₂ M M ≤ 0
  rw [Spectral.hessian_expansion S (matrixSpeed_spectral k) hx hD hm]
  exact sub_nonpos.mpr ((curvature_concave hk hkn hx _).trans
    (sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg (hn p q).1 (sq_nonneg _)))

theorem speed_inverse (hkn : k ≤ n) (hp : PrincipalMatrix x M)
    (hd : (Matrix.of M).det ≠ 0) (hn : ∀ i, x i ≠ 0) (hx : 0 < pk k x) :
    matrixSpeed k (fun i j => ((Matrix.of M)⁻¹ : Square n) i j) = reciprocal k M := by
  have hi : PrincipalMatrix x⁻¹ (fun i j => ((Matrix.of M)⁻¹ : Square n) i j) := by
    obtain ⟨R,U,hU,hM⟩ := hp
    have he : Matrix.diagonal x * Matrix.diagonal x⁻¹ = (1 : Square n) := by
      rw [Matrix.diagonal_mul_diagonal]
      simpa only [Pi.inv_apply,mul_inv_cancel₀ (hn _)] using
        (Matrix.diagonal_one (n := Fin n) (α := ℝ))
    refine ⟨R,U,hU,?_⟩
    rw [show Matrix.of (fun i j => ((Matrix.of M)⁻¹ : Square n) i j) = (Matrix.of M)⁻¹ by ext i j; rfl]
    calc
      _ = (Matrix.of M)⁻¹ * (R * (Matrix.diagonal x * Matrix.diagonal x⁻¹)) := by
        rw [he,mul_one]
      _ = _ := by
        rw [← mul_assoc R, ← hM, ← mul_assoc, ← mul_assoc,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mul]
  have hp' : pk n x⁻¹ ≠ 0 := by
    rw [pk_top]
    exact prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hn i)
  have he : pk k x * pk n x⁻¹ = pk (n-k) x⁻¹ := by
    simpa only [Pi.inv_apply,inv_inv] using pk_inv_mul_top_ne hkn (r := x⁻¹)
      (fun i => inv_ne_zero (hn i))
  rw [hi.speed_eq,reciprocal,hp.matrixPk_eq,curvatureSpeed,← he,neg_div,
    Real.rpow_neg hx.le,← Real.inv_rpow hx.le]
  congr 1
  field_simp


theorem twice_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {a : ℝ → E}
    (hF : ContDiffAt ℝ ∞ F (a 0)) (ha : ContDiffAt ℝ ∞ a 0) :
    twice (fun t => F (a t)) =
      fderiv ℝ (fderiv ℝ F) (a 0) (deriv a 0) (deriv a 0) +
        fderiv ℝ F (a 0) (deriv (deriv a) 0) := by
  have ha₁ : ContDiffAt ℝ 1 a 0 := ha.of_le (by simp)
  have hF₁ : ContDiffAt ℝ 1 F (a 0) := hF.of_le (by simp)
  have he : deriv (fun t => F (a t)) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ F (a t) (deriv a t) := by
    filter_upwards [ha₁.eventually (by simp),
      ha.continuousAt.eventually (hF₁.eventually (by simp))] with r hr hs
    exact ((hs.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _
      (hr.differentiableAt one_ne_zero).hasDerivAt).deriv
  have hf := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hd := (ha.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  rw [twice,he.deriv_eq]
  exact ((hf.hasFDerivAt.comp_hasDerivAt _ (ha₁.differentiableAt one_ne_zero).hasDerivAt
    ).clm_apply hd.hasDerivAt).deriv

theorem twice_entry {A : ℝ → Entries n} (ha : ContDiffAt ℝ ∞ A 0) (i j) :
    deriv (deriv A) 0 i j = twice (fun t => A t i j) := by
  have h₁ : ContDiffAt ℝ 1 A 0 := ha.of_le (by simp)
  have he : deriv (fun t => A t i j) =ᶠ[𝓝 (0 : ℝ)] fun t => deriv A t i j := by
    filter_upwards [h₁.eventually (by simp)] with r hr
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (hr.differentiableAt one_ne_zero).hasDerivAt i) j).deriv
  rw [twice,he.deriv_eq]
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp
    ((ha.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt i) j).deriv.symm

theorem twice_congr {f g : ℝ → ℝ} (he : f =ᶠ[𝓝 (0 : ℝ)] g) : twice f = twice g :=
  (he.deriv (𝕜 := ℝ)).deriv_eq

end ChristoffelMinkowski.GuanMa
