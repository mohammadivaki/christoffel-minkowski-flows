module

public import ChristoffelMinkowski.GuanMaReciprocal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Second derivative inequality for the reciprocal root

At a positive diagonal support Hessian D differentiate the curvature
speed along (D+tM)⁻¹. The Hessian of the speed contributes a nonpositive
term. The diagonal second derivatives of the inverse form yield the
quadratic correction in the minimum principle.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open Finset hiding diag
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Newton Pinching Evolution

variable {n k : ℕ} {x : Fin n → ℝ} {M : Entries n}

namespace Inverse

def line (x : Fin n → ℝ) (M : Entries n) (t : ℝ) : Sq n :=
  Matrix.of (diag x + t • M)

theorem line_smooth (x : Fin n → ℝ) (M : Entries n) : SmoothAt (line x M) := by
  intro i j
  change ContDiffAt ℝ ∞ (fun t : ℝ => diag x i j + t * M i j) 0
  fun_prop

theorem line_zero (x : Fin n → ℝ) (M : Entries n) : line x M 0 = Matrix.diagonal x := by
  ext i j
  simp [line,diag,Matrix.diagonal_apply]

theorem line_first (x : Fin n → ℝ) (M : Entries n) (i j) : first (line x M) i j = M i j := by
  have he : HasDerivAt (fun t => line x M t i j) (M i j) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℝ)).mul_const (M i j)).const_add (diag x i j))
  exact he.deriv

theorem line_second (x : Fin n → ℝ) (M : Entries n) (i j) : second (line x M) i j = 0 := by
  have he : deriv (fun t => line x M t i j) = fun _ => M i j := by
    funext t
    have hh : HasDerivAt (fun t => line x M t i j) (M i j) t := by
      simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (M i j)).const_add (diag x i j))
    exact hh.deriv
  rw [second,twice,he,deriv_const]

def invLine (x : Fin n → ℝ) (M : Entries n) (t : ℝ) : Entries n :=
  fun i j => ((line x M t)⁻¹ : Sq n) i j

theorem invLine_zero (hx : ∀ i, 0 < x i) (M : Entries n) :
    invLine x M 0 = diag x⁻¹ := by
  have hh := inv_zero hx (line_zero x M)
  rw [Pi.inv_apply] at hh
  funext i j
  rw [invLine,hh,Matrix.diagonal_apply]
  rfl

theorem invLine_smooth (hx : ∀ i, 0 < x i) (M : Entries n) :
    ContDiffAt ℝ ∞ (invLine x M) 0 :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    inv_smooth (line_smooth x M) (det_ne hx (line_zero x M)) i j

theorem invLine_symm (hx : ∀ i, 0 < x i) (hs : ∀ i j, M i j = M j i) (i j) :
    deriv (invLine x M) 0 i j = deriv (invLine x M) 0 j i := by
  have h := ((invLine_smooth hx M).differentiableAt (by simp)).hasDerivAt
  have hh (i j) : deriv (invLine x M) 0 i j = -M i j / (x i * x j) := by
    rw [← (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j).deriv]
    change first (line x M)⁻¹ i j = _
    rw [first_inv (line_smooth x M) hx (line_zero x M),line_first]
  rw [hh,hh,hs i j,mul_comm (x i)]

theorem invLine_second (hx : ∀ i, 0 < x i) (hs : ∀ i j, M i j = M j i) (i) :
    deriv (deriv (invLine x M)) 0 i i * x i ^ 2 = 2 * ∑ p, (M i p)^2 / x p := by
  rw [twice_entry (invLine_smooth hx M)]
  change second (line x M)⁻¹ i i * _ = _
  rw [second_inv (line_smooth x M) hx (line_zero x M) (by simp only [line_first]; exact hs),
    div_mul_cancel₀ _ (sq_pos_of_pos (hx i)).ne',line_second,sub_zero]
  simp only [line_first]

theorem speed_near (hkn : k ≤ n) (hx : ∀ i, 0 < x i) (hs : ∀ i j, M i j = M j i) :
    (fun t => matrixSpeed k (invLine x M t)) =ᶠ[𝓝 (0 : ℝ)]
    fun t => reciprocal k (diag x + t • M) := by
  let A := fun t : ℝ => diag x + t • M
  have ha : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
  have he (m : ℕ) (hm : m ≤ n) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < matrixPk m (A t) := by
    apply ((matrixPk_smooth m).continuous.comp ha).continuousAt.eventually_const_lt
    simpa only [Function.comp_apply,A,zero_smul,add_zero,matrixPk_diag] using pk_pos hm hx
  filter_upwards [he k hkn,he n le_rfl,(det_smooth (line_smooth x M)).continuousAt.eventually_ne
    (det_ne hx (line_zero x M))] with t ht ht' hd
  have hh (a b) : A t a b = A t b a := by
    simp only [A,Pi.add_apply,Pi.smul_apply,diag,smul_eq_mul,hs a b]
    by_cases h : a = b
    · simp [h]
    · simp [h,Ne.symm h]
  obtain ⟨P,hP⟩ := Spectral.of_symmetric (principalFrame k x 0 0 0 0) hh
  rw [hP.principal.matrixPk_eq] at ht
  rw [hP.principal.matrixPk_eq,pk_top] at ht'
  exact speed_inverse hkn hP.principal hd
    (fun i => prod_ne_zero_iff.mp ht'.ne' _ (mem_univ i)) ht

end Inverse

open Inverse

theorem inverse_test (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (hs : ∀ i j, M i j = M j i) :
    fderiv ℝ (fderiv ℝ (reciprocal k)) (diag x) M M ≤ scale k x *
      ∑ i, fderiv ℝ (pk k) x (Pi.single i 1) * (2 * ∑ p, (M i p)^2 / x p) := by
  let A := fun t : ℝ => diag x + t • M
  have ha : ContDiffAt ℝ ∞ A 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have he : A 0 = diag x := by simp [A]
  have had : deriv A = fun _ => M := by
    funext r
    have h : HasDerivAt A M r := by
      simpa only [one_smul] using! (((hasDerivAt_id' r).smul_const M).const_add (diag x))
    exact h.deriv
  have hi (i) : 0 < x⁻¹ i := inv_pos.mpr (hx i)
  have hf : ContDiffAt ℝ ∞ (matrixSpeed k) (invLine x M 0) := by
    rw [invLine_zero hx]
    exact matrixSpeed_smooth k hi
  have hg : ContDiffAt ℝ ∞ (reciprocal k) (A 0) := by
    rw [he]
    exact reciprocal_smooth (pk_pos hkn hx)
  have hh := twice_congr (speed_near hkn hx hs)
  rw [twice_comp hf (invLine_smooth hx M),twice_comp hg ha, invLine_zero hx,he,had,deriv_const,
    map_zero,add_zero,inverse_derivative hk hkn hx] at hh
  rw [← hh]
  refine (add_le_of_nonpos_left (speed_concave hk hkn hi (invLine_symm hx hs))).trans_eq ?_
  rw [derivative_sum]
  simp only [invLine_second hx hs]

end ChristoffelMinkowski.GuanMa
