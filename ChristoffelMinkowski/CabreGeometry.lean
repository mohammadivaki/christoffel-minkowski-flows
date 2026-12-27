module

public import ChristoffelMinkowski.CabreEstimate
public import ChristoffelMinkowski.BellmanUniform
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Extension of (6.4) to a neighborhood of a direction

The radius is constant on rays. We work on the closed ball of radius
1/8 around a unit vector. On this ball the radial projection is
Lipschitz and the Hessian is bounded by the spherical bound multiplied
by four.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular

open Spherical Pinching TauCeti.PDE ChristoffelMinkowski.Parabolic
open RadialSlice FirstOrder

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
    {u y : Directions n} {p q v X N : Ambient n} {P : Continuation.Bounds}
    {a b : Fin n → Ambient n} {I : Set ℝ} {l L U B C K H β : ℝ}


abbrev Form (n : ℕ) := Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ

def patch (y : Directions n) := closedBall y.val (1/8)

theorem sizes (hp : p ∈ patch y) : ‖p‖ ∈ Icc (1/2 : ℝ) 2 := by
  have he := dist_norm_norm_le p y.val
  rw [norm_eq_of_mem_sphere,Real.dist_eq,abs_le,← dist_eq_norm] at he
  exact ⟨by linarith [mem_closedBall.mp hp,he.1],by linarith [mem_closedBall.mp hp,he.2]⟩

theorem positive (hp : p ∈ patch y) : 0 < ‖p‖ :=
  (by norm_num : (0:ℝ) < 1/2).trans_le (sizes hp).1

theorem ne (hp : p ∈ patch y) : p ≠ 0 := norm_pos_iff.mp (positive hp)

theorem directions (hp : p ∈ patch y) (q : Ambient n) :
    dist (directionOf p) (directionOf q) ≤ 4 * dist p q := by
  let u := directionOf p
  let v := directionOf q
  have he : ‖p‖ • (u.val-v.val) = (p-q) + (‖q‖ - ‖p‖) • v.val := by
    rw [smul_sub,sub_smul,show ‖p‖ • u.val = p from norm_smul_directionOf _,
      show ‖q‖ • v.val = q from norm_smul_directionOf _]
    abel
  have hi := norm_add_le (p-q) ((‖q‖ - ‖p‖) • v.val)
  rw [← he,norm_smul_of_nonneg (norm_nonneg p),norm_smul,norm_eq_of_mem_sphere,mul_one,
    Real.norm_eq_abs,abs_sub_comm] at hi
  change dist u.val v.val ≤ _
  rw [dist_eq_norm,dist_eq_norm]
  linarith [abs_norm_sub_norm_le p q,mul_le_mul_of_nonneg_right (sizes hp).1
    (norm_nonneg (u.val-v.val))]

theorem near (hp : p ∈ patch y) : dist (directionOf p).val y.val ≤ 1/2 := by
  have he := directions hp y.val
  rw [direction_unit] at he
  exact he.trans (by linarith [mem_closedBall.mp hp])

theorem small_dist (hp : p ∈ patch y) (hq : q ∈ patch y) : dist p q ≤ 1 := by
  linarith [dist_triangle_right p q y.val,mem_closedBall.mp hp,mem_closedBall.mp hq]

def Hess (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (p : Ambient n) : Form n :=
  fderiv ℝ (fderiv ℝ (radius W z t)) p

theorem hess_scale (h : Regular W z t) (hp : p ∈ patch y) :
    Hess W z t p = (‖p‖⁻¹ ^ 2) • Hess W z t (directionOf p).val := by
  ext v w
  have he := (regular_rays h).second (tube_ne (tube_sphere n (directionOf p).prop))
    (positive hp) v w
  rw [norm_smul_directionOf] at he
  exact he

theorem hess_radial (h : Regular W z t) (hp : p ∈ patch y) :
    Hess W z t p (directionOf p).val (directionOf p).val = 0 := by
  have hu := tube_ne (tube_sphere n (directionOf p).prop)
  rw [hess_scale h hp]
  simp only [Hess,smul_apply,smul_eq_mul,(regular_rays h).mixed hu,(regular_rays h).radial hu,
    neg_zero,mul_zero]

theorem hess_bound (h : Regular W z t) (hp : p ∈ patch y)
    (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C) :
    ‖Hess W z t p‖ ≤ 4 * C := by
  have hi : ‖Hess W z t (directionOf p).val‖ ≤ C := by
    have := (hj (directionOf p)).2
    rwa [mem_closedBall,dist_zero_right (E := Form n)] at this
  have hu : ‖p‖⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (positive hp)]
    linarith [(sizes hp).1]
  have hC := (norm_nonneg (Hess W z t (directionOf p).val)).trans hi
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  have hb := ContinuousLinearMap.le_of_opNorm_le _
    (ContinuousLinearMap.le_of_opNorm_le _ hi v) w
  rw [hw,hv,mul_one,mul_one] at hb
  rw [hess_scale h hp,smul_apply,smul_apply,smul_eq_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (by nlinarith [inv_nonneg.mpr (norm_nonneg p)]) hb (norm_nonneg _) (by norm_num)

theorem form_bound {A : Form n} (hA : ‖A‖ ≤ H) (v w : Ambient n) :
    |A v w| ≤ H * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_of_opNorm_le _ (ContinuousLinearMap.le_of_opNorm_le _ hA _) _

theorem radial_bound (h : Regular W z t) (hp : p ∈ patch y) (hq : q ∈ patch y)
    (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C) :
    |Hess W z t q (directionOf p).val (directionOf p).val| ≤ 32 * C * dist p q := by
  let u := (directionOf p).val
  let v := (directionOf q).val
  have ha := hess_bound h hq hj
  have he : Hess W z t q u u = Hess W z t q (u-v) u + Hess W z t q v (u-v) := by
    have hz : Hess W z t q v v = 0 := hess_radial h hq
    rw [map_sub,sub_apply,map_sub,hz]
    ring
  have h₁ := form_bound ha (u-v) u
  have h₂ := form_bound ha v (u-v)
  have h₃ : ‖u-v‖ ≤ 4 * dist p q := by rw [← dist_eq_norm]; exact directions hp _
  rw [show ‖u‖ = 1 from norm_eq_of_mem_sphere _] at h₁
  rw [show ‖v‖ = 1 from norm_eq_of_mem_sphere _] at h₂
  rw [he]
  apply (abs_add_le _ _).trans
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ ((norm_nonneg (Hess W z t q)).trans ha)]

end ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular
