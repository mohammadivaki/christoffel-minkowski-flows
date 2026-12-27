module

public import ChristoffelMinkowski.BellmanPlanes
public import ChristoffelMinkowski.AndrewsTimeEquation

/-!
# Finite differences on a centred chart

The chart consists of unit rays through an affine tangent plane.
Distances between directions are controlled by the length of the
increment on that plane. The second derivative of the degree zero
extension decreases along each unit ray.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

open RadialSlice

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {u y : Directions n} {v w : Ambient n} {P : Continuation.Bounds} {e : Basis n}


variable {I : Set ℝ} {C τ : ℝ} {x : Fin n → ℝ}

theorem point_lower (he : Newton.Frame y.val (e y)) (x : Fin n → ℝ) :
    1 ≤ ‖point e y x‖ := by
  have hh := real_inner_le_norm y.val (point e y x)
  rwa [point_orthogonal he,norm_eq_of_mem_sphere,one_mul] at hh

theorem shift_dist (he : Newton.Frame y.val (e y)) (i : Fin n) (r s : ℝ) :
    dist (point e y (r • Continuation.direction i)) (point e y (s • Continuation.direction i)) =
      dist r s := by
  rw [AndrewsTime.shift,AndrewsTime.shift,dist_add_left,dist_eq_norm,← sub_smul,
    norm_smul,he.norm_dir,mul_one,dist_eq_norm]

theorem map_dist (he : Newton.Frame y.val (e y)) (i : Fin n) (r s : ℝ) :
    dist (shifted (map e) y i r) (shifted (map e) y i s) ≤ 2 * dist r s := by
  let p := point e y (r • Continuation.direction i)
  let q := point e y (s • Continuation.direction i)
  let u := directionOf p
  let v := directionOf q
  change dist u.val v.val ≤ _
  rw [dist_eq_norm,← shift_dist he i]
  have hp : 1 ≤ ‖p‖ := point_lower he _
  have hx : ‖p‖ • (u.val - v.val) = (p-q) + (‖q‖ - ‖p‖) • v.val := by
    rw [smul_sub,sub_smul,show ‖p‖ • u.val = p from norm_smul_directionOf _,
      show ‖q‖ • v.val = q from norm_smul_directionOf _]
    abel
  refine (le_mul_of_one_le_left (norm_nonneg _) hp).trans ?_
  rw [← norm_smul_of_nonneg (norm_nonneg p),hx,two_mul,dist_eq_norm]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,abs_sub_comm]
  exact abs_norm_sub_norm_le _ _

@[simp] theorem shifted_zero (e : Basis n) (y : Directions n) (i : Fin n) :
    shifted (map e) y i 0 = y := by simp [shifted]

theorem near_center (he : Newton.Frame y.val (e y)) (i : Fin n) (τ : ℝ) :
    dist (shifted (map e) y i τ) y ≤ 2 * |τ| := by
  simpa only [shifted_zero,Real.dist_eq,sub_zero] using map_dist he i τ 0

theorem point_dist (he : Newton.Frame y.val (e y)) (i : Fin n) (τ : ℝ) :
    dist ‖point e y (τ • Continuation.direction i)‖ 1 ≤ |τ| := by
  have hh := dist_norm_norm_le (point e y (τ • Continuation.direction i))
    (point e y ((0:ℝ) • Continuation.direction i))
  rw [← dist_eq_norm,shift_dist he,zero_smul,point_zero,norm_eq_of_mem_sphere,Real.dist_eq τ,sub_zero] at hh
  exact hh

theorem transport_denominator {Y u N : Ambient n} (hu : 0 < ⟪u,N⟫)
    (hn : ‖N‖ = 1) (hd : dist u Y ≤ 1/2) : 1 + ⟪Y,N⟫ ≠ 0 := by
  have hh := real_inner_le_norm (u-Y) N
  rw [inner_sub_left,hn,mul_one,← dist_eq_norm] at hh
  linarith only [hu,hh,hd]

theorem chartShape_shifted (g : Geometry k φ P W z t) (he : Newton.Frame y.val (e y))
    (i : Fin n) (hτ : |τ| ≤ 1/4) :
    let x := τ • Continuation.direction i
    chartShape W z t e y x (chartHessian W z t e y x) ∈ cone P.ε n ∧
    matrixSpeed k (chartShape W z t e y x (chartHessian W z t e y x)) =
      speedF k W t (label W z t (map e y x)) := by
  apply chartShape_admissible g.regular g.solves g.pinching he
  exact transport_denominator (g.regular.angle _) (norm_eq_of_mem_sphere _)
    ((near_center he i τ).trans (by linarith only [hτ]))

theorem chartHessian_bound (h : Regular W z t) (he : Newton.Frame y.val (e y))
    (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C) (x : Fin n → ℝ) :
    ‖chartHessian W z t e y x‖ ≤ C := by
  let u := map e y x
  let d := ‖point e y x‖
  have hd : 1 ≤ d := point_lower he _
  have hn := tube_ne (tube_sphere n u.prop)
  let H := fderiv ℝ (fderiv ℝ (radius W z t)) u.val
  have hc : ‖H‖ ≤ C := by
    have hh := (hj u).2
    rw [mem_closedBall,dist_zero_right (E := Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)] at hh
    exact hh
  have hC := (norm_nonneg H).trans hc
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i => (pi_norm_le_iff_of_nonneg hC).mpr fun j => ?_
  have hq : chartHessian W z t e y x i j = d⁻¹ ^ 2 * H (e y i) (e y j) := by
    have hh := (regular_rays h).second hn (zero_lt_one.trans_le hd) (e y i) (e y j)
    rw [show d • u.val = point e y x from norm_smul_directionOf _] at hh
    exact hh
  rw [hq,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd))).trans ?_
  exact (H.le_opNorm₂ _ _).trans (by rwa [he.norm_dir,he.norm_dir,mul_one,mul_one])

theorem quotient (h : ∀ s ∈ I, Regular W z s) (ht : t ∈ I)
    (he : Newton.Frame y.val (e y)) (i : Fin n) (hτ : τ ≠ 0) :
    quotientHessian (graph h) (map e) t y i τ =
      τ⁻¹ • (chartHessian W z t e y (τ • Continuation.direction i) - chartHessian W z t e y 0) := by
  rw [eq_inv_smul_iff₀ hτ]
  funext j l
  rw [AndrewsTime.difference_entry he (radiallyConstant h) ht i j l hτ,
    Pi.sub_apply,Pi.sub_apply,chartHessian,chartHessian,AndrewsTime.shift,point_zero]
  rfl

def remainder (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (e : Basis n) (y : Directions n)
    (i : Fin n) (τ : ℝ) : Mat n :=
  let x := τ • Continuation.direction i
  let H := chartHessian W z t e y x
  τ⁻¹ • (chartShape W z t e y x H - chartShape W z t e y 0 H)

theorem decomposition (h : ∀ s ∈ I, Regular W z s) (ht : t ∈ I)
    (he : Newton.Frame y.val (e y)) (i : Fin n) (hτ : τ ≠ 0) :
    let x := τ • Continuation.direction i
    τ⁻¹ • (chartShape W z t e y x (chartHessian W z t e y x) -
      chartShape W z t e y 0 (chartHessian W z t e y 0)) =
    remainder W z t e y i τ - chartLeading W z t e y (quotientHessian (graph h) (map e) t y i τ) := by
  dsimp only [remainder]
  rw [quotient h ht he i hτ,map_smul,← smul_sub]
  congr 1
  rw [sub_eq_add_neg (_ - _),← chartShape_sub]
  abel

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
