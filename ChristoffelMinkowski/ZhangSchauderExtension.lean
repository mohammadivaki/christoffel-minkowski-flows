module

public import ChristoffelMinkowski.ZhangSchauderHom
public import ChristoffelMinkowski.SchauderRays
public import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localizing the equation to balls about the sphere

The coefficients extend with degree zero and the right side with degree
$-1$. On each ball of radius $1/2$ centered on the sphere their Hölder
bounds are uniform in the center.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n : ℕ} {α lam Lam M L : ℝ} {g : Ambient n → ℝ} {A : Directions n → Mat n}

namespace Schauder

open Continuation

variable {u : Directions n} {x y : Ambient n}

theorem mem_tube (hx : x ∈ ball u.val (1/2 : ℝ)) : x ∈ tube n := by
  have h := abs_norm_sub_norm_le x u.val
  rw [← dist_eq_norm, norm_eq_of_mem_sphere u] at h
  have hh := abs_lt.mp (h.trans_lt (mem_ball.mp hx))
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem regular_on (hg : Regular g) (u : Directions n) :
    ContDiffOn ℝ 2 g (ball u.val (1/2 : ℝ)) :=
  fun _ hx => (hg.c2 _ (tube_ne (mem_tube hx))).contDiffWithinAt

theorem value_on (hg : Regular g)
    (hv : ∀ u : Directions n, ‖g u.val‖ ≤ L)
    (hx : x ∈ ball u.val (1/2 : ℝ)) : ‖g x‖ ≤ 2 * L := by
  have h := hg.hom ‖x‖ (norm_nonneg _) (directionOf x).val
  rw [norm_smul_directionOf] at h
  rw [h, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul (mem_tube hx).2.le (hv _) (norm_nonneg _) zero_le_two

def coeff (A : Directions n → Mat n) (x : Ambient n) := A (directionOf x)

theorem elliptic (he : UniformlyEllipticOn univ A lam Lam) (u : Directions n) :
    UniformlyEllipticOn (ball u.val (1/2 : ℝ)) (coeff A) lam Lam := by
  obtain ⟨h, h', he⟩ := uniformlyEllipticOn_iff.mp he
  exact uniformlyEllipticOn_iff.mpr ⟨h, h', fun x _ => he (mem_univ (directionOf x))⟩

theorem radial_holder {E : Type*} [NormedAddCommGroup E] {p : Directions n → E}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hL : 0 ≤ L) (hp : Control α L p)
    (hx : x ∈ tube n) (y : Ambient n) :
    ‖p (directionOf x) - p (directionOf y)‖ ≤ 4 * L * dist x y ^ α := by
  have hd := Radial.Expansion.directions hx y
  rw [Subtype.dist_eq, dist_eq_norm (directionOf x).val] at hd
  refine (hp.holder _ _).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hd hα) hL).trans ?_)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) dist_nonneg, ← mul_assoc, mul_comm L]
  have h4 : (4 : ℝ) ^ α ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hα1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hL)
    (Real.rpow_nonneg dist_nonneg _)

theorem coeff_holder (hα : 0 ≤ α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (hA : Control α M A)
    (u : Directions n) (i j : Fin (n+1)) :
    HolderOnWith (4 * M).toNNReal α.toNNReal (fun x => coeff A x i j)
      (ball u.val (1/2 : ℝ)) := by
  refine HolderOnWith.of_dist_le fun x hx y _ => ?_
  rw [Real.coe_toNNReal (4 * M) (by positivity), Real.coe_toNNReal α hα, dist_eq_norm]
  exact (Matrix.norm_apply_le_norm (A (directionOf x) - A (directionOf y))
    (i := i) (j := j)).trans (radial_holder hα hα1 hM hA (mem_tube hx) y)

theorem inv_norm (hx : x ∈ tube n) : ‖x‖⁻¹ ≤ 2 := by
  have hh : (1 / 2 : ℝ) < ‖x‖ := hx.1
  rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (tube_ne hx))]
  linarith

theorem inv_holder (hα1 : α ≤ 1) (hx : x ∈ ball u.val (1/2 : ℝ))
    (hy : y ∈ ball u.val (1/2 : ℝ)) :
    |‖x‖⁻¹ - ‖y‖⁻¹| ≤ 4 * dist x y ^ α := by
  have hx' := mem_tube hx
  have hy' := mem_tube hy
  have hd : dist x y ≤ 1 := by
    linarith [dist_triangle_right x y u.val, mem_ball.mp hx, mem_ball.mp hy]
  rw [inv_sub_inv' (norm_ne_zero_iff.mpr (tube_ne hx')) (norm_ne_zero_iff.mpr (tube_ne hy')),
    abs_mul, abs_mul, abs_sub_comm, abs_inv, abs_inv, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _)]
  have he : |‖x‖ - ‖y‖| ≤ dist x y ^ α :=
    (abs_norm_sub_norm_le x y).trans ((dist_eq_norm x y).ge.trans
      (Real.self_le_rpow_of_le_one dist_nonneg hd hα1))
  calc
    _ ≤ 2 * dist x y ^ α * 2 := mul_le_mul
      (mul_le_mul (inv_norm hx') he (abs_nonneg _) zero_le_two)
      (inv_norm hy') (by positivity) (by positivity)
    _ = _ := by ring

/-- The linear operator on the sphere. -/
def rhs (A : Directions n → Mat n) (g : Ambient n → ℝ) (u : Directions n) :=
  ∑ i, ∑ j, A u i j * hessianMatrix g u.val i j

/-- Its homogeneous extension of degree $-1$. -/
def applied (A : Directions n → Mat n) (g : Ambient n → ℝ) (x : Ambient n) :=
  ∑ i, ∑ j, coeff A x i j * hessianMatrix g x i j

theorem applied_eq (A : Directions n → Mat n) (hg : Regular g) (hx : x ≠ 0) :
    applied A g x = ‖x‖⁻¹ * rhs A g (directionOf x) := by
  have hd := hg.hessianMatrix_smul (x := (directionOf x).val)
    (norm_ne_zero_iff.mp (by simp)) (norm_pos_iff.mpr hx)
  rw [norm_smul_directionOf] at hd
  simp only [applied, coeff, hd, rhs, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem applied_holder (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hg : Regular g) (hL : 0 ≤ L) (h : Control α L (rhs A g)) (u : Directions n) :
    HolderOnWith (12 * L).toNNReal α.toNNReal (applied A g) (ball u.val (1/2 : ℝ)) := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [Real.coe_toNNReal (12 * L) (by positivity), Real.coe_toNNReal α hα, Real.dist_eq,
    applied_eq A hg (tube_ne (mem_tube hx)), applied_eq A hg (tube_ne (mem_tube hy))]
  let p := rhs A g
  have hr := radial_holder hα hα1 hL h (mem_tube hx) y
  have he : ‖x‖⁻¹ * p (directionOf x) - ‖y‖⁻¹ * p (directionOf y) =
      ‖x‖⁻¹ * (p (directionOf x) - p (directionOf y)) +
        (‖x‖⁻¹ - ‖y‖⁻¹) * p (directionOf y) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  have h₁ := mul_le_mul (inv_norm (mem_tube hx)) hr (norm_nonneg _) zero_le_two
  have h₂ := mul_le_mul (inv_holder hα1 hx hy) (h.bound (directionOf y))
    (norm_nonneg _) (by positivity)
  rw [Real.norm_eq_abs] at h₁ h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Schauder
end ChristoffelMinkowski.Zhang

