module

public import ChristoffelMinkowski.ZhangSchauderExtension
public import TauCeti.Analysis.Holder.Interpolation
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the spherical $C^{2,\alpha}$ norm

The local estimate controls the oscillation of the Hessian on balls of
radius $1/4$. Interpolation at scale $1/8$ bounds the first and second
derivatives at the center. For points of the sphere at distance at least
$1/4$, the uniform Hessian bound controls their Hölder quotient.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n : ℕ} {α lam Lam M L : ℝ} {g : Ambient n → ℝ} {A : Directions n → Mat n}

namespace Schauder

variable {x y : Ambient n} {C : ℝ}

private theorem bilinear_le (B : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
    (i j : Fin (n+1)) :
    ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ ‖B‖ := by
  have he (v w : Ambient n) :=
    ContinuousLinearMap.le_of_opNorm_le _ (B.le_opNorm v) w
  simpa only [PiLp.norm_single, norm_one, mul_one] using
    he (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem hessian_le (g : Ambient n → ℝ) (x : Ambient n) :
    ‖hessianMatrix g x‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => ?_
  rw [hessianMatrix_apply]
  exact bilinear_le _ i j

theorem hessian_sub_le (g : Ambient n → ℝ) (x y : Ambient n) :
    ‖hessianMatrix g x - hessianMatrix g y‖ ≤
      ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ := by
  rw [← TauCeti.norm_fderiv_fderiv_sub]
  refine (Matrix.norm_le_iff (norm_nonneg
    (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y))).mpr fun i j => ?_
  rw [Matrix.sub_apply, hessianMatrix_apply, hessianMatrix_apply]
  exact bilinear_le (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y) i j

variable (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hg : Regular g) (hv : ∀ u : Directions n, ‖g u.val‖ ≤ L)
    (hloc : ∀ u : Directions n, HolderOnWith (C * L).toNNReal α.toNNReal
      (iteratedFDeriv ℝ 2 g) (closedBall u.val (1/4 : ℝ)))

include hα hC hL hg hv hloc in
theorem interpolate (u : Directions n) :
    ‖fderiv ℝ g u.val‖ ≤ (256 + 3*C) * L ∧
    ‖hessianMatrix g u.val‖ ≤ (256 + 3*C) * L := by
  have he : (0 : ℝ) < 1 / 8 := by norm_num
  have hs : closedBall u.val (1/4 : ℝ) ⊆ ball u.val (1/2 : ℝ) :=
    closedBall_subset_ball (by norm_num)
  have hm : ∀ y ∈ closedBall u.val (1/4 : ℝ), ‖g y‖ ≤ 2 * L :=
    fun _ hy => value_on hg hv (hs hy)
  have h₁ := (hloc u).norm_fderiv_le_of_contDiffOn isOpen_ball (regular_on hg u) hs hm he
    (closedBall_subset_closedBall (by norm_num : (1/8 : ℝ) ≤ 1/4))
  have h₂ := (hloc u).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball (regular_on hg u) hs hm he
    (closedBall_subset_closedBall (by norm_num : 2*(1/8 : ℝ) ≤ 1/4))
  have hp := mul_nonneg hC hL
  rw [Real.coe_toNNReal _ hp, Real.coe_toNNReal α hα] at h₁ h₂
  have hpow (z : ℝ) (hz : 0 ≤ z) : (1/8 : ℝ) ^ z ≤ 1 :=
    Real.rpow_le_one he.le (by norm_num) hz
  constructor
  · linarith only [h₁, mul_le_mul_of_nonneg_left (hpow (1+α) (by positivity)) hp, hp, hL]
  · refine (hessian_le g u.val).trans ?_
    rw [show 2 * (2 * L) / (1/8)^2 = 256 * L by ring] at h₂
    linarith only [h₂, mul_le_mul_of_nonneg_left (hpow α hα) (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hC) hL)]

include hα hα1 hC hL hg hv hloc in
theorem recover :
    Bound α (8 * (256 + 3*C) * L) g := by
  let K := 256 + 3*C
  have hK : 0 ≤ K := by unfold K; positivity
  have hK' : K * L ≤ 8 * K * L :=
    mul_le_mul_of_nonneg_right (by linarith) hL
  have hi := interpolate hα hC hL hg hv hloc
  refine ⟨hg, fun u => (hv u).trans ?_, fun u => (hi u).1.trans hK',
    ⟨fun u => (hi u).2.trans hK', fun u v => ?_⟩⟩
  · exact (le_mul_of_one_le_left hL (show 1 ≤ K by unfold K; linarith)).trans hK'
  rw [← dist_eq_norm u.val]
  by_cases hd : dist u.val v.val ≤ 1/4
  · have hh := (hloc u).dist_le (mem_closedBall_self (by norm_num))
      (show v.val ∈ closedBall u.val (1/4 : ℝ) from mem_closedBall.mpr
        ((dist_comm _ _).le.trans hd))
    rw [dist_eq_norm (iteratedFDeriv ℝ 2 g u.val), Real.coe_toNNReal _ (mul_nonneg hC hL),
      Real.coe_toNNReal α hα] at hh
    refine (hessian_sub_le g u.val v.val).trans (hh.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hL) (Real.rpow_nonneg dist_nonneg _)
  · have hd' : (1/4 : ℝ) ≤ dist u.val v.val ^ α :=
      (Real.self_le_rpow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num) hα1).trans
        (Real.rpow_le_rpow (by norm_num) (le_of_not_ge hd) hα)
    refine (norm_sub_le _ _).trans ((add_le_add (hi u).2 (hi v).2).trans ?_)
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 8 * (256 + 3*C) * L))

end Schauder
end ChristoffelMinkowski.Zhang

