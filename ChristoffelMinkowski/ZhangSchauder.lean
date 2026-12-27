module

public import ChristoffelMinkowski.ZhangSchauderRecovery
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import Mathlib.Tactic.Ring

/-!
# The Schauder estimate for homogeneous functions

We apply the scaled interior Schauder estimate on Euclidean balls of
radius $1/2$ about the sphere. The homogeneous extension transfers both
the ellipticity and the Hölder estimates to these balls. The estimate
depends on the uniform norm of $g$ and the Hölder norm of the equation.
No a priori Hölder estimate on $D^2g$ is needed.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n : ℕ} {α lam Lam M L : ℝ} {g : Ambient n → ℝ} {A : Directions n → Mat n}

namespace Schauder

private theorem zero_holder {E : Type*} [NormedAddCommGroup E]
    (s : Set (Ambient n)) (α : ℝ≥0) : HolderOnWith 0 α (fun _ => (0 : E)) s :=
  HolderOnWith.of_dist_le fun _ _ _ _ => by simp

/-- Uniform local Hölder seminorm of the Euclidean Hessian. -/
theorem local_estimate (n : ℕ) (hα : 0 < α) (hα1 : α < 1)
    (lam Lam : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Directions n → Mat n} {g : Ambient n → ℝ} {L : ℝ},
      Control α M A → UniformlyEllipticOn univ A lam Lam → Regular g → 0 ≤ L →
      (∀ u : Directions n, ‖g u.val‖ ≤ L) →
      Control α L (rhs A g) →
      ∀ u : Directions n, HolderOnWith (C * L).toNNReal α.toNNReal
        (iteratedFDeriv ℝ 2 g) (closedBall u.val (1/4 : ℝ)) := by
  have ha : 0 < α.toNNReal := Real.toNNReal_pos.mpr hα
  have ha' : α.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hα.le, NNReal.coe_one]
    exact hα1
  obtain ⟨C, hC, hmain⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := n) ha ha' lam Lam (4*M).toNNReal
  let D := C * ((1/4 : ℝ) ^ (-(2 + α)) * 2 + 12)
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro A g L hA he hg hL hv hr u
  have hx : (2 * (1/4 : ℝ)) = 1/2 := by norm_num
  have hscale : ((4*M).toNNReal : ℝ) * (1/4 : ℝ) ^ (α.toNNReal : ℝ) ≤
      ((4*M).toNNReal : ℝ) :=
    mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
  have hs : UniformlyEllipticOn (ball u.val (2*(1/4 : ℝ))) (coeff A) lam Lam := by
    rw [hx]; exact elliptic he u
  have hu : ∀ x ∈ ball u.val (2*(1/4 : ℝ)), |g x| ≤ ((2*L).toNNReal : ℝ) := by
    rw [hx, Real.coe_toNNReal _ (by positivity)]
    intro x h
    simpa only [Real.norm_eq_abs] using value_on hg hv h
  have hop :
      HolderOnWith (12*L).toNNReal α.toNNReal (fun x =>
        ∑ i, ∑ j, coeff A x i j • fderiv ℝ (fderiv ℝ g) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ g x 0 + 0 * g x) (ball u.val (2*(1/4 : ℝ))) := by
    have hh := applied_holder hα.le hα1.le hg hL hr u
    unfold applied at hh
    simpa only [hx, map_zero, zero_mul, add_zero, smul_eq_mul, hessianMatrix_apply] using hh
  have h := hmain (b := fun _ => 0) (c := fun _ => 0) (Mb := 0) (Mc := 0)
    (by norm_num : (0 : ℝ) < 1/4) hs
    (by rw [hx]; exact coeff_holder hα.le hα1.le hM hA u) hscale
    (zero_holder _ _) (fun _ _ => by simp) (by simp) (by simp)
    (zero_holder _ _) (fun _ _ => by simp) (by simp) (by simp)
    (by rw [hx]; exact regular_on hg u) hu hop
  rw [Real.coe_toNNReal α hα.le, Real.coe_toNNReal (2*L) (by positivity),
    Real.coe_toNNReal (12*L) (by positivity),
    show C * ((1/4 : ℝ) ^ (-(2 + α)) * (2*L) + (12*L)) = D * L by unfold D; ring] at h
  exact h

end Schauder

/-- Global $C^{2,\alpha}$ estimate on the sphere for degree-one extensions.
The same constant applies to every admissible coefficient field. -/
theorem schauder (_hn : 0 < n) (hα : 0 < α) (hα1 : α < 1)
    (_hlam : 0 < lam) (_hLam : 0 < Lam) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Directions n → Mat n} {g : Ambient n → ℝ} {L : ℝ},
      Control α M A → UniformlyEllipticOn univ A lam Lam → Regular g → 0 ≤ L →
      (∀ u : Directions n, ‖g u.val‖ ≤ L) →
      Control α L (fun u => ∑ i, ∑ j, A u i j * hessianMatrix g u.val i j) →
      Bound α (C * L) g := by
  obtain ⟨C, hC, h⟩ := Schauder.local_estimate n hα hα1 lam Lam hM.le
  refine ⟨8 * (256 + 3*C), by positivity, ?_⟩
  intro A g L hA he hg hL hv hr
  exact Schauder.recover hα.le hα1.le hC hL hg hv (h hA he hg hL hv hr)

end ChristoffelMinkowski.Zhang

