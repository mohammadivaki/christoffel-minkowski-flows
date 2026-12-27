module

public import ChristoffelMinkowski.TraceControlSpectral

/-!
# Translation and the first moment

The trace of each support Hessian has zero first moment.
Consequently any linear function can be subtracted from the support
difference in the mixed term of the identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.AFJ

open Homotopy NewtonInequality

variable {n : ℕ} {B D : WeakLimit.Support (Ambient n) n}

namespace Trace

variable {z : Ambient n}

theorem moment (hB : B.Strict) (z : Ambient n) :
    (∫ u : Directions n, ⟪z,u.val⟫ * pk 1 (B.radii u) ∂area n) = 0 := by
  classical
  let φ := fun x : Ambient n => if h : x ∈ sphere (0 : Ambient n) 1 then
    pk 1 (B.radii ⟨x,h⟩) else 0
  have he : B.Solves 1 φ := fun u => by simp [φ]
  have h := first_moment (by decide : 0 < 1) hB he
  have hc : Continuous (fun u : Directions n => pk 1 (B.radii u) • u.val) :=
    ((continuous_pk 1).comp B.continuous_radii).smul continuous_subtypeVal
  have hi := hc.integrable_of_hasCompactSupport (μ := area n) (HasCompactSupport.of_compactSpace _)
  have hz : (∫ u : Directions n, pk 1 (B.radii u) • u.val ∂area n) = 0 := by
    simpa [φ] using h
  have hh := integral_inner (𝕜 := ℝ) hi z
  rw [hz,inner_zero_right] at hh
  simpa only [real_inner_smul_right,mul_comm (pk 1 _)] using hh

theorem linear_cont (z : Ambient n) :
    Continuous (fun u : Directions n => ⟪z,u.val⟫) :=
  continuous_const.inner continuous_subtypeVal

def residual (B D : WeakLimit.Support (Ambient n) n) (z : Ambient n) (u : Directions n) :=
  support B D u - ⟪z,u.val⟫

theorem residual_cont (B D : WeakLimit.Support (Ambient n) n) (z : Ambient n) :
    Continuous (residual B D z) :=
  (support_cont B D).sub (linear_cont z)

theorem moment_diff (hB : B.Strict) (hD : D.Strict) (z : Ambient n) :
    (∫ u : Directions n, ⟪z,u.val⟫ * diff B D u ∂area n) = 0 := by
  have hi (A : WeakLimit.Support (Ambient n) n) :
      Integrable (fun u : Directions n => ⟪z,u.val⟫ * pk 1 (A.radii u)) (area n) :=
    integrable_cont _ ((linear_cont z).mul ((continuous_pk 1).comp A.continuous_radii))
  simp only [diff,mul_sub]
  rw [integral_sub (hi B) (hi D),moment hB z,moment hD z,sub_zero]

theorem translated (hB : B.Strict) (hD : D.Strict) (z : Ambient n) :
    (∫ u, energy B D u ∂area n) = (∫ u, diff B D u ^ 2 ∂area n) -
      ((n:ℝ)-1) * ∫ u, residual B D z u * diff B D u ∂area n := by
  have hi : Integrable (fun u => support B D u * diff B D u) (area n) :=
    integrable_cont _ ((support_cont B D).mul (diff_cont B D))
  have hj : Integrable (fun u : Directions n => ⟪z,u.val⟫ * diff B D u) (area n) :=
    integrable_cont _ ((linear_cont z).mul (diff_cont B D))
  have he : (∫ u, residual B D z u * diff B D u ∂area n) =
      ∫ u, support B D u * diff B D u ∂area n := by
    simp only [residual,sub_mul]
    rw [integral_sub hi hj,moment_diff hB hD z,sub_zero]
  rw [he,identity]

theorem residual_sq (B D : WeakLimit.Support (Ambient n) n) (z : Ambient n) (u : Directions n) :
    residual B D z u ^ 2 ≤ ‖gauss B D u.val - z‖ ^ 2 := by
  have hh := abs_real_inner_le_norm (gauss B D u.val - z) u.val
  rw [inner_sub_left,gauss_inner,norm_eq_of_mem_sphere,mul_one] at hh
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hh 2)

theorem absorb (hn : 0 < n) (hB : B.Strict) (hD : D.Strict)
    (he : (n:ℝ) * (∫ u : Directions n, ‖gauss B D u.val - z‖ ^ 2 ∂area n) ≤
      ∫ u, energy B D u ∂area n) :
    (∫ u, residual B D z u ^ 2 ∂area n) ≤ ∫ u, diff B D u ^ 2 ∂area n := by
  have hf := residual_cont B D z
  have hg := diff_cont B D
  have hi : Integrable (fun u => residual B D z u ^ 2) (area n) := integrable_cont _ (hf.pow 2)
  have hj : Integrable (fun u => diff B D u ^ 2) (area n) := integrable_cont _ (hg.pow 2)
  have hm : Integrable (fun u => residual B D z u * diff B D u) (area n) :=
    integrable_cont _ (hf.mul hg)
  have hh : Integrable (fun u : Directions n => ‖gauss B D u.val - z‖ ^ 2) (area n) :=
    integrable_cont _ (((gauss_cont B D).sub continuous_const).norm.pow 2)
  have hp := (mul_le_mul_of_nonneg_left (integral_mono hi hh (residual_sq B D z))
    (Nat.cast_nonneg n)).trans he
  rw [translated hB hD z] at hp
  have ha : 0 ≤ ∫ u, (residual B D z u ^ 2 + diff B D u ^ 2) +
      2 * (residual B D z u * diff B D u) ∂area n :=
    integral_nonneg fun u => (sq_nonneg (residual B D z u + diff B D u)).trans_eq (by ring)
  have hs : Integrable (fun u => residual B D z u ^ 2 + diff B D u ^ 2) (area n) := hi.add hj
  rw [integral_add hs (hm.const_mul _),integral_add hi hj,integral_const_mul] at ha
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
  linarith only [hp,mul_nonneg (sub_nonneg.mpr h₀) ha]

end Trace
end ChristoffelMinkowski.Spherical.AFJ
