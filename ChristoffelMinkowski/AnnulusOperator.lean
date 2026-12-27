module

public import ChristoffelMinkowski.AnnulusMatrix

/-!
# Lifting a linear equation on the round sphere

We identify the diagonal second derivatives by the same great circles
as in the definition of the equation. No regular choice of the
diagonalizing frame as the point varies is required.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Parabolic

open Spherical TauCeti.PDE Continuation.Radial

variable {n : ℕ} {u : Directions n} {t r l L B : ℝ}
    {w : ℝ → Directions n → ℝ} {g : ℝ → Ambient n → ℝ}

def angular (J : Continuation.RoundDerivatives w t u) (i : Fin n) := (J.e i).val

theorem angular_frame (J : Continuation.RoundDerivatives w t u) :
    Newton.Frame u.val (angular J) := TangentFrame.toNewton ⟨by simp,J.tangent,J.ortho⟩

theorem identify (J : Continuation.RoundDerivatives w t u) (hg : OnRays (g t))
    (hw : ∀ y, w t y = g t y.val) (i : Fin n) :
    J.grad i = fderiv ℝ (g t) u.val (angular J i) ∧
    J.hess i = fderiv ℝ (fderiv ℝ (g t)) u.val (angular J i) (angular J i) := by
  obtain ⟨p,hp,hp',hp''⟩ := J.spatial i
  obtain ⟨q,hq,hq',hq''⟩ := hg.circle u (J.e i) (J.tangent i)
  have he : p =ᶠ[𝓝 (0:ℝ)] q := by
    filter_upwards [hp',hq'] with r h₁ h₂
    simp only [hw] at h₁
    exact h₁.unique h₂
  exact ⟨hp.symm.trans (he.self_of_nhds.trans hq),hp''.unique (hq''.congr_of_eventuallyEq he)⟩

def symbol (J : Continuation.RoundDerivatives w t u) (c : Fin n → ℝ) (r : ℝ) :=
  lift u.val (angular J) (fun i => c i * r ^ 2)

def drift (J : Continuation.RoundDerivatives w t u) (b : Fin n → ℝ) (r : ℝ) :=
  ∑ i, (b i * r) • angular J i

theorem coefficients (J : Continuation.RoundDerivatives w t u) (c b : Fin n → ℝ)
    (hl : 0 < l) (hL : 0 < L) (hr : r ∈ Icc (1/2 : ℝ) 2)
    (hc : ∀ i, c i ∈ Icc l L) (hb : ∀ i, |b i| ≤ B) :
    Coefficients (min (l / 4) 1) (max (L * 4) 1) (n * (B * 2)) (symbol J c r) (drift J b r) := by
  have ha := angular_frame J
  have hr' : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1
  refine ⟨lift_symm _ _ _, lift_bounds ha (min_le_right _ _) (le_max_right _ _) ?_, ?_⟩
  · intro i
    refine ⟨(min_le_left _ _).trans ?_,le_trans ?_ (le_max_left _ _)⟩
    · rw [show l / 4 = l * (1/2)^2 by ring]
      exact mul_le_mul (hc i).1 (pow_le_pow_left₀ (by norm_num) hr.1 2)
        (sq_nonneg _) (hl.trans_le (hc i).1).le
    · exact mul_le_mul (hc i).2 ((pow_le_pow_left₀ hr'.le hr.2 2).trans (by norm_num))
        (sq_nonneg _) hL.le
  · refine (norm_sum_le _ _).trans ?_
    have hh (i) : ‖(b i * r) • angular J i‖ ≤ B * 2 := by
      rw [norm_smul,ha.norm_dir,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos hr']
      exact mul_le_mul (hb i) hr.2 hr'.le ((abs_nonneg _).trans (hb i))
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)

theorem lift_operator (J : Continuation.RoundDerivatives w t u) (c b : Fin n → ℝ)
    (hg : OnRays (g t)) (hw : ∀ᶠ s in 𝓝 t, ∀ y, w s y = g s y.val)
    (hs : ∀ s, g s (r • u.val) = g s u.val) (hr : 0 < r) :
    operator (symbol J c r) (drift J b r) (fun x s => g s x) (r • u.val) t =
    J.dt - (∑ i, c i * J.hess i) - ∑ j, b j * J.grad j := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have ht : HasDerivAt (fun s => g s (r • u.val)) J.dt t :=
    J.time.congr_of_eventuallyEq (hw.mono fun s h => (hs s).trans (h u).symm)
  have hJ := identify J hg hw.self_of_nhds
  have hz : fderiv ℝ (fderiv ℝ (g t)) u.val u.val u.val = 0 := by
    rw [hg.mixed hu,hg.radial hu,neg_zero]
  rw [operator,ht.deriv,symbol,lift_contract]
  simp only [hessian_quad,hg.second hu hr,hz,mul_zero,zero_add]
  rw [real_inner_comm (gradient _ _),inner_gradient_left,drift,map_sum]
  simp only [map_smul,smul_eq_mul,hg.first hu hr,smul_apply,fun i => (hJ i).1,fun i => (hJ i).2]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · exact Finset.sum_congr rfl fun i _ => by field_simp

end ChristoffelMinkowski.Parabolic
