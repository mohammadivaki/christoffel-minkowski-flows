module

public import ChristoffelMinkowski.SpacePath
public import ChristoffelMinkowski.LabelLimitTail
public import TauCeti.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spatial derivatives of a time dependent flow

We commute one derivative in time with all the spatial derivatives.
The composition estimate is linear in the highest derivative once the
lower derivatives are bounded.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow

namespace Decay

open Spherical.Space

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F} {x : E} {t : ℝ}

theorem derivative_jet (h : ContDiffAt ℝ ∞ f.uncurry (t,x)) (m : ℕ) :
    HasDerivAt (fun r => iteratedFDeriv ℝ m (f r) x) (iteratedFDeriv ℝ m (dt f t) x) t := by
  induction m generalizing F with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt t (has_dt (h.differentiableAt (by simp)))
  | succ m ih =>
    have he : dt (dx f) t =ᶠ[𝓝 x] dx (dt f) t := by
      have hh : ContDiffAt ℝ 2 f.uncurry (t,x) := h.of_le (by simp)
      have ht : Tendsto (fun w => (t,w)) (𝓝 x) (𝓝 (t,x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [ht.eventually (hh.eventually (by simp))] with w hw
      exact dt_dx hw
    let L : (E [×m]→L[ℝ] (E →L[ℝ] F)) →L[ℝ] E [×m+1]→L[ℝ] F :=
      (continuousMultilinearCurryRightEquiv' ℝ m E F).symm
        |>.toContinuousLinearEquiv.toContinuousLinearMap
    have hh := L.hasFDerivAt.comp_hasDerivAt t (ih (smooth_dx h))
    rw [(he.iteratedFDeriv ℝ m).self_of_nhds] at hh
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    exact hh

theorem derivative_jet_of_rate {g : E → F}
    (h : ContDiffAt ℝ ∞ f.uncurry (t,x))
    (hr : ∀ᶠ z in 𝓝 x, HasDerivAt (fun r => f r z) (g z) t) (m : ℕ) :
    HasDerivAt (fun r => iteratedFDeriv ℝ m (f r) x) (iteratedFDeriv ℝ m g x) t := by
  have he : dt f t =ᶠ[𝓝 x] g := by
    have hh : ContDiffAt ℝ 1 f.uncurry (t,x) := h.of_le (by simp)
    have ht : Tendsto (fun w => (t,w)) (𝓝 x) (𝓝 (t,x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hr,ht.eventually (hh.eventually (by simp))] with w hw hw'
    exact (has_dt (g := f) (hw'.differentiableAt one_ne_zero)).unique hw
  exact (derivative_jet h m).congr_deriv ((he.iteratedFDeriv ℝ m).self_of_nhds)

/-- Faà di Bruno with a separate bound at the top order. -/
theorem composed_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {w : E → F} {m : ℕ} (hm : 0 < m)
    (hg : ContDiffAt ℝ ∞ g (w x)) (hw : ContDiffAt ℝ ∞ w x)
    {A B : ℝ} (hB : 1 ≤ B)
    (ha : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g (w x)‖ ≤ A)
    (hb : ∀ j < m, ‖iteratedFDeriv ℝ j w x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (g ∘ w) x‖ ≤
      m.factorial * A * (B ^ m + ‖iteratedFDeriv ℝ m w x‖) := by
  let D := (B ^ m + ‖iteratedFDeriv ℝ m w x‖) ^ ((m:ℝ)⁻¹)
  have he : D ^ m = B ^ m + ‖iteratedFDeriv ℝ m w x‖ :=
    Real.rpow_inv_natCast_pow (by positivity) hm.ne'
  have hl : B ≤ D := le_of_pow_le_pow_left₀ hm.ne' (by unfold D; positivity)
    (he.symm ▸ le_add_of_nonneg_right (norm_nonneg _))
  rw [← he]
  apply TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
    (hg.of_le (by simp)) (hw.of_le (by simp)) ha
  intro j hj hj'
  rcases hj'.eq_or_lt with rfl | hj''
  · rw [he]
    exact le_add_of_nonneg_left (by positivity)
  exact ((hb j hj'').trans hl).trans (le_self_pow₀ (hB.trans hl) (by omega))

end Decay

end ChristoffelMinkowski.LabelFlow

