module

public import ChristoffelMinkowski.MotionInterval

/-!
# Uniqueness up to a finite endpoint
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy


variable {n k : ℕ} {φ : Directions n → ℝ} {Y : C(Directions n, Ambient n)}
  {X V : Motion n} {T : Time}

/-- The extension of a motion through time zero is used only to
express regularity. At positive times we use the given half-line. -/
theorem SmoothMotion.continuous_at (hx : SmoothMotion X) {t : ℝ} (ht : 0 < t)
    (y : Directions n) : ContinuousAt (fun r : ℝ => X (time r) y) t := by
  obtain ⟨Z,hz⟩ := hx
  have hc : ContinuousAt (fun r => Z r y.val) t :=
    (extension_at hz ht.le y).2.continuousAt.comp (f := fun r => (r,y.val))
      (continuousAt_id.prodMk continuousAt_const)
  apply hc.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr
  exact (extension_at hz hr.le y).1.symm

/-- Smooth motions agree on the closed interval, even if the equation
is only imposed on the half-open interval. -/
theorem agree_on (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k (radial φ))
    (h₀ : V (time 0) = X (time 0)) (hx : SmoothMotion X) (hv : SmoothMotion V)
    (hcx : ∀ s < T, InitialHypersurface (X s))
    (hcv : ∀ s < T, InitialHypersurface (V s))
    (hex : ∀ s < T, EquationAt k φ X s)
    (hev : ∀ s < T, EquationAt k φ V s) :
    ∀ s ≤ T, V s = X s := by
  by_cases hT : T.val = 0
  · intro s hs
    have hu : time 0 = s := Subtype.ext (by
      rw [time_of_nonneg le_rfl]
      exact le_antisymm s.prop ((Subtype.coe_le_coe.mpr hs).trans_eq hT))
    exact hu ▸ h₀
  have hp := lt_of_le_of_ne (show 0 ≤ T.val from T.prop) (Ne.symm hT)
  obtain ⟨W,hw,_,hw'⟩ := hx.lift_before hkn hcx hex
  obtain ⟨U,hu,_,hu'⟩ := hv.lift_before hkn hcv hev
  have h (s : Time) (hs : s < T) : V s = X s := by
    have hzero : (U 0).X = (W 0).X := by
      rw [← hu,← hw] at h₀
      simpa only [motion,time_of_nonneg le_rfl] using h₀
    rw [← hu,← hw]
    exact congrArg Slice.X (flow_uniqueness hk hkn hd 0 T.val hp U W hzero hu' hw'
      (show s.val ∈ Ico 0 T.val from ⟨s.prop,hs⟩))
  intro s hs
  rcases hs.eq_or_lt with rfl|hs
  · ext y : 1
    have he : (fun r : ℝ => V (time r) y) =ᶠ[𝓝[<] s.val] (fun r : ℝ => X (time r) y) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)] with r hr hr'
      have hlt : time r < s := Subtype.coe_lt_coe.mp (by rw [time_of_nonneg hr'.le]; exact hr)
      rw [h _ hlt]
    have ht := tendsto_nhds_unique ((hv.continuous_at hp y).continuousWithinAt (s := Iio s.val))
      (((hx.continuous_at hp y).continuousWithinAt (s := Iio s.val)).tendsto.congr' he.symm)
    simpa only [time_val] using ht
  exact h s hs

end ChristoffelMinkowski.Paper

