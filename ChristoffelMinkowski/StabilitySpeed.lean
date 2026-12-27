module

public import ChristoffelMinkowski.StabilityFlow
public import ChristoffelMinkowski.SpeedRegularity
public import ChristoffelMinkowski.DecayInterpolation
public import ChristoffelMinkowski.Asymptotics
public import ChristoffelMinkowski.StrictTheorem

/-!
# Decay of the speed in inverse Gauss coordinates

Apply the comparison to the closure of the translated orbit.
Uniform estimates of higher derivatives then imply decay of
every derivative of the normal speed.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Stability

open NewtonInequality

variable {n k : ℕ} {B D : WeakLimit.Support (Ambient n) n} {u : Directions n}
    {c R a b p q x y g h : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ}

open Continuation

variable {W : ℝ → Slice n}

theorem velocity_decay (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (G : SupportPath (Space.model n k hk) W)
    (H : (Space.model n k hk).Bounds G.orbit) :
    ∃ w : ℝ → Ambient n → ℝ,
      (∀ t > 0, ∀ y : Directions n, ContDiffAt ℝ ∞ (w t) y.val) ∧
      (∀ t > 0, ∀ y : Directions n,
        w t y.val = speed (area n) k (W t).p (fun v => φ v.val) y) ∧
      (∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
        ∀ y : Directions n, ‖iteratedFDeriv ℝ j (w t) y.val‖ ≤ A * Real.exp (-c*t)) := by
  let F := (G.toGlobalFlow hw H ((Newton.stokes n).afj hk hkn)).toCompactFlow hkn hd
  have he (z : F.K) : P 1 (F.B z) = ⇑(Space.P n 1 z) := by
    symm
    apply Space.prescribed
    have hh : ⇑(Space.S n z) = support (F.B z) := funext (F.values z z.prop)
    rw [hh]
    exact fun u => ⟨_,⟨F.strict z z.prop u,(F.B z).principal u⟩,rfl⟩
  have hc : Continuous fun z : F.K × Directions n => P 1 (F.B z.1) z.2 := by
    simp only [he]
    exact ((Space.contDiff_P n 1).continuous.comp
      (continuous_subtypeVal.comp continuous_fst)).eval continuous_snd
  have ht := F.translated hd.moment (Newton.Smooth.cont hd.smooth)
  have heq (t) (h : 0 ≤ t) : F.P (F.z t) = (W t).p :=
    (ht.density_eq h).trans (G.density h (hw t h))
  obtain ⟨⟨L,hL,hl⟩,w,hw',hs,hr,hb⟩ := speed_regularity hk hkn hd hw G H
  obtain ⟨c,A,hc',hA,hv⟩ := flow_estimate F hk hkn hd hc
    ⟨L,hL,fun t h r h' => by rw [heq t h.le,heq r h'.le]; exact hl t h r h'⟩
  refine ⟨w,fun t ht y => hs t ht _ (tube_sphere n y.prop),hw',?_⟩
  refine decay_interpolation hb ((eventually_gt_atTop 0).mono hs)
    ((eventually_gt_atTop 0).mono hr) ⟨c,A,hc',hA,?_⟩
  filter_upwards [hv,eventually_gt_atTop (0:ℝ)] with t h₁ h₂
  rw [heq _ h₂.le] at h₁
  simp only [hw' _ h₂]
  exact h₁

theorem orbit (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial (W 0).X)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    ∃ G : SupportPath (Space.model n k hk) W, Nonempty ((Space.model n k hk).Bounds G.orbit) := by
  obtain ⟨Z,hz,H,hf,hc⟩ := continuation (Short.short_time hk hkn hd) hk hkn hd (hx.initial k)
  obtain ⟨V,hV,hv,hu⟩ := exists_unique_on_nonnegative hk hkn H
  have h₀ : W 0 = Z := (hu W hz.symm hw (show (0:ℝ) ∈ Ici 0 from le_rfl)).symm.trans hV
  obtain ⟨G⟩ := support_path_of_finite (fun T hT =>
    hf.lift T hT W h₀ (fun t ht => hw t ht.1))
  exact ⟨G,G.orbit_bounds hk hkn H h₀ hw (hc.uniform W h₀ hw) hd (Newton.stokes n).guanMa⟩

end ChristoffelMinkowski.Spherical.Stability
