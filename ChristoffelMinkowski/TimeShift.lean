module

public import ChristoffelMinkowski.NormalMotion
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Translation of the initial time

The normal motion is autonomous. Translating time also translates
the differentiable extension at the initial endpoint of each path.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace ChristoffelMinkowski.Continuation
open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {a b t : ℝ} {W : ℝ → Slice n}

theorem SolvesAt.shift (hw : SolvesAt k φ W (t + a)) :
    SolvesAt k φ (fun r => W (r + a)) t := by
  have hs : SmoothMotionAt (fun r => W (r + a)) t := by
    obtain ⟨Z,hZ,h⟩ := hw.spacetime
    refine ⟨fun r => Z (r + a), ((continuous_id.add continuous_const).tendsto t).eventually hZ,
      fun y => ?_⟩
    exact (h y).comp (f := fun p : ℝ × Ambient n => (p.1 + a, p.2)) (t, y.val)
      ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
  refine ⟨?_, hw.outward, hw.radii, hw.density, hw.motion, hw.ordered, hw.injective, hw.smooth, hs⟩
  let f := fun p : ℝ × Directions n => (p.1 + a, p.2)
  have hc : Continuous f := (continuous_fst.add continuous_const).prodMk continuous_snd
  refine ⟨fun y => (hw.regular.position y).comp (x := (t, y)) (f := f) hc.continuousAt,
    fun y => (hw.regular.velocity y).comp (x := (t, y)) (f := f) hc.continuousAt, ?_⟩
  have ht : Tendsto (fun r => r + a) (𝓝 t) (𝓝 (t + a)) :=
    (continuous_id.add continuous_const).tendsto t
  filter_upwards [ht.eventually hw.regular.derivative] with r hr y
  exact (hr y).comp_add_const r a

theorem SolvesOn.shift (hw : SolvesOn k φ W a b) :
    SolvesOn k φ (fun t => W (t + a)) 0 (b - a) := by
  intro t ht
  exact (hw (t + a) ⟨le_add_of_nonneg_left ht.1, lt_sub_iff_add_lt.mp ht.2⟩).shift

theorem short_of_zero
    (h : ∀ b : ℝ, 0 < b → ∀ W V : ℝ → Slice n, (W 0).X = (V 0).X →
      SolvesOn k φ W 0 b → SolvesOn k φ V 0 b →
      ∃ d > 0, ∀ t ∈ Ico 0 d, (W t).X = (V t).X) :
    ShortEmbeddingUniqueness k φ := by
  intro a b hab W V he hw hv
  obtain ⟨d, hd, heq⟩ := h (b - a) (sub_pos.mpr hab) (fun r => W (r + a))
    (fun r => V (r + a)) (by simpa using he) hw.shift hv.shift
  refine ⟨d + a, lt_add_of_pos_left a hd, ?_⟩
  intro t ht
  simpa only [sub_add_cancel] using
    heq (t - a) ⟨sub_nonneg.mpr ht.1, sub_lt_iff_lt_add.mpr ht.2⟩

end ChristoffelMinkowski.Continuation
