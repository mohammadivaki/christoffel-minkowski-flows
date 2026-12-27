module

public import ChristoffelMinkowski.UniformRegularity

/-!
# A common spatial extension of the embeddings

Extend the position constantly along rays. Every local smooth extension
of the embedding agrees with this one after radial projection.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.Continuation
open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ}

def position (W : ℝ → Slice n) (t : ℝ) (x : Ambient n) :=
  (W t).X (directionOf x)

theorem direction_unit (y : Directions n) : directionOf y.val = y := by
  have hn : y.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply Subtype.ext
  simp [directionOf, hn, unit]

theorem position_label (W : ℝ → Slice n) (t : ℝ) (y : Directions n) :
    position W t y.val = (W t).X y := by rw [position, direction_unit]

theorem SmoothMotionAt.position (h : SmoothMotionAt W t) (y : Directions n) :
    ContDiffAt ℝ ∞ (Continuation.position W).uncurry (t, y.val) := by
  obtain ⟨Z,hZ,hs⟩ := h
  have hn : y.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc : ContDiffAt ℝ ∞ Z.uncurry (t, unit y.val) := by simpa [unit] using hs y
  let f := fun p : ℝ × Ambient n => (p.1, unit p.2)
  have hd : ContDiffAt ℝ ∞ f (t, y.val) :=
    contDiffAt_fst.prodMk ((unit_smooth hn).comp (f := Prod.snd) (t,y.val) contDiffAt_snd)
  apply (hc.comp (f := f) (t, y.val) hd).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t, y.val)).eventually hZ,
    (continuous_snd.tendsto (t, y.val)).eventually (eventually_ne_nhds hn)] with p hp hp'
  simpa only [Function.comp_def, Function.uncurry, f, Continuation.position,
    directionOf, dite_eq_right hp'] using (hp (directionOf p.2)).symm

end ChristoffelMinkowski.Continuation
