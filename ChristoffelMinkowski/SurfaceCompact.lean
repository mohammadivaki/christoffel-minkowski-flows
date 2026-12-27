module

public import ChristoffelMinkowski.SurfaceNormalize
public import PaperLib.Geometry.Convex.Blaschke
public import TauCeti.Analysis.Convex.Measure

/-!
# Existence of a minimizer for the classical Minkowski problem

Condition (1.7) bounds all bodies in K′. For i = 0 the normalization
W₀ = 1 prevents loss of interior in a Hausdorff limit.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski.Introduction

open Spherical

variable {n i : ℕ} {K L : ConvexBody (Ambient n)}
    {μ : Measure (Directions n)} [IsFiniteMeasure μ]

theorem normalized_bounded (hh : Hemispheres μ) (i : ℕ) :
    ∃ R : ℝ, ∀ K ∈ normalized i μ, (K : Set (Ambient n)) ⊆ Metric.closedBall 0 R := by
  obtain ⟨c,hc,h⟩ := segment_lower hh
  refine ⟨energy i μ (closedUnitBall _) / c, fun K hK x hx => ?_⟩
  have h₀ : (0 : Ambient n) ∈ K := by
    rw [← hK.2.2.1]
    exact steinerPoint_mem K
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm]
  exact ((J_lower h h₀ hx).trans (energy_one μ hK.2.1).ge).trans hK.2.2.2

theorem full_of_volume_one (hw : quermassintegralMixed 0 K = 1) : Full K := by
  rw [quermass_zero] at hw
  apply (K.convex.addHaar_pos_iff_interior_nonempty (μ := volume)).mp
  exact pos_iff_ne_zero.mpr fun h => by simp [Measure.real,h] at hw

omit [IsFiniteMeasure μ] in
theorem normalized_zero_iff :
    K ∈ normalized 0 μ ↔ volume.real (K : Set (Ambient n)) = 1 ∧ K.steinerPoint = 0 ∧
      J μ K ≤ energy 0 μ (closedUnitBall _) := by
  rw [← quermass_zero]
  constructor
  · rintro ⟨_,hw,hs,he⟩
    exact ⟨hw,hs,(energy_one μ hw).ge.trans he⟩
  · rintro ⟨hw,hs,he⟩
    exact ⟨full_of_volume_one hw,hw,hs,(energy_one μ hw).le.trans he⟩

theorem normalized_compact (hh : Hemispheres μ) :
    IsCompact (normalized 0 μ) := by
  obtain ⟨R,hR⟩ := normalized_bounded hh 0
  refine (isCompact_setOf_subset (isCompact_closedBall (0 : Ambient n) R)).of_isClosed_subset ?_
    (fun K hK => hR K hK)
  simp_rw [show normalized 0 μ = {K : ConvexBody (Ambient n) |
    volume.real (K : Set (Ambient n)) = 1 ∧ K.steinerPoint = 0 ∧
    J μ K ≤ energy 0 μ (closedUnitBall _)} from Set.ext fun _ => normalized_zero_iff]
  exact (isClosed_eq Convex.continuous_volumeReal_convexBody continuous_const).inter
    ((isClosed_eq lipschitzWith_steinerPoint.continuous continuous_const).inter
      (isClosed_le (continuous_J μ) continuous_const))

theorem exists_normalized_minimum (hn : 0 < n) (hm : Balanced μ) (hh : Hemispheres μ) :
    ∃ K ∈ normalized 0 μ, IsMinOn (energy 0 μ) {L | Full L} K := by
  obtain ⟨K,hK,h⟩ := (normalized_compact hh).exists_isMinOn
    (normalized_nonempty hm hn) (continuous_J μ).continuousOn
  exact ⟨K,hK,(minimum_normalized_iff hm hn hK).mp h⟩

/-- Translate a minimizer into a position in which two-sided variations
of its support function are possible. -/
theorem exists_interior_minimum (hn : 0 < n) (hm : Balanced μ) (hh : Hemispheres μ) :
    ∃ K : ConvexBody (Ambient n), (0 : Ambient n) ∈ interior (K : Set (Ambient n)) ∧
      quermassintegralMixed 0 K = 1 ∧ IsMinOn (energy 0 μ) {L | Full L} K := by
  obtain ⟨K,hK,h⟩ := exists_normalized_minimum hn hm hh
  obtain ⟨x,hx⟩ := hK.1
  refine ⟨-x +ᵥ K,?_,by rw [quermassintegralMixed_vadd,hK.2.1],?_⟩
  · rw [coe_vadd,interior_vadd,mem_vadd_set]
    exact ⟨x,hx,neg_add_cancel x⟩
  · rw [isMinOn_iff]
    intro L hL
    rw [hm.energy_vadd]
    exact isMinOn_iff.mp h L hL

end ChristoffelMinkowski.Introduction
