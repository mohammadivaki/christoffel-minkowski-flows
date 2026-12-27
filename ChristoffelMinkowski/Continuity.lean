module

public import ChristoffelMinkowski.Variation
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuity of the nonlocal speed on positive densities
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski
open MeasureTheory Set Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]

theorem continuous_pairing {p q : Y → C(X, ℝ)} (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun y => pairing ω (p y) (q y)) :=
  (integrate ω).continuous.comp (hp.mul hq)

theorem continuous_integral_compact {f : Y → X → ℝ} (hf : Continuous f.uncurry) :
    Continuous (fun y => ∫ u, f y u ∂ω) := by
  let g : Y → C(X, ℝ) := fun y => ⟨f y, hf.comp (continuous_const.prodMk continuous_id)⟩
  exact (integrate ω).continuous.comp (ContinuousMap.continuous_of_continuous_uncurry g hf)

variable [Nonempty X] [ω.IsOpenPosMeasure] {φ : X → ℝ}

theorem continuous_speed (k : ℕ) {p : Y → C(X, ℝ)} (hp : Continuous p)
    (hpos : ∀ y, Positive (p y)) (hφ : Positive φ) :
    Continuous (fun y => (⟨speed ω k (p y) φ,
      speed_continuous ω k (hpos y) hφ⟩ : C(X, ℝ))) := by
  have hc : Continuous (fun z : Y × X => p z.1 z.2) :=
    (hp.comp continuous_fst).eval continuous_snd
  have hn := continuous_integral_compact ω
    (f := fun y u => p y u ^ (((k : ℝ) - 1) / k))
    (hc.rpow_const (fun z => .inl ((hpos z.1).pos z.2).ne'))
  have hf := (hφ.power (-(1 : ℝ) / k)).cont.comp (continuous_snd (X := Y))
  have hd := continuous_integral_compact ω
    (f := fun y u => φ u ^ (-(1 : ℝ) / k) * p y u) (hf.mul hc)
  have hm : Continuous (fun y => multiplier ω k (p y) φ) :=
    hn.div hd (fun y => (((hφ.power _).mul (hpos y)).integral_pos ω).ne')
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((hm.comp continuous_fst).mul hf).sub
    (hc.rpow_const (fun z => .inl ((hpos z.1).pos z.2).ne'))

theorem continuous_rate_on (k : ℕ) {K : Set Y} {p : Y → C(X, ℝ)} (hp : ContinuousOn p K)
    (hpos : ∀ y ∈ K, Positive (p y)) (hφ : Positive φ) :
    ContinuousOn (fun y => rate ω k (p y) φ) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_pairing ω (continuous_speed ω k hp.domRestrict (fun y => hpos y y.prop) hφ)
    (continuous_const (y := (⟨φ, hφ.cont⟩ : C(X, ℝ))))

end ChristoffelMinkowski
