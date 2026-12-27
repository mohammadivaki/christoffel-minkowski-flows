module

public import ChristoffelMinkowski.RadialLowerOrder
public import ChristoffelMinkowski.RadialSecond
public import ChristoffelMinkowski.FiniteSize

/-!
# Geometric estimates for the charts of Section 6

The centers and time intervals may vary. The order two estimate comes
from the upper bound for F and pinching. We also estimate the weight
in Lemma 6.2 before using any lower bound for F.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {t U B : ℝ}
    {I J : Set ℝ} {z : Ambient n} {P : Bounds} {Z : Slice n}

structure Data (k : ℕ) (φ : Ambient n → ℝ) (P : Bounds) (W : ℝ → Slice n)
    (J : Set ℝ) (U : ℝ) : Prop where
  solves : ∀ t ∈ J, SolvesAt k φ W t
  diameter : ∀ t ∈ J, ∀ z ∈ body (W t), ∀ y, ‖(W t).X y - z‖ ≤ P.D
  pinching : ∀ t ∈ J, ∀ y i, P.ε * (∑ j, (W t).κ y j) ≤ (W t).κ y i
  multiplier : ∀ t ∈ J, |mu k φ W t| ≤ P.M
  speed : ∀ t ∈ J, ∀ y, speedF k W t y ≤ U

theorem data_of_size (hkn : k ≤ n) (hp : Positive (fun u : Directions n => φ u.val))
    (hB : SizeBounds k φ Z P) (h₀ : W 0 = Z)
    (hw : ∀ t ∈ J, ∃ T, SolvesOn k φ W 0 T ∧ t ∈ Ico 0 T)
    (hu : ∀ t ∈ J, ∀ y, speedF k W t y ≤ U) : Data k φ P W J U := by
  have := directions_nonempty n
  have hd (t) (ht : t ∈ J) : SolvesAt k φ W t := by
    obtain ⟨_,h,h'⟩ := hw t ht
    exact h t h'
  refine ⟨hd, ?_, ?_, ?_, hu⟩
  · intro t ht
    obtain ⟨T,h,h'⟩ := hw t ht
    exact hB.diameter ⟨T,W,h₀,h,t,h'⟩
  · intro t ht
    obtain ⟨T,h,h'⟩ := hw t ht
    exact hB.pinching ⟨T,W,h₀,h,t,h'⟩
  · intro t ht
    obtain ⟨T,h,h'⟩ := hw t ht
    have hpos : Positive (W t).p := by
      refine ⟨(W t).p.continuous, fun u => ?_⟩
      obtain ⟨r,hr,he⟩ := (hd t ht).density u
      exact (pk_pos hkn hr.1).trans_eq he
    rw [mu, abs_of_pos (multiplier_pos (area n) k hpos hp)]
    exact hB.multiplier_bound ⟨T,W,h₀,h,t,h'⟩

def kBound (P : Bounds) (n k : ℕ) (U : ℝ) :=
  (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ * U

def vBound (P : Bounds) := (2 * P.δ / P.D)⁻¹

def weightBound (P : Bounds) (n k : ℕ) (U : ℝ) :=
  pk (n-k) (fun _ : Fin n => kBound P n k U) * (P.D ^ n * vBound P)

namespace Data

variable (d : Data k φ P W J U)

include d in
theorem curvature (hk : 0 < k) (hkn : k ≤ n) (ht : t ∈ J) (y : Directions n) (i : Fin n) :
    (W t).κ y i ≤ kBound P n k U := by
  have hp j : 0 < (W t).κ y j := inv_pos.mp (((d.solves t ht).radii y).1 j)
  exact (curvatureSpeed_comparison hk hkn hp P.eps_pos (d.pinching t ht y) i).2.trans
    (mul_le_mul_of_nonneg_left (d.speed t ht y)
      (inv_nonneg.mpr (mul_nonneg P.eps_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))))

include d in
theorem geometric (hk : 0 < k) (hkn : k ≤ n)
    (hi : I ⊆ J) (hz : ∀ t ∈ I, closedBall z (2 * P.δ) ⊆ body (W t))
    (h : ∀ t ∈ I, Regular W z t) (ht : t ∈ I) (y : Directions n) :
    (graph h).ρ t y.val ≤ P.D ∧ |(graph h).v t y| ≤ vBound P ∧
      |(graph h).weight k t y| ≤ weightBound P n k U := by
  let G := graph h
  have hd := d.diameter t (hi ht) z ((hz t ht) (mem_closedBall_self
    (mul_pos zero_lt_two P.radius_pos).le))
  have hr : G.ρ t y.val ≤ P.D := hd _
  have hv : G.v t y ≤ vBound P :=
    inv_anti₀ (div_pos (mul_pos zero_lt_two P.radius_pos) P.diameter_pos)
      (cosine_lower (h t ht) (d.solves t (hi ht)) P.radius_pos P.diameter_pos (hz t ht) hd y)
  have hc : ∀ i, 0 < (W t).κ (G.label t y) i :=
    fun i => inv_pos.mp (((d.solves t (hi ht)).radii _).1 i)
  have hp := pk_pos (Nat.sub_le n k) hc
  have hh := pk_mono (n-k) (fun i => (hc i).le) (d.curvature hk hkn (hi ht) (G.label t y))
  have hr' := pow_pos (G.positive t ht y) n
  have hv' := G.v_pos t ht y
  refine ⟨hr, (abs_of_pos hv').trans_le hv, ?_⟩
  rw [Graph.weight, abs_of_pos (mul_pos hp (mul_pos hr' hv'))]
  exact mul_le_mul hh (mul_le_mul (pow_le_pow_left₀ (G.positive t ht y).le hr n) hv
    hv'.le (pow_pos P.diameter_pos _).le) (mul_pos hr' hv').le (hp.le.trans hh)


include d in
theorem estimates (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ C : ℝ, ∀ (I : Set ℝ), I ⊆ J → Convex ℝ I → ∀ z : Ambient n,
      (∀ t ∈ I, closedBall z (2 * P.δ) ⊆ body (W t)) →
      ∀ h : ∀ t ∈ I, Regular W z t,
      UniformJets (graph h) I 2 C ∧ (graph h).Evolves k φ ∧
        ∀ E : ChartEstimates k φ P U (graph h), C ≤ E.B →
          ∃ E' : Estimates k φ P U (graph h), E'.α = E.α ∧ E'.B = E.B := by
  have hp : Positive (fun u : Directions n => φ u.val) :=
    ⟨Newton.Smooth.cont hd.smooth, hd.positive⟩
  obtain ⟨A,hA⟩ := uniform_second hk hkn P.radius_pos P.diameter_pos P.eps_pos d.solves
    d.diameter d.pinching d.speed
  obtain ⟨F,hF⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hp.power (-(1 : ℝ) / k)).cont.continuousOn
  let L := (P.M * F + U) * vBound P
  let C := max A (max F (max P.D (max (vBound P) (max U (max (weightBound P n k U) L)))))
  have H : A ≤ C ∧ F ≤ C ∧ P.D ≤ C ∧ vBound P ≤ C ∧ U ≤ C ∧
      weightBound P n k U ≤ C ∧ L ≤ C := by
    simpa only [max_le_iff, and_assoc] using (show
      max A (max F (max P.D (max (vBound P) (max U (max (weightBound P n k U) L))))) ≤ C from le_rfl)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H
  obtain ⟨D, _, hlip⟩ := weight_lipschitz n k P C
  obtain ⟨B₀, hlower⟩ := lower_order hd P C
  refine ⟨max C (max D B₀), fun I hi hI z hz h => ?_⟩
  let G := graph h
  have hw (t) (ht : t ∈ I) := d.solves t (hi ht)
  have hc : UniformJets G I 2 C := fun j hj t ht y =>
    (hA t (hi ht) z (hz t ht) j hj y).trans h₁
  have he := evolves h hw
  refine ⟨fun j hj t ht y => (hc j hj t ht y).trans (le_max_left _ _), he, fun E hb => ?_⟩
  obtain ⟨hB,hB'⟩ := max_le_iff.mp hb
  obtain ⟨hD,h₀⟩ := max_le_iff.mp hB'
  have hf (t) (y) : |G.f k φ t y| ≤ F := by
    rw [← Real.norm_eq_abs]
    exact hF _ (mem_univ _)
  have hu t (ht : t ∈ I) y : |G.F k t y| ≤ U := by
    have hg : 0 < G.F k t y :=
      curvatureSpeed_pos k fun i => inv_pos.mp (((hw t ht).radii _).1 i)
    rw [abs_of_pos hg]
    exact d.speed t (hi ht) _
  have hgeo t ht := d.geometric hk hkn hi hz h (t := t) ht
  have hr : G.radiiBound P.δ P.D := fun t ht y =>
    ⟨(h t ht).radius_lower (hw t ht) (mul_pos zero_lt_two P.radius_pos).le (hz t ht) y,
      (hgeo t ht y).1⟩
  have hl := hlip h hw (fun t ht y => (hr t ht y).1) hc
  have hi' : IntegralCoordinates k φ G E.B := by
    refine ⟨hI, ?_, hp, hw, fun t ht => change (h t ht) (hw t ht),
      fun t ht => continuous_weight hkn (h t ht) (hw t ht),
      fun t ht y => ⟨(hgeo t ht y).2.2.trans (h₆.trans hB), (hu t ht y).trans (h₅.trans hB),
        (hc 1 (by decide) t ht y).trans hB⟩, fun t ht r hr' u =>
          (hl t ht r hr' u).trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩
    intro t ht y
    refine ⟨(hgeo t ht y).1.trans (h₃.trans hB), ?_⟩
    rw [abs_mul]
    have hn : |G.net k φ t y| ≤ P.M * F + U := by
      refine (abs_sub _ _).trans (add_le_add ?_ (hu t ht y))
      rw [abs_mul]
      exact mul_le_mul (d.multiplier t (hi ht)) (hf t y) (abs_nonneg _) P.multiplier_nonneg
    exact (mul_le_mul hn (hgeo t ht y).2.1 (abs_nonneg _)
      ((abs_nonneg _).trans hn)).trans (h₇.trans hB)
  exact ⟨⟨E, he, fun _ _ j hj => ⟨C, hc j hj⟩,
    fun t ht y => ⟨(hf t y).trans (h₂.trans hB), (hgeo t ht y).2.1.trans (h₄.trans hB)⟩,
    fun t ht => d.multiplier t (hi ht), hi',
    hlower h hI hr hc he E.exponent h₀ (fun t ht u => (hi'.order_zero t ht u).2)⟩, rfl, rfl⟩

end Data
end ChristoffelMinkowski.Continuation.Radial
