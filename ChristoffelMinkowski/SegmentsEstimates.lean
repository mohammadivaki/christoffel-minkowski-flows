module

public import ChristoffelMinkowski.SegmentsGeometry
public import ChristoffelMinkowski.AndrewsTime

/-!
# Lemma 6.2(ii) and (iii) on a family of radial graphs

We first apply Andrews' estimates with distinct constants for the spatial estimate, the forcing term and the bound on derivatives up to order two. We then enlarge the constants in the estimates for the speed and the spatial and temporal derivatives to a common bound. The bound is fixed before the choice of a center or interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching Regularity

variable {n k : ℕ} {a b : Mat n} {l L U M K C H B ε τ : ℝ} {V dV : ℝ → ℝ}

variable {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {y : Directions n} {P : Continuation.Bounds} {e : Basis n} {I J : Set ℝ} {S R : ℝ}

variable {α β : ℝ}

theorem smaller_exponent {d d' : ℝ} (hd : 0 ≤ d) (hd' : d' ≤ 2*U)
    (h : d' ≤ K * d^β) (hα : 0 ≤ α) (hαβ : α ≤ β) (hK : 0 ≤ K)
    (hB : max K (2*U) ≤ B) : d' ≤ B * d^α := by
  rcases le_total d 1 with h₁ | h₁
  · exact h.trans (mul_le_mul ((le_max_left _ _).trans hB)
      (Real.rpow_le_rpow_of_exponent_ge' hd h₁ hα hαβ) (Real.rpow_nonneg hd _)
      (hK.trans ((le_max_left _ _).trans hB)))
  · exact hd'.trans (((le_max_right _ _).trans hB).trans
      (le_mul_of_one_le_right (hK.trans ((le_max_left _ _).trans hB)) (Real.one_le_rpow h₁ hα)))

theorem speed_smaller (d : Data k φ P W J U) (hi : I ⊆ J) (G : Graph W z I)
    (hf : Parabolic I β K (G.F k)) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hK : 0 ≤ K) (hB : max K (2*U) ≤ B) : Parabolic I α B (G.F k) := by
  have hv (r) (hr : r ∈ I) (y) : ‖G.F k r y‖ ≤ U := by
    have hg : 0 < G.F k r y :=
      curvatureSpeed_pos k fun i => inv_pos.mp (((d.solves r (hi hr)).radii _).1 i)
    rw [Real.norm_eq_abs,abs_of_pos hg]
    exact d.speed r (hi hr) _
  have hx (r) (hr : r ∈ I) y (s) (hs : s ∈ I) w :
      dist (G.F k r y) (G.F k s w) ≤ 2*U := by
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hv r hr y) (hv s hs w))
  exact ⟨fun r hr x y => smaller_exponent dist_nonneg (hx r hr x r hr y)
      (hf.1 r hr x y) hα hαβ hK hB,
    fun r hr s hs y => smaller_exponent (abs_nonneg _) (hx r hr y s hs y)
      (hf.2 r hr s hs y) (by linarith) (by linarith) hK hB⟩

/-- The Hölder estimate on spatial derivatives of order two implies both estimates in time. -/
theorem time_from_spatial (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (b : Bounds n k P.ε l L) (hα : α ∈ Ioo (0:ℝ) 1) (hS : 0 ≤ S) (C : ℝ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ C ≤ B₀ ∧
      ∀ {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ} (h : ∀ t ∈ I, Regular W z t),
      Convex ℝ I → (∀ t ∈ I, Geometry k φ P W z t) →
      UniformJets (graph h) I 2 C → Spatial I α S ((graph h).jet 2) →
      ∀ {B : ℝ}, B₀ ≤ B → ∀ {e : Basis n}, (∀ y, Newton.Frame y.val (e y)) →
      (∀ t ∈ I, ∀ y i τ, 0 < |τ| → |τ| < 1/4 →
        Nonempty (Segment (graph h) k φ (map e) (lower P l) (upper P L) B t y i τ)) ∧
      Spatial I α B ((graph h).jet 2) ∧ Temporal I ((1+α)/2) B ((graph h).jet 1) ∧
        Temporal I (α/2) B ((graph h).jet 2) := by
  obtain ⟨b₀,hb₀,hseg⟩ := exists_segments hk hkn hd b C
  let D := max S (AndrewsTime.bound n (upper P L) b₀ S (max 0 C) (1/4))
  let B₀ := max 1 (max C (max b₀ D))
  have h₀ : 0 < B₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hc : C ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hs : max b₀ D ≤ B₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B₀,h₀,hc,?_⟩
  intro W z I h hI g hj hsp B hh e he
  have hJ : UniformJets (graph h) I 2 (max 0 C) :=
    fun j hj' t ht y => (hj j hj' t ht y).trans (le_max_right _ _)
  have hev := evolves h (fun t ht => (g t ht).solves)
  exact ⟨hseg h g hj ((le_max_left _ _).trans (hs.trans hh)) he,
    AndrewsTime.of_segments he (radiallyConstant h) hI hev hα hS (le_max_left _ _) hb₀
      (lower_pos _ b.lower) (by norm_num : (0:ℝ) < 1/4) hJ hsp (hseg h g hj le_rfl he)
      ((le_max_right _ _).trans (hs.trans hh))⟩

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
