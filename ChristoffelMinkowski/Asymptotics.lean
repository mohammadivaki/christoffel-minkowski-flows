module

public import ChristoffelMinkowski.LiebermanWindows
public import ChristoffelMinkowski.Angular
public import ChristoffelMinkowski.FiniteSupports
public import ChristoffelMinkowski.WidthComparison
public import ChristoffelMinkowski.NewtonGeometry
public import ChristoffelMinkowski.CenteredConvergence
public import ChristoffelMinkowski.Stokes

/-!
# From the local estimates to convergence in Section 6

At a fixed time we need only a single smooth graph. The bounds independent
of time follow after the application of Lemma 6.4.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {W₀ : Slice n} {A : SupportSpace E n k}

theorem widths_of_pinching (hn : 2 ≤ n) : WidthBound n := by
  intro ε hε
  exact ⟨(1 + ε⁻¹) ^ 2, by positivity, fun B hs hp => width_comparison B hn hs hε hp⟩

/-- Inputs in normal and radial coordinates. The assumptions on the
estimates in radial coordinates refer to intervals of fixed length. -/
structure CoordinateEstimates (k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds)
    (W : ℝ → Slice n) : Prop where
  harnack : LocalEstimates k P W
  regularity : ∀ U : ℝ, 0 < U → (∀ t, 0 ≤ t → ∀ y, speedF k W t y ≤ U) →
    Nonempty (InteriorEstimates k φ P W U)

namespace SupportPath
variable (F : SupportPath A W) (hk : 0 < k) (hkn : k ≤ n) (H : Theory k φ W₀)
    (h₀ : W 0 = W₀) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (L : CoordinateEstimates k φ H.P W)
include hk hkn H h₀ hw L

theorem smooth_at_time (t : ℝ) (ht : 0 ≤ t) (v : Directions n) :
    ContDiffAt ℝ ∞ (extend (A.S (F.z t))) v.val := by
  obtain ⟨U, hU, htop⟩ := upper_speed hk hkn H h₀ hw
  obtain ⟨R⟩ := L.regularity U hU htop
  obtain ⟨a, ha, ht'⟩ : ∃ a : ℝ, 0 ≤ a ∧ t ∈ window H.P a := by
    have hτ := H.P.duration_pos
    by_cases h : t ≤ H.P.duration / 2
    · refine ⟨0, le_rfl, ?_⟩
      simp only [window, start, ite_true, zero_add]
      exact ⟨ht, by linarith⟩
    have ha : 0 < t - H.P.duration / 2 := sub_pos.mpr (lt_of_not_ge h)
    refine ⟨_, ha.le, ?_⟩
    rw [window, start, ite_eq_right ha.ne']
    constructor <;> linarith
  obtain ⟨Q⟩ := choose_window H h₀ R hk hkn hw ha
  have hT := add_pos_of_nonneg_of_pos ha H.P.duration_pos
  have hs : SolvesOn k φ W 0 (a + H.P.duration) := fun r hr => hw r hr.1
  obtain ⟨_, _, _, _, K, hK, hp, hm⟩ := (H.geometry _ hT W h₀ hs).curvature_bounds hs hk hkn hT
  obtain ⟨B, hB⟩ := Q.E.bootstrap hk hkn Q.radii
    (fun r hr y => htop r (window_subset H.P ha hr).1 (Q.G.label r y))
    hK hp (fun r hr => hm r (window_subset H.P ha hr))
  let Z : RadialSlice (W t) H.P B := ⟨Q.z, Q.G.ρ t, Q.G.label t, Q.G.onto t ht',
    Q.G.radial t ht', Q.G.smooth t ht', Q.radii t ht', fun m => hB m t ht', Q.center t ht'⟩
  have hmem := hm t (window_subset H.P ha ht')
  obtain ⟨c, hc, hlow⟩ := cone_lower (hk.trans_le hkn) hK hp ⟨_, hmem v⟩
  obtain ⟨q, hq, hd⟩ := angular_coordinates (Z := fun _ : Unit => W t) hc (fun _ => Z)
    (fun _ => angular_of_solution (hw t ht) Z) (fun _ => (hw t ht).outward) (fun _ y => hlow _ (hmem y))
  have hj : JetBound (tube n) (fun _ : Unit => extend (A.S (F.z t))) 0 :=
    angular_support (Z := fun _ : Unit => W t) (fun _ => Z) hd
      (center := fun _ => centroid (A.J (F.x t))) (fun _ => center_bound F ht Z)
      (fun i w hw' => support_formula F ht (hw t ht) w hw' _ (hq i w hw')) 0
  exact hj.smooth () _ (tube_sphere n v.prop)


theorem orbit_bounds (hd : WeakLimit.StrictData (area n) k φ) (hN : GuanMa.NewtonData n) :
    Nonempty (A.Bounds F.orbit) := by
  obtain ⟨B, hb⟩ := F.smooth_supports hw (F.smooth_at_time hk hkn H h₀ hw L)
  have G : F.Represents B :=
    ⟨fun t ht => (hb t ht).1, fun t ht => (hb t ht).2.1, fun t ht => (hb t ht).2.2⟩
  have hp (t : ℝ) (ht : 0 ≤ t) : Pinched (B t) H.P.ε := by
    have he (u : Directions n) : Embedding.support (W t).X u -
        ⟪centroid (A.J (F.x t)), u.val⟫ = (B t).s u.val := by
      rw [← G.val ht, z, A.center_apply, F.represented t ht]
    have hg := H.geometry (t + 1) (by linarith) W h₀ (fun r hr => hw r hr.1)
    exact (pinched_iff (G.strict t ht) (hw t ht) he).mpr (hg.pinching t ⟨ht, lt_add_one _⟩)
  have hwid := G.widths H h₀ hw widths_of_pinching
  have hl := local_harnack hk hkn H h₀ hw L.harnack
  obtain ⟨⟨K, hK, hpos, hm⟩, ⟨c, hc, hr⟩, a, ha, hs⟩ :=
    G.compact_range_of_pinched hk hkn hd hw hN hwid H.P.eps_pos hp hl
  obtain ⟨U, M, ho, hu, hsm, hd'⟩ := lemma_6_5 hk hkn H h₀ hw F hK hpos hm L.regularity
    (fun t ht _ _ => angular_of_solution (hw t ht) _)
  refine ⟨U, M, ho, hu, ?_, ?_, a, c, ha, hc, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hsm t ht
  · rintro m _ ⟨t, ht, rfl⟩
    exact hd' m t ht
  · rintro _ ⟨t, ht, rfl⟩
    exact hs t ht
  · rintro _ ⟨t, ht, rfl⟩ u
    exact ⟨_, G.principal ht u, hr t ht u⟩

include F in
theorem convergence (hd : WeakLimit.StrictData (area n) k φ)
    (hdiv : Newton.Stokes n) : Converges k φ W := by
  obtain ⟨hb⟩ := F.orbit_bounds hk hkn H h₀ hw L hd hdiv.guanMa
  exact F.converges hk hkn hd hw hb (hdiv.afj hk hkn)

end SupportPath
end ChristoffelMinkowski.Spherical
