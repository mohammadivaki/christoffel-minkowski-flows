module

public import ChristoffelMinkowski.FamilyEstimates
public import ChristoffelMinkowski.CenteredConvergence

/-!
# The compact set of curvatures in Lemma 6.4

The speed in normal coordinates is computed from the area density of
the original solution. We use the uniform bounds for the translated
support in the comparison with a circumscribed ball.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {A : SupportSpace E n k}

def normalSpeed (k : ℕ) (W : ℝ → Slice n) (t : ℝ) (u : Directions n) : ℝ :=
  (W t).p u ^ (-(1 : ℝ) / k)

theorem speed_range {t : ℝ} (hkn : k ≤ n) (hw : SolvesAt k φ W t) :
    range (normalSpeed k W t) = range (speedF k W t) := by
  have : Nonempty (Directions n) := directions_nonempty _
  have he (y : Directions n) : normalSpeed k W t ((W t).ν y) = speedF k W t y := by
    rw [normalSpeed, Embedding.density_at_normal hw.density (hw.radii y), speedF,
      curvatureSpeed_eq hkn (fun i => inv_pos.mp ((hw.radii y).1 i))]
  ext r
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨y, hy⟩ := (Embedding.support_max (W t).X u).1
    have hc : Embedding.Contact (W t).X u y := fun v =>
      ((Embedding.support_max _ u).2 (mem_range_self v)).trans_eq hy.symm
    exact ⟨y, by rw [← he, hw.outward.unique u y hc]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, he y⟩

/-- The uniform local estimates from the radial charts in Lemma 6.4.
Only finite intervals of length twice the fixed chart length occur. -/
def LocalHarnack (k : ℕ) (W : ℝ → Slice n) : Prop :=
  ∃ P : LowerSpeed.Parameters, ∀ s : ℝ, 0 ≤ s →
    Nonempty (LowerSpeed.Chart (area n) P (speedF k W) s)

theorem LocalHarnack.normal (hkn : k ≤ n) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t)
    (hl : LocalHarnack k W) :
    ∃ P : LowerSpeed.Parameters, ∀ s : ℝ, 0 ≤ s →
      Nonempty (LowerSpeed.Chart (area n) P (normalSpeed k W) s) := by
  obtain ⟨P, hp⟩ := hl
  refine ⟨P, fun s hs => ?_⟩
  obtain ⟨Q⟩ := hp s hs
  exact ⟨{ Q with values := fun t ht =>
    (speed_range hkn (hw t (hs.trans ht.1))).trans (Q.values t ht) }⟩

/-- The order-independent form of the curvature bound. -/
def CurvatureRange (W : ℝ → Slice n) : Prop :=
  ∃ K : Set (Fin n → ℝ), IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 < v i) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ y, (W t).κ y ∈ K

namespace SupportPath.Represents
variable {F : SupportPath A W} {B : ℝ → WeakLimit.Support (Ambient n) n}
    (G : F.Represents B)
include G

theorem transfer (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) {K : Set (Fin n → ℝ)}
    (hc : IsCompact K) (hp : ∀ v ∈ K, ∀ i, 0 < v i)
    (hm : ∀ t : ℝ, 0 ≤ t → ∀ u, (fun i => ((B t).radii u i)⁻¹) ∈ K) :
    CurvatureRange W ∧ ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ u i, c ≤ (B t).radii u i := by
  constructor
  · let f (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) := v (σ i)
    refine ⟨⋃ σ, f σ '' K, isCompact_iUnion (fun σ => hc.image
      (continuous_pi fun i => continuous_apply _)), ?_, ?_⟩
    · intro v hv i
      obtain ⟨σ, w, hw', rfl⟩ := mem_iUnion.mp hv
      exact hp w hw' (σ i)
    · intro t ht y
      obtain ⟨σ, hσ⟩ := G.permutation ht (hw t ht) y
      exact mem_iUnion.mpr ⟨σ, _, hm t ht ((W t).ν y), (funext hσ).symm⟩
  · obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn continuousOn_id
    refine ⟨(|R| + 1)⁻¹, by positivity, fun t ht u i => ?_⟩
    let r := fun j => ((B t).radii u j)⁻¹
    have hu : r i ≤ |R| + 1 :=
      (le_abs_self _).trans ((norm_le_pi_norm r i).trans
        ((hR r (hm t ht u)).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))))
    have hh := one_div_le_one_div_of_le (hp r (hm t ht u) i) hu
    simpa [r, one_div] using hh

theorem compact_range_of_pinched (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hN : GuanMa.NewtonData n)
    (hwid : Widths B) {ε : ℝ} (hε : 0 < ε)
    (hε' : ∀ t, 0 ≤ t → Pinched (B t) ε) (hl : LocalHarnack k W) :
    CurvatureRange W ∧
      (∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ u i, c ≤ (B t).radii u i) ∧
      ∃ a > 0, ∀ t : ℝ, 0 ≤ t → ∀ u, a ≤ A.S (F.z t) u := by
  obtain ⟨a, R, m, M, ha, hR, _, _, h⟩ := G.support_and_multiplier hk hkn hd hw hN hwid hε hε'
  obtain ⟨P, hp⟩ := hl.normal hkn hw
  have he (t : ℝ) (ht : 0 ≤ t) (u : Directions n) :
      normalSpeed k W t u = pk k ((B t).radii u) ^ (-(1 : ℝ) / k) := by
    rw [normalSpeed, ← F.density ht (hw t ht), ← G.density t ht, z, SupportSpace.center, A.invariant]
  obtain ⟨_, K, hc, hpos, hm⟩ := LowerSpeed.lemma_6_4
    (S := fun t => A.S (F.z t)) (r := fun t => (B t).radii)
    hk hkn hR hε (fun t _ => (A.S _).continuous)
    (fun t ht u => ((h t ht).2.2.1 u).2) (fun _ ht => G.principal ht) hε' he hp
  obtain ⟨h₁, h₂⟩ := G.transfer hw hc hpos hm
  exact ⟨h₁, h₂, a, ha, fun t ht u => ((h t ht).2.2.1 u).1⟩

theorem compact_range (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hN : GuanMa.NewtonData n)
    (hwid : Widths B) (hpin : PinchingData k φ B) (hl : LocalHarnack k W) :
    CurvatureRange W ∧
      (∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ u i, c ≤ (B t).radii u i) ∧
      ∃ a > 0, ∀ t : ℝ, 0 ≤ t → ∀ u, a ≤ A.S (F.z t) u := by
  obtain ⟨ε, hε, hε'⟩ := hpin.bound hk hkn hd G.strict
  exact G.compact_range_of_pinched hk hkn hd hw hN hwid hε hε' hl

end SupportPath.Represents
end ChristoffelMinkowski.Spherical
