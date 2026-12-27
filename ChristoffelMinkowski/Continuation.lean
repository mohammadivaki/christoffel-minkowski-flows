module

public import ChristoffelMinkowski.Schauder

/-!
# Continuation in Proposition 6.3

If the supremum of the existence times were finite, the union of the
local solutions would have a radial parametrization on a final interval
with a fixed center. The estimates on that interval yield a compact
curvature range and bounds on every spatial derivative. Short-time
existence for individual hypersurfaces with those bounds gives a common
positive lifespan. Restarting sufficiently close to the supremum
contradicts its definition.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped ContDiff

namespace ChristoffelMinkowski.Continuation
open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {a T : ℝ} {W : ℝ → Slice n} {W₀ : Slice n}

/-- Bounds on a single radial graph of a smooth strictly convex slice. -/
structure Initial (k : ℕ) (Z : Slice n) (δ D : ℝ) (K : Set (Fin n → ℝ)) (B : ℕ → ℝ) : Prop where
  outward : Embedding.Outward Z.X Z.ν
  injective : Function.Injective Z.X
  smooth : Immersed Z.X
  radii : ∀ y, PrincipalRadii (Embedding.support Z.X) (Z.ν y) (fun i => (Z.κ y i)⁻¹)
  density : Prescribed k (Embedding.support Z.X) Z.p
  curvatures : ∀ y, Z.κ y ∈ K
  graph : ∃ (z : Ambient n) (ρ : Ambient n → ℝ),
    range Z.X = range (fun y : Directions n => z + ρ y.val • y.val) ∧
    ∀ y : Directions n, ρ y.val ∈ Icc (2 * δ) D ∧ ContDiffAt ℝ ∞ ρ y.val ∧
      ∀ m : ℕ, ‖iteratedFDeriv ℝ m ρ y.val‖ ≤ B m

/-- Uniform short-time existence for initial data in a bounded smooth
family of radial graphs whose principal curvatures range in a compact
subset of the positive cone. No previous solution is an argument. -/
def ShortTime (k : ℕ) (φ : Ambient n → ℝ) : Prop :=
  ∀ δ D : ℝ, 0 < δ → 0 < D → ∀ K : Set (Fin n → ℝ), IsCompact K →
    (∀ v ∈ K, ∀ i, 0 < v i) → ∀ B : ℕ → ℝ, ∃ η > 0, ∀ t : ℝ, ∀ Z : Slice n,
      Initial k Z δ D K B → ∃ V : ℝ → Slice n, Z.X = (V t).X ∧ SolvesOn k φ V t (t + η)

/-- The chart hypotheses refer only to intervals on which the stated
interior ball persists. The constants for the zeroth order estimates
are fixed independently of the endpoint. -/
structure Theory (k : ℕ) (φ : Ambient n → ℝ) (W₀ : Slice n) where
  start : (lifetimes k φ W₀).Nonempty
  unique : ShortUniqueness k φ
  localExistence : ShortTime k φ
  P : Bounds
  geometry : ∀ T : ℝ, 0 < T → ∀ W, W 0 = W₀ → SolvesOn k φ W 0 T → Geometry k P W T
  charts : ∀ T : ℝ, 0 < T → ∀ W, W 0 = W₀ → SolvesOn k φ W 0 T →
    ∀ a ∈ Ioo 0 T, T ≤ a + P.duration → ∀ z, (∀ t ∈ Ico a T,
      closedBall z (2 * P.δ) ⊆ body (W t)) →
    ∀ U, (∀ t ∈ Ico 0 T, ∀ y, speedF k W t y ≤ U) →
      ∃ G : Graph W z (Ico a T), Nonempty (Estimates k φ P U G)

variable (hk : 0 < k) (hkn : k ≤ n) (H : Theory k φ W₀)
include hk hkn H

/-- A common set of admissible initial data for all slices on a final
interval. The constants and the curvature set may depend on the finite T. -/
theorem final_interval (hT : 0 < T) (h₀ : W 0 = W₀) (hw : SolvesOn k φ W 0 T) :
    ∃ a ∈ Ioo 0 T, ∃ (K : Set (Fin n → ℝ)) (B : ℕ → ℝ), IsCompact K ∧
      (∀ v ∈ K, ∀ i, 0 < v i) ∧
      ∀ t ∈ Ico a T, Initial k (W t) H.P.δ H.P.D K B := by
  let a := max (T / 2) (T - H.P.duration)
  have ha : 0 < a := (half_pos hT).trans_le (le_max_left _ _)
  have hat : a < T := max_lt (half_lt_self hT) (sub_lt_self _ H.P.duration_pos)
  have hspan : T ≤ a + H.P.duration := sub_le_iff_le_add.mp (le_max_right _ _)
  have hi : Ico a T ⊆ Ico 0 T := Ico_subset_Ico_left ha.le
  have g := H.geometry T hT W h₀ hw
  obtain ⟨U, c, _, hs, K, hK, hp, hm⟩ := g.curvature_bounds hw hk hkn hT
  obtain ⟨z, hz⟩ := g.interior_center hw hk hkn ⟨ha.le, hat⟩
  rw [min_eq_right hspan] at hz
  obtain ⟨G, ⟨E⟩⟩ := H.charts T hT W h₀ hw a ⟨ha, hat⟩ hspan z hz U
    (fun t ht y => (hs t ht y).2)
  have hr := G.radii_bound hw g hi hz
  obtain ⟨B, hb⟩ := E.bootstrap hk hkn hr
    (fun t ht y => (hs t (hi ht) (G.label t y)).2) hK hp (fun t ht => hm t (hi ht))
  refine ⟨a, ⟨ha, hat⟩, K, B, hK, hp, ?_⟩
  intro t ht
  have h := hw t (hi ht)
  refine ⟨h.outward, h.injective, h.smooth, h.radii, h.density, hm t (hi ht),
    z, G.ρ t, ?_, fun y => ⟨hr t ht y, G.smooth t ht y, fun m => hb m t ht y⟩⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := G.onto t ht y
    exact ⟨u, (G.radial t ht u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨G.label t u, G.radial t ht u⟩

theorem restart (hT : 0 < T) (h₀ : W 0 = W₀) (hw : SolvesOn k φ W 0 T) :
    ∃ t d : ℝ, 0 < t ∧ t < T ∧ T < d ∧
      ∃ V : ℝ → Slice n, (W t).X = (V t).X ∧ SolvesOn k φ V t d := by
  obtain ⟨a, ha, K, B, hK, hp, hi⟩ := final_interval hk hkn H hT h₀ hw
  obtain ⟨η, hη, hl⟩ := H.localExistence H.P.δ H.P.D H.P.radius_pos H.P.diameter_pos K hK hp B
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt ha.2 (sub_lt_self T hη))
  have hs := (max_lt_iff.mp ht).1
  exact ⟨t, t + η, ha.1.trans hs, ht', sub_lt_iff_lt_add.mp (max_lt_iff.mp ht).2,
    hl t (W t) (hi t ⟨hs.le, ht'⟩)⟩

/-- Proposition 6.3 under the short-time, geometric and regularity inputs. -/
theorem proposition_6_3 :
    ∃ W : ℝ → Slice n, W 0 = W₀ ∧ ∀ t, 0 ≤ t → SolvesAt k φ W t :=
  global_of_restart H.unique.localUniqueness H.start
    (fun _ ht _ => restart hk hkn H ht)

theorem exists_unique_on_nonnegative :
    ∃ W : ℝ → Slice n, W 0 = W₀ ∧ (∀ t, 0 ≤ t → SolvesAt k φ W t) ∧
      ∀ V : ℝ → Slice n, (V 0).X = W₀.X → (∀ t, 0 ≤ t → SolvesAt k φ V t) →
        EqOn W V (Ici 0) := by
  obtain ⟨W, h₀, hw⟩ := proposition_6_3 hk hkn H
  exact ⟨W, h₀, hw, fun V hv hv' => uniqueness H.unique.localUniqueness
    ((congrArg Slice.X h₀).trans hv.symm) hw hv'⟩

end ChristoffelMinkowski.Continuation
