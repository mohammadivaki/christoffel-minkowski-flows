module

public import ChristoffelMinkowski.Continuation
import Mathlib.Tactic.Linarith

/-!
# Uniform estimates in radial coordinates for Lemma 6.5

The finite interval estimates do not by themselves imply uniform constants
as the endpoint tends to infinity. Here we state the uniform local estimates
on intervals of fixed length. After a fixed waiting time the constants in
Lemmas 6.1 and 6.2 are independent of the initial time. At each higher order
we use an interior Schauder estimate on a slightly shorter interval.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped ContDiff

namespace ChristoffelMinkowski.Continuation
open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {a t T U : ℝ} {W : ℝ → Slice n} {W₀ : Slice n}
    {P : Bounds} {z : Ambient n} {I : Set ℝ} {G : Graph W z I}

/-- The Hölder constant for the time derivative of the radial function,
in terms of the constants in the local estimates. -/
def timeBound (n : ℕ) (P : Bounds) (U B d : ℝ) :=
  (P.M * B + U) * B + B * (P.M * B + B * ((integralBound n B + P.M * integralBound n B) / d) + B)

theorem Estimates.time_bound (E : Estimates k φ P U G) (hk : 0 < k) (hkn : k ≤ n)
    (hr : G.radiiBound P.δ P.D) (hu : ∀ t ∈ I, ∀ y, G.F k t y ≤ U) :
    Parabolic I E.α (timeBound n P U E.B (massBound n k φ E.B)) (fun t y => deriv (fun r => G.ρ r y.val) t) := by
  obtain ⟨hf, _, h₁, h₂⟩ := E.derivatives hr hu
  obtain ⟨hp, hv⟩ := E.lower_order h₁
  have hm := mu_holder (E.integration.mass_pos E.bound_pos) (integralBound_nonneg n E.bound_pos.le)
    (E.integration.mass_lower hk hkn)
    E.multiplier (E.integration.variations hk hkn E.exponent.1 E.bound_pos.le hf hp
      (fun t ht u => (E.bounded t ht u).1)
      (E.integration.radial_time E.evolution E.exponent E.bound_pos.le) h₁ h₂)
  have hn := (hm.mul hp (fun t ht _ => E.multiplier t ht)
    (fun t ht y => (E.bounded t ht y).1)).sub hf
  have h := hn.mul hv (E.net_bound hu) (fun t ht y => (E.bounded t ht y).2)
  constructor
  · intro t ht x y
    simp only [(E.evolution t ht x).deriv, (E.evolution t ht y).deriv]
    exact h.1 t ht x y
  · intro t ht r hr' x
    simp only [(E.evolution t ht x).deriv, (E.evolution r hr' x).deriv]
    exact h.2 t ht r hr' x

/-- At time zero use the regularity of the initial graph. On later windows
reserve the first quarter of the interval for the interior estimates. -/
def start (P : Bounds) (a : ℝ) := if a = 0 then 0 else a + P.duration / 4

def window (P : Bounds) (a : ℝ) := Ico (start P a) (a + P.duration)

def UniformJets (G : Graph W z I) (J : Set ℝ) (m : ℕ) (D : ℝ) : Prop :=
  ∀ j ≤ m, ∀ t ∈ J, ∀ y, ‖G.jet j t y‖ ≤ D

/-- The extension is constant on positive rays. This fixes normal
derivatives of the extension in the ambient norms. -/
def Graph.RadiallyConstant (G : Graph W z I) : Prop :=
  ∀ t ∈ I, ∀ w : Ambient n, ∀ r : ℝ, 0 < r → G.ρ t (r • w) = G.ρ t w

/-- The interior Schauder estimate on successively shorter intervals. -/
def SchauderStep (k : ℕ) (φ : Ambient n → ℝ) (P : Bounds)
    (W : ℝ → Slice n) (U α B : ℝ) : Prop :=
  ∀ K : Set (Fin n → ℝ), IsCompact K → (∀ v ∈ K, ∀ i, 0 < v i) →
    ∀ m : ℕ, 2 ≤ m → ∀ η : ℝ, 0 < η → ∀ C : ℝ, ∃ D : ℝ,
      ∀ a, 0 < a → ∀ z, ∀ G : Graph W z (window P a),
      (∀ t ∈ window P a, closedBall z (2 * P.δ) ⊆ body (W t)) →
      G.Evolves k φ → G.RadiallyConstant → G.radiiBound P.δ P.D →
      (∀ t ∈ window P a, ∀ y, (W t).κ y ∈ K) →
      Spatial (window P a) α B (G.jet 2) →
      Temporal (window P a) ((1+α)/2) B (G.jet 1) →
      Temporal (window P a) (α/2) B (G.jet 2) →
      Parabolic (window P a) α (timeBound n P U B (massBound n k φ B))
        (fun t y => deriv (fun r => G.ρ r y.val) t) →
      Temporal (window P a) (α/2) B (fun t (y : Directions n) => G.ρ t y.val) →
      Temporal (window P a) (α/2) ((integralBound n B + P.M * integralBound n B) /
        massBound n k φ B) (fun t (_ : Directions n) => mu k φ W t) →
      ∀ s ≥ start P a, UniformJets G (Ico s (a + P.duration)) m C →
      ∀ t ∈ Ico (s + η) (a + P.duration), ∀ y, ‖G.jet (m+1) t y‖ ≤ D

/-- The extra uniformity needed in Lemma 6.5. The constants for the
second derivatives and the local estimates are common to all windows.
The Schauder constant for one more derivative may depend on the order,
the previous bound, the compact curvature range and the time discarded. -/
structure InteriorEstimates (k : ℕ) (φ : Ambient n → ℝ) (P : Bounds)
    (W : ℝ → Slice n) (U : ℝ) where
  α : ℝ
  B : ℝ
  C₂ : ℝ
  chart : ∀ a, 0 ≤ a → ∀ z, (∀ t ∈ Ico a (a + P.duration),
    closedBall z (2 * P.δ) ⊆ body (W t)) →
    ∃ (G : Graph W z (window P a)) (E : Estimates k φ P U G),
      E.α = α ∧ E.B = B ∧ G.RadiallyConstant ∧ UniformJets G (window P a) 2 C₂
  step : SchauderStep k φ P W U α B

structure WindowData (R : InteriorEstimates k φ P W U) (a : ℝ) where
  z : Ambient n
  G : Graph W z (window P a)
  E : Estimates k φ P U G
  exponents : E.α = R.α
  constants : E.B = R.B
  normalized : G.RadiallyConstant
  base : UniformJets G (window P a) 2 R.C₂
  radii : G.radiiBound P.δ P.D
  center : ∀ t ∈ window P a, z ∈ body (W t)
  ball : ∀ t ∈ window P a, closedBall z (2 * P.δ) ⊆ body (W t)

variable {K : Set (Fin n → ℝ)} {R : InteriorEstimates k φ P W U}

theorem window_subset (P : Bounds) (ha : 0 ≤ a) : window P a ⊆ Ico 0 (a + P.duration) := by
  apply Ico_subset_Ico_left
  unfold start
  split
  · exact le_rfl
  · exact add_nonneg ha (by linarith [P.duration_pos])

theorem choose_window (H : Theory k φ W₀) (h₀ : W 0 = W₀)
    (R : InteriorEstimates k φ H.P W U) (hk : 0 < k) (hkn : k ≤ n)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (ha : 0 ≤ a) : Nonempty (WindowData R a) := by
  have hT := add_pos_of_nonneg_of_pos ha H.P.duration_pos
  have hs : SolvesOn k φ W 0 (a + H.P.duration) := fun t ht => hw t ht.1
  have g := H.geometry _ hT W h₀ hs
  obtain ⟨z, hz⟩ := g.interior_center hs hk hkn ⟨ha, lt_add_of_pos_right _ H.P.duration_pos⟩
  rw [min_self] at hz
  obtain ⟨G, E, he, hc, hn, hb⟩ := R.chart a ha z hz
  have hi : window H.P a ⊆ Ico a (a + H.P.duration) := by
    apply Ico_subset_Ico_left
    unfold start
    split
    · exact le_of_eq (by assumption)
    · exact le_add_of_nonneg_right (by linarith [H.P.duration_pos])
  exact ⟨z, G, E, he, hc, hn, hb, G.radii_bound hs g (window_subset H.P ha)
    (fun t ht => hz t (hi ht)), fun t ht => hz t (hi ht)
      (mem_closedBall_self (mul_pos zero_lt_two H.P.radius_pos).le), fun t ht => hz t (hi ht)⟩

theorem interior_jets (hk : 0 < k) (hkn : k ≤ n)
    (hK : IsCompact K) (hp : ∀ v ∈ K, ∀ i, 0 < v i)
    (hm : ∀ t, 0 ≤ t → ∀ y, (W t).κ y ∈ K)
    (hu : ∀ t, 0 ≤ t → ∀ y, speedF k W t y ≤ U)
    (R : InteriorEstimates k φ P W U) (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ D : ℝ, ∀ a > 0, ∀ L : WindowData R a,
      UniformJets L.G (Ico (start P a + η) (a + P.duration)) m D := by
  induction m generalizing η with
  | zero =>
    exact ⟨R.C₂, fun a _ L j hj t ht => L.base j (by omega) t
      ⟨(le_add_of_nonneg_right hη.le).trans ht.1, ht.2⟩⟩
  | succ m ih =>
    by_cases h : m < 2
    · exact ⟨R.C₂, fun a _ L j hj t ht => L.base j (by omega) t
        ⟨(le_add_of_nonneg_right hη.le).trans ht.1, ht.2⟩⟩
    obtain ⟨C, hC⟩ := ih (η / 2) (half_pos hη)
    obtain ⟨D, hD⟩ := R.step K hK hp m (le_of_not_gt h) (η / 2) (half_pos hη) C
    refine ⟨max C D, fun a ha L j hj t ht y => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hj' | rfl
    · exact (hC a ha L j (Nat.le_of_lt_succ hj') t
        ⟨(by linarith only [ht.1, hη]), ht.2⟩ y).trans (le_max_left _ _)
    have htop : ∀ t ∈ window P a, ∀ y, L.G.F k t y ≤ U :=
      fun r hr y => hu r (window_subset P ha.le hr).1 (L.G.label r y)
    obtain ⟨hs, h₁, h₂, _⟩ := L.E.lemma_6_2 hk hkn L.radii htop
    have hd := L.E.time_bound hk hkn L.radii htop
    have hρ := L.E.integration.radial_time L.E.evolution L.E.exponent L.E.bound_pos.le
    have hμ := (L.E.multiplier_time hk hkn L.radii htop).2
    rw [L.exponents, L.constants] at hs h₁ h₂ hd hρ hμ
    refine (hD a ha L.z L.G L.ball L.E.evolution L.normalized L.radii
      (fun r hr => hm r (window_subset P ha.le hr).1) hs h₁ h₂ hd hρ hμ _
      (le_add_of_nonneg_right (half_pos hη).le) (hC a ha L) t ?_ y).trans (le_max_right _ _)
    exact ⟨by linarith only [ht.1], ht.2⟩

/-- A radial description at a single time. The center need not be the centroid. -/
structure RadialSlice (Z : Slice n) (P : Bounds) (B : ℕ → ℝ) where
  z : Ambient n
  ρ : Ambient n → ℝ
  label : Directions n → Directions n
  onto : Function.Surjective label
  radial : ∀ y, Z.X (label y) = z + ρ y.val • y.val
  smooth : ∀ y : Directions n, ContDiffAt ℝ ∞ ρ y.val
  bounds : ∀ y : Directions n, ρ y.val ∈ Icc (2 * P.δ) P.D
  derivatives : ∀ j, ∀ y : Directions n, ‖iteratedFDeriv ℝ j ρ y.val‖ ≤ B j
  center : z ∈ body Z

/-- Lemma 6.5 in radial coordinates. A single bound at each order
suffices at all times, by choosing the middle of a later chart or using
the initial chart. -/
theorem radial_bounds (hk : 0 < k) (hkn : k ≤ n) (H : Theory k φ W₀)
    (h₀ : W 0 = W₀) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t)
    (hK : IsCompact K) (hp : ∀ v ∈ K, ∀ i, 0 < v i)
    (hm : ∀ t, 0 ≤ t → ∀ y, (W t).κ y ∈ K)
    (hlocal : ∀ U : ℝ, 0 < U → (∀ t, 0 ≤ t → ∀ y, speedF k W t y ≤ U) →
      Nonempty (InteriorEstimates k φ H.P W U)) :
    ∃ B : ℕ → ℝ, ∀ t, 0 ≤ t → Nonempty (RadialSlice (W t) H.P B) := by
  have hc : ContinuousOn (curvatureSpeed k) K :=
    fun v hv => (differentiableAt_curvatureSpeed k (hp v hv)).continuousAt.continuousWithinAt
  obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn hc
  have hu (t) (ht : 0 ≤ t) (y) : speedF k W t y ≤ max 1 U :=
    (le_abs_self _).trans ((hU _ (hm t ht y)).trans (le_max_right _ _))
  obtain ⟨R⟩ := hlocal _ (zero_lt_one.trans_le (le_max_left _ _)) hu
  obtain ⟨L⟩ := choose_window H h₀ R hk hkn hw (le_refl 0)
  obtain ⟨C, hC⟩ := L.E.bootstrap hk hkn L.radii
    (fun r hr y => hu r (window_subset H.P le_rfl hr).1 (L.G.label r y))
    hK hp (fun r hr => hm r (window_subset H.P le_rfl hr).1)
  have hτ := H.P.duration_pos
  choose D hD using fun m => interior_jets hk hkn hK hp hm hu R m
    (H.P.duration / 4) (by linarith)
  refine ⟨fun m => max (C m) (D m), ?_⟩
  intro t ht
  by_cases h : t ≤ H.P.duration / 2
  · have hmem : t ∈ window H.P 0 := by
      simp only [window, start, ite_true, zero_add]
      exact ⟨ht, by linarith⟩
    exact ⟨L.z, L.G.ρ t, L.G.label t, L.G.onto t hmem, L.G.radial t hmem, L.G.smooth t hmem,
      L.radii t hmem, (fun m y => (hC m t hmem y).trans (le_max_left _ _)), L.center t hmem⟩
  · let a := t - H.P.duration / 2
    have ha : 0 < a := sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨Q⟩ := choose_window H h₀ R hk hkn hw ha.le
    have hmem : t ∈ Ico (start H.P a + H.P.duration / 4) (a + H.P.duration) := by
      rw [start, ite_eq_right ha.ne']
      unfold a
      constructor <;> linarith
    have ht' : t ∈ window H.P a := ⟨by linarith only [hmem.1, hτ], hmem.2⟩
    exact ⟨Q.z, Q.G.ρ t, Q.G.label t, Q.G.onto t ht', Q.G.radial t ht', Q.G.smooth t ht',
      Q.radii t ht', (fun m y => (hD m a ha Q m le_rfl t hmem y).trans (le_max_right _ _)),
      Q.center t ht'⟩

end ChristoffelMinkowski.Continuation
