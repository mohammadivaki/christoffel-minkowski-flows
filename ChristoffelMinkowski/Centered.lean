module

public import ChristoffelMinkowski.Continuity
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Translation and conservation in Sections 4 and 6
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]

/-- The moment condition (1.2) annihilates each linear function on the sphere. -/
theorem moment_pairing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {ν : X → V} (hν : Continuous ν) {φ : X → ℝ} (hφ : Continuous φ)
    (h : (∫ u, φ u • ν u ∂ω) = 0) (c : V) :
    pairing ω (fun u => ⟪c, ν u⟫) φ = 0 := by
  have hi : Integrable (fun u => φ u • ν u) ω :=
    (hφ.smul hν).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := integral_inner (𝕜 := ℝ) hi c
  rw [h, inner_zero_right] at he
  simpa only [pairing, real_inner_smul_right, mul_comm] using he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E →L[ℝ] C(X, ℝ)} {P : E → C(X, ℝ)}
    {φ : X → ℝ} {k : ℕ} {x z : ℝ → E} {t : ℝ}

theorem pairing_translate {y w : E} (hφ : Continuous φ)
    (h : pairing ω (S (w - y)) φ = 0) :
    pairing ω (S w) φ = pairing ω (S y) φ := by
  rw [map_sub] at h
  simp only [pairing, sub_apply, sub_mul] at h
  rw [integral_sub] at h
  · exact sub_eq_zero.mp h
  · exact integrable_cont ω ((S w).continuous.mul hφ)
  · exact integrable_cont ω ((S y).continuous.mul hφ)

variable {ω}

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Invariance under translations implies that the derivative vanishes in
each translation direction. -/
theorem translation_kernel {y d : E} {L : E →L[ℝ] C(X, ℝ)}
    (hL : HasFDerivAt P L y) (h : ∀ a : ℝ, P (y + a • d) = P y) : L d = 0 := by
  have hd : HasDerivAt (fun a : ℝ => y + a • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add y
  have hL' : HasFDerivAt P L (y + (0 : ℝ) • d) := by simpa
  have he := hL'.comp_hasDerivAt 0 hd
  have hconst : (P ∘ fun a : ℝ => y + a • d) = fun _ => P y := funext h
  rw [hconst] at he
  exact he.unique (hasDerivAt_const _ _)

omit [OpensMeasurableSpace X] [IsFiniteMeasure ω] in
/-- The density of a support function has vanishing first moment in every
translation direction in the kernel of its linearization. -/
theorem FlowAt.density_moment (hk : 0 < k) (h : FlowAt ω k φ S P x t)
    {d : E} (ht : ∀ a : ℝ, P (x t + a • d) = P (x t)) :
    pairing ω (S d) (P (x t)) = 0 := by
  obtain ⟨L, hL, hsym⟩ := h.linearization
  have he := hsym d (x t)
  rw [euler_density hL h.scale, translation_kernel hL ht] at he
  have h₀ : pairing ω (S (x t)) (0 : C(X, ℝ)) = 0 := by simp [pairing]
  rw [h₀] at he
  have hw : pairing ω (S d) ((k : ℝ) • P (x t) : C(X, ℝ)) =
      (k : ℝ) * pairing ω (S d) (P (x t)) := pairing_scale ω _ _ _
  rw [hw] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hk.ne')

/-- The path x is written before translation and z after translation.
Only x is differentiated. At time zero x can be extended to negative times
with matching derivative. -/
structure TranslatedFlow (ω : Measure X) (k : ℕ) (φ : X → ℝ) (S : E →L[ℝ] C(X, ℝ))
    (P : E → C(X, ℝ)) (x z : ℝ → E) : Prop where
  flow : ∀ t, 0 ≤ t → FlowAt ω k φ S P x t
  translation : ∀ t, 0 ≤ t → ∀ a : ℝ, P (x t + a • (z t - x t)) = P (x t)
  moment : ∀ t, 0 ≤ t → pairing ω (S (z t - x t)) φ = 0

namespace TranslatedFlow
variable (h : TranslatedFlow ω k φ S P x z)
include h

omit [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure ω] in
theorem density_eq (ht : 0 ≤ t) : P (z t) = P (x t) := by
  simpa using h.translation t ht 1

theorem energy_eq (hφ : Positive φ) (ht : 0 ≤ t) :
    pairing ω (S (z t)) φ = pairing ω (S (x t)) φ :=
  pairing_translate ω hφ.cont (h.moment t ht)

theorem energy_deriv (hφ : Positive φ) (ht : 0 < t) :
    HasDerivAt (fun r => pairing ω (S (z r)) φ) (rate ω k (P (z t)) φ) t := by
  rw [h.density_eq ht.le]
  apply ((h.flow t ht.le).energy_deriv hφ).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr
  exact h.energy_eq hφ hr.le

variable [Nonempty X] [ω.IsOpenPosMeasure]

theorem mixed_constant (hk : 0 < k) (hφ : Positive φ) (ht : 0 ≤ t) :
    pairing ω (S (z t)) (P (z t)) = pairing ω (S (x 0)) (P (x 0)) := by
  rw [h.density_eq ht, pairing_translate ω (P (x t)).continuous
    ((h.flow t ht).density_moment hk (h.translation t ht))]
  let f := fun r => pairing ω (S (x r)) (P (x r))
  have hd (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) : HasDerivWithinAt f 0 (Ici 0) r :=
    (lemma_4_1 hk hφ (h.flow r hr)).1.hasDerivWithinAt
  have he := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (fun _ _ => le_of_eq norm_zero) (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at he
  exact he

theorem energy_antitone (hk : 0 < k) (hφ : Positive φ) :
    AntitoneOn (fun r => pairing ω (S (z r)) φ) (Ici 0) := by
  have ha : AntitoneOn (fun r => pairing ω (S (x r)) φ) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => rate ω k (P (x r)) φ)
      (convex_Ici _) (fun r hr => ((h.flow r hr).energy_deriv hφ).continuousAt.continuousWithinAt)
      (fun r hr => ((h.flow r (interior_subset hr)).energy_deriv hφ).hasDerivWithinAt)
      (fun r hr => (lemma_4_1 hk hφ (h.flow r (interior_subset hr))).2.2.1)
  exact fun a ha' b hb hab => by
    dsimp only
    rw [h.energy_eq hφ ha', h.energy_eq hφ hb]
    exact ha ha' hb hab

/-- A compact set of positive densities bounds the speed uniformly. -/
theorem uniform_support (hφ : Positive φ) {K : Set E} (hK : IsCompact K)
    (hz : ∀ t : ℝ, 0 ≤ t → z t ∈ K) (hp : ContinuousOn P K)
    (hpos : ∀ y ∈ K, Positive (P y)) :
    UniformContinuousOn (fun r => S (x r)) (Ici 0) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let V (y : K) : C(X, ℝ) := ⟨speed ω k (P y) φ,
    speed_continuous ω k (hpos y y.prop) hφ⟩
  have hc : Continuous V := continuous_speed ω k hp.domRestrict (fun y => hpos y y.prop) hφ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let v (r : ℝ) : C(X, ℝ) := if hr : 0 ≤ r then V ⟨z r, hz r hr⟩ else 0
  have hd (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun t => S (x t)) (v r) (Ici 0) r := by
    obtain ⟨w, hw, he⟩ := (h.flow r hr).motion
    have hv : v r = S w := by
      rw [show v r = V ⟨z r, hz r hr⟩ from dite_eq_left hr]
      ext u
      change speed ω k (P (z r)) φ u = _
      rw [h.density_eq hr, he]
    rw [hv]
    exact (S.hasFDerivAt.comp_hasDerivAt r hw).hasDerivWithinAt
  refine ((convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (C := M.toNNReal) hd ?_).uniformContinuousOn
  intro r hr
  rw [show v r = V ⟨z r, hz r hr⟩ from dite_eq_left hr]
  exact_mod_cast (hM ⟨z r, hz r hr⟩ (mem_univ _)).trans (Real.le_coe_toNNReal _)

end TranslatedFlow
end ChristoffelMinkowski
