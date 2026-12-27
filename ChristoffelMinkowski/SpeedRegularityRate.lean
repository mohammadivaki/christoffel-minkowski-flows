module

public import ChristoffelMinkowski.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lipschitz dependence of the rate in (4.3)

On a compact set of positive continuous densities, all the powers in
the speed have uniformly bounded derivatives. The denominator of the
multiplier stays positive there.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal

namespace ChristoffelMinkowski.Spherical

namespace SpeedRegularity

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {K : Set C(X,ℝ)} {φ : X → ℝ} {k : ℕ}

def values (K : Set C(X,ℝ)) := (fun p : C(X,ℝ) × X => p.1 p.2) '' (K ×ˢ univ)

theorem values_compact (hK : IsCompact K) : IsCompact (values K) :=
  (hK.prod isCompact_univ).image (continuous_fst.eval continuous_snd)

omit [CompactSpace X] in
theorem mem_values {p : C(X,ℝ)} (hp : p ∈ K) (x : X) : p x ∈ values K :=
  mem_image_of_mem _ (show (p,x) ∈ K ×ˢ univ from ⟨hp,mem_univ _⟩)

omit [CompactSpace X] in
theorem values_pos (hp : ∀ p ∈ K, Positive p) {r : ℝ} (hr : r ∈ values K) : 0 < r := by
  obtain ⟨⟨p,x⟩,h,rfl⟩ := hr
  exact (hp p h.1).pos x

theorem smooth_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} (hS : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) :
    ∃ B, LipschitzOnWith B f S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  intro x hx
  obtain ⟨B,U,hU,h⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨B,U,mem_nhdsWithin_of_mem_nhds hU,h⟩

variable [MeasurableSpace X] [OpensMeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]

theorem power_lip (hK : IsCompact K) (hp : ∀ p ∈ K, Positive p)
    {g : X → ℝ} (hg : Continuous g) (a : ℝ) :
    ∃ B, LipschitzOnWith B (fun p : C(X,ℝ) => ∫ x, g x * p x ^ a ∂ω) K := by
  obtain ⟨L,hL⟩ := smooth_lip (f := fun z : ℝ => z^a) (values_compact hK)
    fun _ hz => contDiffAt_id.rpow_const_of_ne (values_pos hp hz).ne'
  let G : C(X,ℝ) := ⟨g,hg⟩
  let B := ‖G‖ * (L:ℝ) * ω.real univ
  have hB : 0 ≤ B := mul_nonneg (by positivity) measureReal_nonneg
  refine ⟨⟨B,hB⟩,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro p h q h'
  have hi {p : C(X,ℝ)} (h : p ∈ K) : Integrable (fun x => g x * p x ^ a) ω :=
    integrable_cont ω (hg.mul ((hp p h).power a).cont)
  change dist _ _ ≤ B * dist p q
  rw [dist_eq_norm,← integral_sub (hi h) (hi h')]
  unfold B
  rw [mul_right_comm _ (ω.real univ)]
  apply norm_integral_le_of_norm_le_const
  refine Eventually.of_forall fun x => ?_
  rw [← mul_sub,norm_mul,← dist_eq_norm,mul_assoc]
  apply mul_le_mul (G.norm_coe_le_norm x) _ dist_nonneg (norm_nonneg _)
  exact (hL.dist_le_mul _ (mem_values h x) _ (mem_values h' x)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist x) L.coe_nonneg)

variable [Nonempty X] [ω.IsOpenPosMeasure]

theorem multiplier_lip (hK : IsCompact K) (hp : ∀ p ∈ K, Positive p) (hφ : Positive φ) (k : ℕ) :
    ∃ B, LipschitzOnWith B (fun p : C(X,ℝ) => multiplier ω k p φ) K := by
  obtain ⟨L,hL⟩ := power_lip ω hK hp (continuous_const (y := (1:ℝ))) (((k:ℝ)-1)/k)
  obtain ⟨M,hM⟩ := power_lip ω hK hp (hφ.power (-(1:ℝ)/k)).cont 1
  simp only [one_mul] at hL
  simp only [Real.rpow_one] at hM
  let A := fun p : C(X,ℝ) =>
    (∫ x, p x ^ (((k:ℝ)-1)/k) ∂ω, ∫ x, φ x ^ (-(1:ℝ)/k) * p x ∂ω)
  have ha : LipschitzOnWith (max L M) A K := hL.prodMk hM
  obtain ⟨B,hB⟩ := smooth_lip (f := fun z : ℝ × ℝ => z.1 / z.2)
    (hK.image_of_continuousOn ha.continuousOn) (by
      rintro _ ⟨p,h,rfl⟩
      exact contDiffAt_fst.div contDiffAt_snd (((hφ.power _).mul (hp p h)).integral_pos ω).ne')
  exact ⟨_,hB.comp ha (mapsTo_image _ _)⟩

theorem rate_lip (hK : IsCompact K) (hp : ∀ p ∈ K, Positive p) (hφ : Positive φ) (k : ℕ) :
    ∃ B, LipschitzOnWith B (fun p : C(X,ℝ) => rate ω k p φ) K := by
  obtain ⟨L,hL⟩ := multiplier_lip ω hK hp hφ k
  obtain ⟨M,hM⟩ := power_lip ω hK hp hφ.cont (-(1:ℝ)/k)
  let a := -(1:ℝ) / k
  let C := ∫ x, φ x ^ a * φ x ∂ω
  let A := fun p : C(X,ℝ) => (multiplier ω k p φ, ∫ x, φ x * p x ^ a ∂ω)
  have ha : LipschitzOnWith (max L M) A K := hL.prodMk hM
  obtain ⟨B,hB⟩ := smooth_lip (f := fun z : ℝ × ℝ => z.1 * C - z.2)
    (hK.image_of_continuousOn ha.continuousOn)
    (fun _ _ => (contDiffAt_fst.mul contDiffAt_const).sub contDiffAt_snd)
  have he (p : C(X,ℝ)) (h : p ∈ K) : rate ω k p φ = (A p).1 * C - (A p).2 := by
    let m := multiplier ω k p φ
    have hh (x : X) : speed ω k p φ x * φ x = m * (φ x ^ a * φ x) - φ x * p x ^ a := by
      unfold speed m a
      ring
    unfold rate pairing
    simp_rw [hh]
    rw [integral_sub ((integrable_cont ω ((hφ.power a).mul hφ).cont).const_mul m)
      (integrable_cont ω (hφ.mul ((hp p h).power a)).cont), integral_const_mul]
  refine ⟨B * max L M,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro p h q h'
  rw [he p h,he q h']
  exact (hB.comp ha (mapsTo_image _ _)).dist_le_mul p h q h'

end SpeedRegularity
end ChristoffelMinkowski.Spherical

