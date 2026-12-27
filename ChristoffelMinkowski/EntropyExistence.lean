module

public import ChristoffelMinkowski.EntropyContinuity
public import ChristoffelMinkowski.Sphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Interior entropy points for the interpolating bodies

We use the reflection in Ivaki [Iva16, Lemma 3.1, pp. 2140–2141].
For τ < 1 the body Lτ has a ball summand of radius 1 − τ. We minimize
over τL₁ first, where every gap is at least 1 − τ. Hence the first variation
is justified even at a boundary point of τL₁. If the moment is nonzero
it points into a supporting half-space there. Reflection in the corresponding
hyperplane shows that its squared norm is nonpositive. This proves stationarity,
hence minimality on the whole interior of Lτ. At τ = 1 stationarity follows
from the prescribed moment in Corollary 1.2.
-/

public section
noncomputable section

open MeasureTheory Set Metric Filter Topology Submodule
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Approximation

open Homotopy WeakLimit Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : Sphere E → ℝ} {k : ℕ}

private def direction (L : E ≃ₗᵢ[ℝ] E) (u : Sphere E) : Sphere E :=
  ⟨L u.val, by simp⟩

private lemma continuous_direction (L : E ≃ₗᵢ[ℝ] E) : Continuous (direction L) :=
  (L.continuous.comp continuous_subtypeVal).subtype_mk _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "dσ" => Measure.toSphere (volume : Measure E)

open scoped Pointwise in
private theorem area_map (L : E ≃ₗᵢ[ℝ] E) : Measure.map (direction L) dσ = dσ := by
  ext A hA
  have hm := (continuous_direction L).measurable
  rw [Measure.map_apply hm hA, Measure.toSphere_apply' _ (hm hA), Measure.toSphere_apply' _ hA]
  have H : Ioo (0 : ℝ) 1 • (Subtype.val '' (direction L ⁻¹' A)) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
    ext x
    rw [Set.mem_smul, Set.mem_preimage, Set.mem_smul]
    constructor
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨t, ht, _, ⟨direction L u, hu, rfl⟩, (map_smul L t u.val).symm⟩
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, htu⟩
      have ha : direction L.symm u ∈ direction L ⁻¹' A := by
        have h : direction L (direction L.symm u) = u := Subtype.ext (L.apply_symm_apply _)
        rwa [Set.mem_preimage, h]
      refine ⟨t, ht, _, ⟨direction L.symm u, ha, rfl⟩, ?_⟩
      change t • L.symm u.val = x
      rw [← map_smul, htu, L.symm_apply_apply]
  rw [H, L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gap_reflect {g : Sphere E → ℝ} (hs : ChristoffelMinkowski.Support.IsSupport (body g) g)
    {z m : E} (hn : ∀ x ∈ body g, 0 ≤ ⟪x - z, m⟫)
    (a : ℝ) (u : Sphere E) (hu : ⟪m, u.val⟫ ≤ 0) :
    gap (fun w => a + g w) z u ≤
      gap (fun w => a + g w) z (direction (ℝ ∙ m)ᗮ.reflection u) := by
  obtain ⟨x, hx, he⟩ := (hs u).1
  let v := direction (ℝ ∙ m)ᗮ.reflection u
  have hv : ⟪x - z, v.val⟫ = ⟪x - z, u.val⟫ - 2 * (⟪m, u.val⟫ / ‖m‖ ^ 2) * ⟪x - z, m⟫ := by
    simp only [v, direction, reflection_orthogonal_apply, reflection_singleton_apply,
      RCLike.ofReal_real_eq_id, id_eq, two_smul, inner_neg_right, inner_sub_right,
      inner_add_right, real_inner_smul_right]
    ring
  have hle : ⟪x - z, u.val⟫ ≤ ⟪x - z, v.val⟫ := by
    rw [hv]
    have H := (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two
        (div_nonpos_of_nonpos_of_nonneg hu (sq_nonneg ‖m‖))) (hn x hx))
    linarith
  change ⟪x, u.val⟫ = g u at he
  rw [inner_sub_left, inner_sub_left, he] at hle
  change a + g u - ⟪z, u.val⟫ ≤ a + g v - ⟪z, v.val⟫
  linarith [hs.inner_le hx v]

private theorem moment_nonpos {g : Sphere E → ℝ}
    (hs : ChristoffelMinkowski.Support.IsSupport (body g) g)
    (hc : Continuous h) {z m : E} (hn : ∀ x ∈ body g, 0 ≤ ⟪x - z, m⟫)
    (hz : ∀ u, 0 < gap h z u) {a : ℝ} (he : h = fun w => a + g w) (k : ℕ) :
    ⟪m, moment dσ k h z⟫ ≤ 0 := by
  let L := (ℝ ∙ m)ᗮ.reflection
  let R := direction L
  let F := fun u : Sphere E => density k h z u * ⟪m, u.val⟫
  have H (u : Sphere E) : ⟪m, (R u).val⟫ = -⟪m, u.val⟫ := by
    have hu := L.inner_map_map m u.val
    rw [show L m = -m from reflection_orthogonalComplement_singleton_eq_neg m,
      inner_neg_left] at hu
    simpa using! congrArg Neg.neg hu
  have hf (u : Sphere E) (hu : ⟪m, u.val⟫ ≤ 0) : F u + F (R u) ≤ 0 := by
    have hgap : gap h z u ≤ gap h z (R u) := by rw [he]; exact gap_reflect hs hn a u hu
    have hd : density k h z (R u) ≤ density k h z u :=
      inv_anti₀ (pow_pos (hz u) _) (pow_le_pow_left₀ (hz u).le hgap k)
    unfold F
    rw [H, mul_neg, ← sub_eq_add_neg, sub_nonpos]
    exact mul_le_mul_of_nonpos_right hd hu
  have hall (u) : F u + F (R u) ≤ 0 := by
    rcases le_total ⟪m, u.val⟫ 0 with hu | hu
    · exact hf u hu
    have h' := hf (R u) (by rw [H]; exact neg_nonpos.mpr hu)
    rw [show R (R u) = u from Subtype.ext (reflection_reflection _ _), add_comm] at h'
    exact h'
  have hF : Continuous F := (continuous_density hc hz).mul (continuous_const.inner continuous_subtypeVal)
  have hR : Continuous R := continuous_direction L
  have hFR : Continuous (fun u => F (R u)) := hF.comp hR
  have hI : (∫ u, F (R u) ∂dσ) = ∫ u, F u ∂dσ := by
    rw [← integral_map hR.measurable.aemeasurable hF.aestronglyMeasurable, area_map]
  have hle : (∫ u, F u + F (R u) ∂dσ) ≤ 0 := integral_nonpos hall
  rw [integral_add (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hFR.integrable_of_hasCompactSupport (.of_compactSpace _)), hI] at hle
  rw [inner_moment dσ hc hz]
  change (∫ u, F u ∂dσ) ≤ 0
  linarith

private theorem derivative_on_body (hk : 0 < k) {g : Sphere E → ℝ}
    (hc : Continuous h) {z : E} (hz : z ∈ body g) (hp : ∀ u, 0 < gap h z u)
    (hmin : IsMinOn (energy dσ k h) (body g) z) :
    ∀ x ∈ body g, 0 ≤ ⟪x - z, moment dσ k h z⟫ := by
  intro x hx
  have hd := hasDerivAt_energy dσ (z := z) hk hc (x - z) (t := 0)
    (by simpa only [zero_smul, add_zero] using hp)
  simp only [zero_smul, add_zero] at hd
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht'
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  have h0 : 0 ≤ t := (show 0 < t from ht).le
  exact mul_nonneg (inv_nonneg.mpr h0)
    (sub_nonneg.mpr (hmin ((convex_body g).add_smul_sub_mem hz hx ⟨h0, ht'⟩)))

/-- A ball summand of positive radius provides a compact region for minimization.
The first variation at a minimizer there vanishes by reflection. -/
theorem entropyPoint_ball_sum (hk : 0 < k) {g : Sphere E → ℝ} (hc : Continuous g)
    (hs : ChristoffelMinkowski.Support.IsSupport (body g) g) (hne : (body g).Nonempty)
    {a : ℝ} (ha : 0 < a) : ∃ z, EntropyPoint dσ k (fun w => a + g w) z := by
  let h := fun w => a + g w
  have hh : Continuous h := continuous_const.add hc
  have hp (z) (hz : z ∈ body g) (u) : 0 < gap h z u := by
    exact sub_pos.mpr ((hz u).trans_lt (lt_add_of_pos_left _ ha))
  have hJ : ContinuousOn (energy dσ k h) (body g) := by
    have := isCompact_iff_compactSpace.mp (compact_body hc)
    let D := fun (z : body g) (u : Sphere E) => potential k (gap h z.val u)
    have hD : Continuous D.uncurry := by
      exact continuous_potential (g := fun w : body g × Sphere E => gap h w.1.val w.2)
        k ((hh.comp continuous_snd).sub ((continuous_subtypeVal.comp continuous_fst).inner
          (continuous_subtypeVal.comp continuous_snd))) (fun w => hp _ w.1.prop w.2)
    rw [continuousOn_iff_continuous_domRestrict]
    have hI := continuous_parametric_integral_of_continuous (μ := dσ) hD isCompact_univ
    simp only [setIntegral_univ] at hI
    exact hI
  obtain ⟨z, hz, hm⟩ := (compact_body hc).exists_isMinOn hne hJ
  have hn := derivative_on_body hk hh hz (hp z hz) hm
  have hle := moment_nonpos hs hh hn (hp z hz) (a := a) rfl k
  refine ⟨z, entropyPoint_of_moment dσ hk hh (hp z hz) ?_⟩
  exact inner_self_eq_zero.mp (hle.antisymm real_inner_self_nonneg)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scale_support (hs : ChristoffelMinkowski.Support.IsSupport (body h) h)
    {τ : ℝ} (ht : 0 ≤ τ) :
    ChristoffelMinkowski.Support.IsSupport (body (fun u => τ * h u)) (fun u => τ * h u) := by
  intro u
  obtain ⟨x, hx, he⟩ := (hs u).1
  refine ⟨⟨τ • x, ?_, ?_⟩, ?_⟩
  · intro w
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hx w) ht
  · change ⟪τ • x, u.val⟫ = τ * h u
    rw [real_inner_smul_left]
    exact congrArg (τ * ·) he
  · rintro _ ⟨y, hy, rfl⟩
    exact hy u

/-- Ivaki's entropy points along the entire interpolation of Section 7 when
the terminal moment already vanishes. -/
theorem interiorMinimizers (hk : 0 < k) (hc : Continuous h) (hp : ∀ u, 0 < h u)
    (hs : ChristoffelMinkowski.Support.IsSupport (body h) h)
    (hm : moment dσ k h 0 = 0) : InteriorMinimizers dσ k h := by
  intro τ ht _ _ _ _
  rcases ht.2.eq_or_lt with rfl | hl
  · rw [interpolate_one]
    exact ⟨0, entropyPoint_of_moment dσ hk hc (by simpa [gap] using hp) hm⟩
  exact entropyPoint_ball_sum hk (continuous_const.mul hc) (scale_support hs ht.1)
    ⟨0, fun u => by rw [inner_zero_left]; exact mul_nonneg ht.1 (hp u).le⟩ (sub_pos.mpr hl)

theorem interiorMinimizers_root {n : ℕ} {φ : Ambient n → ℝ} (hk : 0 < k)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (root k φ) r) :
    InteriorMinimizers (area n) k (root k φ) := by
  have hc' : Continuous (fun x : Directions n => φ x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hc x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hR : Continuous (root k φ) := hc'.rpow_const (fun x => Or.inl (hp x).ne')
  have hs := isSupport_interpolate_root hc hp hweak (right_mem_Icc.mpr zero_le_one)
  rw [interpolate_one] at hs
  have he : density k (root k φ) 0 = fun u => φ u.val := by
    funext u
    rw [density, gap, inner_zero_left, sub_zero, root]
    exact density_root hk (hp u)
  exact interiorMinimizers hk hR (fun u => Real.rpow_pos_of_pos (hp u) _) hs
    (by rw [moment, he]; exact hm)

end ChristoffelMinkowski.Approximation
