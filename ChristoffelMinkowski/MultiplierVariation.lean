module

public import ChristoffelMinkowski.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Dependence of the global term in (1.4) on the support function

On the segment between two supports we differentiate the numerator and
denominator. Symmetry of the first variation transfers the linearization
from the difference of the supports to the two factors in the speed.
The resulting bound only involves the uniform norm of the difference.
-/

@[expose] public section
noncomputable section

namespace ChristoffelMinkowski

open MeasureTheory Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem rpow_lipschitz_interval {m M : ℝ} (hm : 0 < m) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc m M, ∀ y ∈ Icc m M,
      ‖y ^ a - x ^ a‖ ≤ C * ‖y - x‖ := by
  let d := fun x : ℝ => a * x ^ (a - 1)
  have hc : ContinuousOn d (Icc m M) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun _ hx => .inl (hm.trans_le hx.1).ne'))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C|, abs_nonneg _, fun _ hx _ hy => ?_⟩
  exact (convex_Icc (𝕜 := ℝ) m M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => z ^ a) (f' := d)
    (fun z (hz : z ∈ Icc m M) => (Real.hasDerivAt_rpow_const (.inl (hm.trans_le hz.1).ne')).hasDerivWithinAt)
    (fun z hz => (hC z hz).trans (le_abs_self _)) hx hy

variable [MeasurableSpace X] [OpensMeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]

/-- Differentiation under the integral for a path of continuous positive
densities. It suffices that the path be differentiable at the time in question. -/
theorem integral_rpow_deriv {p : ℝ → C(X, ℝ)} {t : ℝ} {w : C(X, ℝ)}
    (hd : HasDerivAt p w t) (hp : Positive (p t)) (a : ℝ) :
    HasDerivAt (fun s => ∫ u, p s u ^ a ∂ω)
      (a * pairing ω (fun u => p t u ^ (a - 1)) w) t := by
  obtain ⟨δ, hδ, hmin⟩ := isCompact_univ.exists_forall_le' hp.cont.continuousOn
    (fun u _ => hp.pos u)
  have hm := half_pos hδ
  let M := ‖p t‖ + δ / 2
  have hI : ∀ᶠ s in 𝓝 t, ∀ u, p s u ∈ Icc (δ / 2) M := by
    have hc : ContinuousAt (fun s => ‖p s - p t‖) t :=
      (hd.continuousAt.sub continuousAt_const).norm
    filter_upwards [hc.eventually_lt (continuousAt_const (y := δ / 2)) (by simpa using hm)] with s hs
    intro u
    have h₁ : |p s u - p t u| < δ / 2 :=
      (Real.norm_eq_abs _ ▸ (p s - p t).norm_coe_le_norm u : |p s u - p t u| ≤ _).trans_lt hs
    have h₂ : p t u ≤ ‖p t‖ :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (p t).norm_coe_le_norm u)
    exact ⟨by linarith [(abs_lt.mp h₁).1, hmin u (mem_univ u)], by
      unfold M
      linarith [(abs_lt.mp h₁).2]⟩
  have hc (s) (hs : ∀ u, p s u ∈ Icc (δ / 2) M) : Continuous (fun u => p s u ^ a) :=
    (p s).continuous.rpow_const (fun u => .inl (hm.trans_le (hs u).1).ne')
  let F := fun s u => slope (fun r => p r u ^ a) t s
  let D := fun u => a * (p t u ^ (a - 1) * w u)
  obtain ⟨C, hC, hL⟩ := rpow_lipschitz_interval (M := M) hm a
  have hB := hd.tendsto_slope.norm.eventually_lt_const (lt_add_one ‖w‖)
  have hn := hI.filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))
  have hFt : Tendsto (fun s => ∫ u, F s u ∂ω) (𝓝[≠] t) (𝓝 (∫ u, D u ∂ω)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * (‖w‖ + 1))
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hn] with s hs
      simp only [F, slope_def_field]
      exact ((hc s hs).sub (hc t hI.self_of_nhds) |>.div_const _).aestronglyMeasurable
    · filter_upwards [hn, hB] with s hs hbound
      refine Eventually.of_forall fun u => ?_
      have h := hL _ (hI.self_of_nhds u) _ (hs u)
      have h' := ((slope p t s).norm_coe_le_norm u).trans hbound.le
      calc
        ‖F s u‖ = ‖(s - t)⁻¹‖ * ‖p s u ^ a - p t u ^ a‖ := by
          unfold F
          rw [slope_def_module, norm_smul]
        _ ≤ ‖(s - t)⁻¹‖ * (C * ‖p s u - p t u‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = C * ‖slope p t s u‖ := by
          rw [mul_left_comm, slope_def_module]
          exact congrArg (C * ·) (norm_smul (s - t)⁻¹ (p s u - p t u)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h' hC
    · refine Eventually.of_forall fun u => ?_
      have he : HasDerivAt (fun s => p s u) (w u) t :=
        (ContinuousMap.evalCLM ℝ (M := ℝ) u).hasFDerivAt.comp_hasDerivAt t hd
      exact ((he.rpow_const (p := a) (.inl (hp.pos u).ne')).congr_deriv
        (show _ = D u by unfold D; ring)).tendsto_slope
  have he : (∫ u, D u ∂ω) = a * pairing ω (fun u => p t u ^ (a - 1)) w :=
    integral_const_mul _ _
  rw [← he, hasDerivAt_iff_tendsto_slope]
  apply hFt.congr'
  filter_upwards [hn] with s hs
  simp only [F, slope_def_field]
  rw [integral_div, integral_sub (integrable_cont ω (hc s hs))
    (integrable_cont ω (hc t hI.self_of_nhds))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E →L[ℝ] C(X, ℝ)} {P : E → C(X, ℝ)} {k : ℕ} {φ : X → ℝ}
    {x y : E} {δ N A B : ℝ}

/-- The two test functions are the terms in the speed. The constants A and B
bound the integrals of the absolute values of their first variations. -/
structure MultiplierBound (k : ℕ) (φ : X → ℝ) (S : E →L[ℝ] C(X, ℝ))
    (P : E → C(X, ℝ)) (x : E) (δ N A B : ℝ) : Prop where
  positive : Positive (P x)
  numerator : (∫ u, P x u ^ (((k : ℝ) - 1) / k) ∂ω) ≤ N
  denominator : δ ≤ ∫ u, φ u ^ (-(1 : ℝ) / k) * P x u ∂ω
  variation : ∃ (L : E →L[ℝ] C(X, ℝ)) (f g : E),
    HasFDerivAt P L x ∧ SymmetricVariation ω S L ∧
    (∀ u, S f u = φ u ^ (-(1 : ℝ) / k)) ∧ (∀ u, S g u = P x u ^ (-(1 : ℝ) / k)) ∧
    (∫ u, |L g u| ∂ω) ≤ A ∧ (∫ u, |L f u| ∂ω) ≤ B

private theorem abs_pairing_le (v w : C(X, ℝ)) (h : (∫ u, |w u| ∂ω) ≤ A) :
    |pairing ω v w| ≤ A * ‖v‖ := by
  calc
    |pairing ω v w| ≤ ∫ u, |v u * w u| ∂ω := abs_integral_le_integral_abs
    _ ≤ ∫ u, ‖v‖ * |w u| ∂ω := by
      refine integral_mono (integrable_cont ω (v.continuous.mul w.continuous).abs)
        ((integrable_cont ω w.continuous.abs).const_mul _) ?_
      intro u
      dsimp only
      rw [abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm u) (abs_nonneg _)
    _ ≤ A * ‖v‖ := by
      rw [integral_const_mul, mul_comm A]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

private theorem quotient_bound {d n d' n' R : ℝ} (hd : δ ≤ d) (hδ : 0 < δ)
    (hn₀ : 0 ≤ n) (hn : n ≤ N) (hn' : |n'| ≤ A * R) (hd' : |d'| ≤ B * R) :
    |(n' * d - n * d') / d ^ 2| ≤ (A / δ + N * B / δ ^ 2) * R := by
  have h := hδ.trans_le hd
  calc
    |(n' * d - n * d') / d ^ 2| = |n' / d - n * d' / d ^ 2| := by
      congr 1
      field_simp
    _ ≤ |n' / d| + |n * d' / d ^ 2| := abs_sub _ _
    _ = |n'| / d + n * |d'| / d ^ 2 := by
      simp only [abs_div, abs_mul, abs_of_nonneg hn₀, abs_of_pos h, abs_of_pos (sq_pos_of_pos h)]
    _ ≤ A * R / δ + N * (B * R) / δ ^ 2 := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_left (abs_nonneg _) hδ hd).trans
          (div_le_div_of_nonneg_right hn' hδ.le)
      · exact (div_le_div_of_nonneg_left (mul_nonneg hn₀ (abs_nonneg _))
          (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hd _)).trans
            (div_le_div_of_nonneg_right (mul_le_mul hn hd' (abs_nonneg _) (hn₀.trans hn))
              (sq_nonneg _))
    _ = _ := by ring

variable {ω}

omit [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure ω] in
theorem MultiplierBound.nonneg (h : MultiplierBound ω k φ S P x δ N A B) :
    0 ≤ N ∧ 0 ≤ A ∧ 0 ≤ B := by
  obtain ⟨_, _, _, _, _, _, _, ha, hb⟩ := h.variation
  exact ⟨(integral_nonneg (fun u =>
    (Real.rpow_pos_of_pos (h.positive.pos u) _).le)).trans h.numerator,
    (integral_nonneg (fun _ => abs_nonneg _)).trans ha,
    (integral_nonneg (fun _ => abs_nonneg _)).trans hb⟩

/-- At each time the numerator derivative has the factor (k−1)/k, which
lies in [0,1] and vanishes at k = 1. -/
theorem MultiplierBound.deriv (hk : 0 < k) (hδ : 0 < δ) {z : ℝ → E} {t : ℝ}
    {v : E} (h : MultiplierBound ω k φ S P (z t) δ N A B) (hz : HasDerivAt z v t) :
    ∃ b, HasDerivAt (fun r => multiplier ω k (P (z r)) φ) b t ∧
      |b| ≤ (A / δ + N * B / δ ^ 2) * ‖S v‖ := by
  obtain ⟨L, f, g, hL, hsym, hf, hg, ha, hb⟩ := h.variation
  have hp : HasDerivAt (fun r => P (z r)) (L v) t := hL.comp_hasDerivAt t hz
  let a := ((k : ℝ) - 1) / k
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := zero_lt_one.trans_le hk₁
  have ha₁ : 0 ≤ a := div_nonneg (sub_nonneg.mpr hk₁) hk₀.le
  have ha₂ : a ≤ 1 := (div_le_one hk₀).mpr (sub_le_self _ zero_le_one)
  have he : a - 1 = -(1 : ℝ) / k := by unfold a; field_simp; ring
  have hnum := integral_rpow_deriv ω hp h.positive a
  rw [he, ← funext hg, hsym g v] at hnum
  have hden := pairing_deriv ω (hasDerivAt_const t (S f)) hp
  have hz₀ : pairing ω (0 : C(X, ℝ)) (P (z t)) = 0 := by simp [pairing]
  rw [hz₀, zero_add, hsym f v, funext hf] at hden
  have hdpos := hδ.trans_le h.denominator
  refine ⟨_, hnum.div hden hdpos.ne', ?_⟩
  apply quotient_bound h.denominator hδ _ h.numerator _ (abs_pairing_le ω (S v) (L f) hb)
  · exact integral_nonneg (fun u => (Real.rpow_pos_of_pos (h.positive.pos u) _).le)
  · rw [abs_mul, abs_of_nonneg ha₁]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha₂).trans (abs_pairing_le ω (S v) (L g) ha)

/-- The nonlocal term is Lipschitz with respect to the uniform distance between
supports under uniform bounds on the interpolating segment. -/
theorem multiplier_lipschitz (hk : 0 < k) (hδ : 0 < δ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, MultiplierBound ω k φ S P (x + t • (y - x)) δ N A B) :
    |multiplier ω k (P x) φ - multiplier ω k (P y) φ| ≤
      (A / δ + N * B / δ ^ 2) * ‖S x - S y‖ := by
  let z := fun t : ℝ => x + t • (y - x)
  let m := fun t => multiplier ω k (P (z t)) φ
  have hz (t : ℝ) : HasDerivAt z (y - x) t := by
    simpa only [one_smul, z] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt m (deriv m t) t ∧
        ‖deriv m t‖ ≤ (A / δ + N * B / δ ^ 2) * ‖S (y - x)‖ := by
    obtain ⟨b, hb, H⟩ := (h t ht).deriv hk hδ (hz t)
    have he : deriv m t = b := hb.deriv
    rw [he, Real.norm_eq_abs]
    exact ⟨hb, H⟩
  have H := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := m) (f' := deriv m) (fun t ht => (hd t ht).1.hasDerivWithinAt)
    (fun t ht => (hd t ht).2) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [norm_sub_rev, map_sub, norm_sub_rev (S y)] at H
  simpa [m, z, Real.norm_eq_abs] using H


/-- A family of positive densities with symmetric first variation on K.
The functions f and g take values in the domain of the linearizations. -/
structure MultiplierFamily (ω : Measure X) (k : ℕ) (φ : X → ℝ)
    (S : E →L[ℝ] C(X, ℝ)) (P : E → C(X, ℝ)) (K : Set E) where
  f : E
  g : E → E
  L : E → E →L[ℝ] C(X, ℝ)
  positive : ∀ x ∈ K, Positive (P x)
  data : ∀ u, S f u = φ u ^ (-(1 : ℝ) / k)
  power : ∀ x ∈ K, ∀ u, S (g x) u = P x u ^ (-(1 : ℝ) / k)
  derivative : ∀ x ∈ K, HasFDerivAt P (L x) x
  symmetric : ∀ x ∈ K, SymmetricVariation ω S (L x)
  continuous_L : ContinuousOn L K
  continuous_g : ContinuousOn g K

namespace MultiplierFamily

variable {K : Set E} (h : MultiplierFamily ω k φ S P K)

private theorem abs_integral_bound {D : Type*} [TopologicalSpace D] {K : Set D}
    (hK : IsCompact K) {G : D → C(X, ℝ)} (hc : ContinuousOn G K) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ K, (∫ u, |G x u| ∂ω) ≤ B := by
  have H : ContinuousOn (fun x => ∫ u, |G x u| ∂ω) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_integral_compact ω (f := fun x : K => fun u => |G x.val u|)
      (((hc.domRestrict.comp continuous_fst).eval continuous_snd).abs)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn H
  refine ⟨|B|, abs_nonneg _, fun x hx => ?_⟩
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (hB x hx).trans (le_abs_self _)

variable [Nonempty X] [ω.IsOpenPosMeasure]

/-- Uniform estimates on a compact parameter set. In the comparison proof
the parameters are time and the affine coordinate on the segment. -/
theorem parameter_bounds {D : Type*} [TopologicalSpace D] {K : Set D}
    {s : D → E} {L : D → E →L[ℝ] C(X, ℝ)} {f : E} {g : D → E}
    (hK : IsCompact K) (hφ : Positive φ) (hp : ∀ x ∈ K, Positive (P (s x)))
    (hf : ∀ u, S f u = φ u ^ (-(1 : ℝ) / k))
    (hg : ∀ x ∈ K, ∀ u, S (g x) u = P (s x) u ^ (-(1 : ℝ) / k))
    (hD : ∀ x ∈ K, HasFDerivAt P (L x) (s x))
    (hsym : ∀ x ∈ K, SymmetricVariation ω S (L x))
    (hc : ContinuousOn (fun x => P (s x)) K)
    (hfL : ContinuousOn (fun x => L x f) K) (hgL : ContinuousOn (fun x => L x (g x)) K) :
    ∃ δ N A B : ℝ, 0 < δ ∧ 0 ≤ N ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x ∈ K, MultiplierBound ω k φ S P (s x) δ N A B := by
  have he : Continuous (fun w : K × X => P (s w.1.val) w.2) :=
    (hc.domRestrict.comp continuous_fst).eval continuous_snd
  have hn : ContinuousOn (fun x => ∫ u, P (s x) u ^ (((k : ℝ) - 1) / k) ∂ω) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_integral_compact ω
      (f := fun x : K => fun u => P (s x.val) u ^ (((k : ℝ) - 1) / k))
      (he.rpow_const (fun w => .inl ((hp _ w.1.prop).pos w.2).ne'))
  have hd : ContinuousOn (fun x => ∫ u, φ u ^ (-(1 : ℝ) / k) * P (s x) u ∂ω) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_integral_compact ω
      (f := fun x : K => fun u => φ u ^ (-(1 : ℝ) / k) * P (s x.val) u)
      (((hφ.power _).cont.comp continuous_snd).mul he)
  obtain ⟨δ, hδ, hδ'⟩ := hK.exists_forall_le' hd
    (fun x hx => ((hφ.power _).mul (hp x hx)).integral_pos ω)
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn hn
  obtain ⟨A, hA, hA'⟩ := abs_integral_bound (ω := ω) hK
    hgL
  obtain ⟨B, hB, hB'⟩ := abs_integral_bound (ω := ω) hK
    hfL
  refine ⟨δ, |N|, A, B, hδ, abs_nonneg _, hA, hB, fun x hx =>
    ⟨hp x hx, ?_, hδ' x hx, L x, f, g x, hD x hx,
      hsym x hx, hf, hg x hx, hA' x hx, hB' x hx⟩⟩
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (hN x hx).trans (le_abs_self _)

include h

/-- On a compact set of admissible supports, the four bounds are uniform. -/
theorem bounds (hK : IsCompact K) (hφ : Positive φ) :
    ∃ δ N A B : ℝ, 0 < δ ∧ 0 ≤ N ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x ∈ K, MultiplierBound ω k φ S P x δ N A B := by
  have hc : ContinuousOn P K := fun x hx => (h.derivative x hx).continuousAt.continuousWithinAt
  exact parameter_bounds (s := id) hK hφ h.positive h.data h.power h.derivative
    h.symmetric hc (h.continuous_L.clm_apply (continuousOn_const (c := h.f)))
    (h.continuous_L.clm_apply h.continuous_g)

/-- The same Lipschitz constant works for every segment contained in K. -/
theorem lipschitz (hk : 0 < k) (hK : IsCompact K) (hφ : Positive φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : E, (∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ K) →
      |multiplier ω k (P x) φ - multiplier ω k (P y) φ| ≤ M * ‖S x - S y‖ := by
  obtain ⟨δ, N, A, B, hδ, hN, hA, hB, hb⟩ := h.bounds hK hφ
  refine ⟨A / δ + N * B / δ ^ 2, by positivity, fun x y hxy =>
    multiplier_lipschitz hk hδ fun t ht => hb _ (hxy t ht)⟩

end MultiplierFamily

end ChristoffelMinkowski
