module

public import ChristoffelMinkowski.WeakLimit
public import ChristoffelMinkowski.InterpolatedBody

/-!
# The approximation in Bryan, Ivaki and Scheuer, Section 7, pp. 2390–2391

We follow Lemma 7.1 and the proof of Corollary 1.2 in the published paper.
The two inputs on entropy points are the specializations needed from
M. N. Ivaki, *Deforming a hypersurface by Gauss curvature and support function*,
J. Funct. Anal. 271 (2016), Lem. 3.1 (p. 2140) and Thm. 7.1 (p. 2150).
The exponent is p = 1 − k and the ambient dimension is n + 1.
For k > 1, dividing the minimized energy by k − 1 preserves its minimizers.

We prove Hausdorff convergence of the interpolated bodies. The continuity
input then applies to their entropy points. The prescribed moment determines
the point at τ = 1. The hypotheses on the strict equation, compactness,
and constant rank are those of the limit argument in WeakLimit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ContDiff

namespace ChristoffelMinkowski.Approximation

open Homotopy WeakLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : Sphere E → ℝ} {k n : ℕ}

variable [FiniteDimensional ℝ E]

section Inputs

variable [MeasurableSpace E] (μ : Measure (Sphere E))

/-- The entropy point for exponent p = 1 − k. The minimization is over
the interior, as in [Iva16, Lem. 3.1]. -/
def EntropyPoint (k : ℕ) (h : Sphere E → ℝ) (z : E) : Prop :=
  z ∈ interior (body h) ∧ IsMinOn (energy μ k h) (interior (body h)) z

/-- Existence in [Iva16, Lem. 3.1], restricted to the interpolated supports.
The uniqueness of the point follows in Lean from the first moment. -/
def InteriorMinimizers (k : ℕ) (h : Sphere E → ℝ) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, IsCompact (body (interpolate h τ)) →
    Convex ℝ (body (interpolate h τ)) → (interior (body (interpolate h τ))).Nonempty →
    ChristoffelMinkowski.Support.IsSupport (body (interpolate h τ)) (interpolate h τ) →
    ∃ z, EntropyPoint μ k (interpolate h τ) z

/-- Continuity of the entropy point in Hausdorff distance, restricted to
the family Lτ as in [Iva16, Thm. 7.1]. -/
def EntropyContinuity (k : ℕ) (h : Sphere E → ℝ) : Prop :=
  ∀ z : ℝ → E, (∀ τ ∈ Icc (0 : ℝ) 1, EntropyPoint μ k (interpolate h τ) (z τ)) →
    Tendsto (fun τ => hausdorffDist (body (interpolate h τ)) (body h))
      (𝓝[<] (1 : ℝ)) (𝓝 0) →
    Tendsto z (𝓝[<] 1) (𝓝 (z 1))

end Inputs

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure (Sphere E))
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {φ : E → ℝ}

omit [BorelSpace E] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
private theorem choose_points (hc : Continuous h) (hp : ∀ u, 0 < h u)
    (hs : ∀ τ ∈ Icc (0 : ℝ) 1,
      ChristoffelMinkowski.Support.IsSupport (body (interpolate h τ)) (interpolate h τ))
    (hmin : InteriorMinimizers μ k h) :
    ∃ z : ℝ → E, (∀ τ ∈ Icc (0 : ℝ) 1, EntropyPoint μ k (interpolate h τ) (z τ)) ∧
      ∀ τ > (1 : ℝ), z τ = 0 := by
  classical
  have hex (τ : ℝ) (ht : τ ∈ Icc (0 : ℝ) 1) : ∃ z, EntropyPoint μ k (interpolate h τ) z := by
    have hi := interpolate_continuous hc τ
    exact hmin τ ht (compact_body hi) (convex_body _)
      ⟨0, (mem_interior_iff hi).mpr fun u => by
        rw [gap, inner_zero_left, sub_zero]
        exact interpolate_pos hp ht u⟩ (hs τ ht)
  let z := fun τ => if ht : τ ∈ Icc (0 : ℝ) 1 then (hex τ ht).choose else 0
  refine ⟨z, fun τ ht => ?_, fun τ hτ => ?_⟩
  · simpa only [z, dite_eq_left ht] using (hex τ ht).choose_spec
  · simp [z, hτ.not_ge]

omit [μ.IsOpenPosMeasure] in
theorem EntropyPoint.moment_eq_zero {z : E} (hk : 0 < k) (hc : Continuous h)
    (hz : EntropyPoint μ k h z) : moment μ k h z = 0 :=
  moment_eq_zero_of_isLocalMin μ hk hc ((mem_interior_iff hc).mp hz.1)
    (hz.2.isLocalMin (isOpen_interior.mem_nhds hz.1))

/-- The endpoint is determined by the prescribed moment. -/
theorem endpoint (hk : 0 < k) (hc : Continuous (root k φ))
    (hp : ∀ u : Sphere E, 0 < φ u.val) (hm : (∫ u, φ u.val • u.val ∂μ) = 0)
    {z : E} (hz : EntropyPoint μ k (root k φ) z) : z = 0 := by
  have h₀ (u) : 0 < gap (root k φ) 0 u := by
    rw [gap, inner_zero_left, sub_zero]
    exact Real.rpow_pos_of_pos (hp u) _
  have he : density k (root k φ) 0 = fun u => φ u.val := by
    funext u
    rw [density, gap, inner_zero_left, sub_zero, root, ← Real.rpow_mul_natCast (hp u).le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_neg_one, inv_inv]
  exact moment_unique μ hk hc ((mem_interior_iff hc).mp hz.1) h₀
    (EntropyPoint.moment_eq_zero μ hk hc hz) (by rwa [moment, he])

/-- Lemma 7.1 for every parameter in [0,1). The selected point minimizes
the integral throughout [0,1], including at the limiting body. -/
theorem lemma_7_1 (hk : 0 < k)
    (hc : ∀ u : Sphere E, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Sphere E, 0 < φ u.val)
    (hweak : ∀ (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (root k φ) r)
    (hmin : InteriorMinimizers μ k (root k φ)) :
    ∃ z : ℝ → E, (∀ τ ∈ Icc (0 : ℝ) 1, EntropyPoint μ k (interpolate (root k φ) τ) (z τ)) ∧
      (∀ τ > (1 : ℝ), z τ = 0) ∧
      ∀ τ ∈ Ico (0 : ℝ) 1, ‖z τ‖ ≤ 1 + sSup (range (root k φ)) ∧
        StrictData μ k (extension k φ (τ, z τ)) := by
  have hc' : Continuous (fun x : Sphere E => φ x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hc x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hf : Continuous (root k φ) := hc'.rpow_const (fun x => Or.inl (hp x).ne')
  have hf' (x) : 0 < root k φ x := Real.rpow_pos_of_pos (hp x) _
  obtain ⟨z, hz, hz'⟩ := choose_points μ hf hf'
    (fun _ ht => isSupport_interpolate_root hc hp hweak ht) hmin
  refine ⟨z, hz, hz', fun τ ht => ?_⟩
  have hpt := hz τ (Ico_subset_Icc_self ht)
  have hi := interpolate_continuous hf τ
  have hg := (mem_interior_iff hi).mp hpt.1
  obtain ⟨w, hw, _⟩ := lemma_7_1_of_minimizer μ hk ht hf hf' hweak
    ⟨z τ, hg, hpt.2.isLocalMin (isOpen_interior.mem_nhds hpt.1)⟩
  have he : w = z τ := moment_unique μ hk hi hw.1 hg hw.2.1
    (EntropyPoint.moment_eq_zero μ hk hi hpt)
  subst w
  refine ⟨hw.2.2.1, ?_, fun u => inv_pos.mpr (pow_pos (hg u) k), hw.2.1, hw.2.2.2⟩
  intro u
  have H := smooth_extension (k := k) (p := (τ, z τ)) (hc u) (hp u) (hg u)
  exact H.comp (f := fun y => ((τ, z τ), y)) u.val (contDiffAt_const.prodMk contDiffAt_id)

/-- The continuity theorem for entropy points applies after passing to
the Hausdorff limit. The extension by zero for τ > 1 allows the ordinary
two-sided limit in the theorem on spatial derivatives. -/
theorem tendsto_translation (hk : 0 < k)
    (hc : ∀ u : Sphere E, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Sphere E, 0 < φ u.val)
    (hm : (∫ u, φ u.val • u.val ∂μ) = 0)
    (hcont : EntropyContinuity μ k (root k φ)) {z : ℝ → E}
    (hz : ∀ τ ∈ Icc (0 : ℝ) 1, EntropyPoint μ k (interpolate (root k φ) τ) (z τ))
    (hz' : ∀ τ > (1 : ℝ), z τ = 0) : Tendsto z (𝓝 1) (𝓝 0) := by
  have hc' : Continuous (fun x : Sphere E => φ x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hc x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hf : Continuous (root k φ) := hc'.rpow_const (fun x => Or.inl (hp x).ne')
  have hf' (x) : 0 < root k φ x := Real.rpow_pos_of_pos (hp x) _
  have hone := hz 1 (right_mem_Icc.mpr zero_le_one)
  rw [interpolate_one] at hone
  have hend := endpoint μ hk hf hp hm hone
  have hleft := hcont z hz (tendsto_hausdorff hf hf')
  rw [hend] at hleft
  rw [← nhdsLT_sup_nhdsGE, tendsto_sup]
  refine ⟨hleft, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rcases (show 1 ≤ τ from hτ).eq_or_lt with he | hlt
  · exact he ▸ hend.symm
  · exact (hz' τ hlt).symm

/-- Smooth convergence of the globally constructed strict approximants. -/
theorem strict_sequence (hk : 0 < k)
    (hc : ∀ u : Sphere E, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Sphere E, 0 < φ u.val)
    (hm : (∫ u, φ u.val • u.val ∂μ) = 0)
    (hweak : ∀ (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (root k φ) r)
    (hmin : InteriorMinimizers μ k (root k φ))
    (hcont : EntropyContinuity μ k (root k φ)) :
    ∃ ψ : ℕ → E → ℝ, (∀ j, StrictData μ k (ψ j)) ∧ SmoothLimit ψ φ := by
  obtain ⟨z, hz, hz', hdata⟩ := lemma_7_1 μ hk hc hp hweak hmin
  have hlim := tendsto_translation μ hk hc hp hm hcont hz hz'
  obtain ⟨a, _, ha, hat⟩ := exists_seq_strictMono_tendsto_nhdsWithin (1 : ℝ)
  have ht := hat.mono_right nhdsWithin_le_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_nhds zero_lt_one))
  let τ := fun j => a (j + N)
  have H (j) : τ j ∈ Ico (0 : ℝ) 1 := ⟨hN _ (Nat.le_add_left _ _), ha _⟩
  have hτ : Tendsto τ atTop (𝓝 1) := ht.comp (tendsto_add_atTop_nat N)
  refine ⟨fun j => extension k φ (τ j, z (τ j)), fun j => (hdata _ (H j)).2, ?_⟩
  intro m
  have hd := smooth_convergence (φ := φ) hk (fun x hx => hc ⟨x, hx⟩)
    (fun x hx => hp ⟨x, hx⟩) hlim m
  rw [Metric.tendstoUniformlyOn_iff] at hd ⊢
  intro ε hε
  exact hτ.eventually (hd ε hε)

/-- The published proof of Corollary 1.2, conditional on the two entropy
inputs, solvability for strict data from Theorem 1.1, the compactness
consequence of [GM03, Thm. 3.3], and [GM03, Thm. 1.2]. -/
theorem corollary_1_2 (hk : 0 < k) (hkn : k < n)
    (hdim : Module.finrank ℝ E = n + 1)
    (hc : ∀ u : Sphere E, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Sphere E, 0 < φ u.val)
    (hm : (∫ u, φ u.val • u.val ∂μ) = 0)
    (hweak : ∀ (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (root k φ) r)
    (hmin : InteriorMinimizers μ k (root k φ))
    (hcont : EntropyContinuity μ k (root k φ))
    (hex : StrictExistence μ n k) (hcomp : Precompact μ n k φ)
    (hrank : Module.finrank ℝ E = n + 1 → k < n → FullRank n k φ) :
    ∃ S : Support E n, S.Strict ∧ S.Solves k φ := by
  obtain ⟨ψ, hs, hlim⟩ := strict_sequence μ hk hc hp hm hweak hmin hcont
  exact solve_limit μ hex hcomp (hrank hdim hkn) hs hlim

end ChristoffelMinkowski.Approximation
