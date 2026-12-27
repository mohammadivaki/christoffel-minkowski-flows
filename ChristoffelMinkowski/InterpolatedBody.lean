module

public import ChristoffelMinkowski.SupportCriterion

/-!
# Convex bodies in the interpolation of Section 7

We prove the interior criterion and Hausdorff convergence for intersections
of supporting half-spaces. The support function criterion is in SupportCriterion.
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

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma interpolate_continuous (hc : Continuous h) (τ : ℝ) :
    Continuous (interpolate h τ) := continuous_const.add (continuous_const.mul hc)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma interpolate_pos (hp : ∀ u, 0 < h u) {τ : ℝ} (ht : τ ∈ Icc (0 : ℝ) 1) :
    ∀ x, 0 < interpolate h τ x := by
  intro x
  rcases ht.1.eq_or_lt with he | hpos
  · simp [← he, interpolate]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hpos (hp x))

/-- Hausdorff convergence of Lτ to L₁. If h ≥ δ and 0 < δ ≤ 1, the
contraction by 1 − (1 − τ)/δ maps each body into the other for τ near 1. -/
theorem tendsto_hausdorff (hc : Continuous h) (hp : ∀ u, 0 < h u) :
    Tendsto (fun τ => hausdorffDist (body (interpolate h τ)) (body h))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨m, hm, hlo⟩ := isCompact_univ.exists_forall_le' hc.continuousOn (fun u _ => hp u)
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let δ := min 1 m
  let M := 1 + |b|
  have hδ : 0 < δ := lt_min zero_lt_one hm
  have h₁ : δ ≤ 1 := min_le_left _ _
  have hM : 0 ≤ M := by unfold M; positivity
  have hhi (u) : h u ≤ |b| := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (hb u (mem_univ _)).trans (le_abs_self _)
  have hc' : Continuous (fun t : ℝ => (1 - t) / δ * M) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (1 - t) / δ * M) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hc'.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => hausdorffDist_nonneg) ?_
  have hnear : ∀ᶠ τ in 𝓝[<] (1 : ℝ), 1 - δ ≤ τ :=
    (eventually_ge_nhds (sub_lt_self _ hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear, self_mem_nhdsWithin] with τ ha hτ
  have hτ' : τ < 1 := hτ
  let q := (1 - τ) / δ
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hτ'.le) hδ.le
  have hq' : q ≤ 1 := (div_le_one hδ).mpr (by linarith)
  have he : q * δ = 1 - τ := div_mul_cancel₀ _ hδ.ne'
  have hqτ : 1 - q ≤ τ := by linarith [mul_le_of_le_one_right hq h₁]
  have hdist (x : E) (hx : ‖x‖ ≤ M) : dist x ((1 - q) • x) ≤ q * M := by
    rw [dist_eq_norm, sub_smul, one_smul, sub_sub_cancel, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left hx hq
  have hi (u) : interpolate h τ u ≤ 1 - τ + h u :=
    add_le_add le_rfl (mul_le_of_le_one_left (hp u).le hτ'.le)
  apply hausdorffDist_le_of_mem_dist (mul_nonneg hq hM)
  · intro x hx
    refine ⟨(1 - q) • x, ?_, hdist x (body_norm_bound hx hM ?_)⟩
    · intro u
      rw [real_inner_smul_left]
      apply (mul_le_mul_of_nonneg_left ((hx u).trans (hi u)) (sub_nonneg.mpr hq')).trans
      have hδu : δ ≤ h u := (min_le_right _ _).trans (hlo u (mem_univ _))
      nlinarith [mul_le_mul_of_nonneg_left hδu hq, mul_nonneg hq (sub_nonneg.mpr hτ'.le)]
    · intro u
      unfold M
      exact (hi u).trans (add_le_add (sub_le_self _ (by linarith)) (hhi u))
  · intro x hx
    refine ⟨(1 - q) • x, ?_, hdist x (body_norm_bound hx hM fun u => (hhi u).trans
      (le_add_of_nonneg_left zero_le_one))⟩
    intro u
    rw [real_inner_smul_left]
    exact (mul_le_mul_of_nonneg_left (hx u) (sub_nonneg.mpr hq')).trans
      ((mul_le_mul_of_nonneg_right hqτ (hp u).le).trans (le_add_of_nonneg_left
        (sub_nonneg.mpr hτ'.le)))

omit [FiniteDimensional ℝ E] in
/-- The contact point of the interpolated body is the corresponding weighted
average of contact points of the unit ball and the original body. -/
theorem isSupport_interpolate (hs : Support.IsSupport (body h) h)
    {τ : ℝ} (ht : τ ∈ Icc (0 : ℝ) 1) :
    Support.IsSupport (body (interpolate h τ)) (interpolate h τ) := by
  intro u
  obtain ⟨x, hx, he⟩ := (hs u).1
  refine ⟨⟨(1 - τ) • u.val + τ • x, ?_, ?_⟩, ?_⟩
  · intro w
    have hu : ⟪u.val, w.val⟫ ≤ 1 := by simpa using real_inner_le_norm u.val w.val
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) hu)
      (mul_le_mul_of_nonneg_left (hx w) ht.1)
  · simp [inner_add_left, real_inner_smul_left, he, interpolate]
  · rintro _ ⟨y, hy, rfl⟩
    exact hy u

/-- In Lemma 7.1, the support function 1 − τ + τ φ^(−1/k) defines a convex
body for every τ ∈ [0,1], including the weakly convex endpoint. -/
theorem isSupport_interpolate_root {φ : E → ℝ} {k : ℕ}
    (hc : ∀ u : Sphere E, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Sphere E, 0 < φ u.val)
    (hr : ∀ (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (root k φ) r)
    {τ : ℝ} (ht : τ ∈ Icc (0 : ℝ) 1) :
    Support.IsSupport (body (interpolate (root k φ) τ)) (interpolate (root k φ) τ) := by
  apply isSupport_interpolate _ ht
  apply isSupport_of_radius (f := fun z => φ z ^ (-(1 : ℝ) / k)) _ _ hr
  · intro u
    exact ((hc u).rpow_const_of_ne (hp u).ne').differentiableAt (by simp)
  · exact fun u => Real.rpow_pos_of_pos (hp u) _

end ChristoffelMinkowski.Approximation
