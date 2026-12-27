module

public import ChristoffelMinkowski.CurvatureEstimates
public import ChristoffelMinkowski.Pinching
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Persistence of the interior ball in Lemma 5.1

The lower bound for the time derivative of the squared distance at a
spatial minimum is available while the center belongs to the body.
We apply the comparison up to first contact with a concentric ball
of radius less than 2δ. The case of radius zero keeps the center inside.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped RealInnerProductSpace
namespace ChristoffelMinkowski.Curvature

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "S" => sphere (0 : E) 1

/-- The gap at each supporting plane controls inclusion of a closed ball. -/
theorem closedBall_iff {K : Set E} {s : S → ℝ} {x₀ : E} {r : ℝ} (hr : 0 ≤ r)
    (hK : ∀ z, z ∈ K ↔ ∀ u : S, ⟪z, u.val⟫ ≤ s u) :
    closedBall x₀ r ⊆ K ↔ ∀ u : S, r ≤ s u - ⟪x₀, u.val⟫ := by
  constructor
  · intro h u
    have hz : x₀ + r • u.val ∈ closedBall x₀ r := by
      simp [mem_closedBall, dist_eq_norm, norm_smul, norm_eq_of_mem_sphere u, abs_of_nonneg hr]
    have hi := (hK _).mp (h hz) u
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u, one_pow, mul_one] at hi
    linarith
  · intro h z hz
    refine (hK z).mpr fun u => ?_
    have hi := real_inner_le_norm (z - x₀) u.val
    rw [inner_sub_left, norm_eq_of_mem_sphere u, mul_one, ← dist_eq_norm] at hi
    linarith [mem_closedBall.mp hz, h u]

/-- At first contact the point of tangency lies on the boundary. -/
theorem contact_frontier {K : Set E} {s : S → ℝ} {x₀ : E} {r : ℝ} (hr : 0 ≤ r)
    (hK : ∀ z, z ∈ K ↔ ∀ u : S, ⟪z, u.val⟫ ≤ s u)
    (hin : closedBall x₀ r ⊆ K) {u : S} (he : s u - ⟪x₀, u.val⟫ = r) :
    x₀ + r • u.val ∈ frontier K := by
  have hz : x₀ + r • u.val ∈ closedBall x₀ r := by
    simp [mem_closedBall, dist_eq_norm, norm_smul, norm_eq_of_mem_sphere u, abs_of_nonneg hr]
  refine ⟨subset_closure (hin hz), ?_⟩
  intro hi
  obtain ⟨ρ, hρ, hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hc := (closedBall_iff hρ.le hK).mp hb u
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere u, one_pow, mul_one] at hc
  linarith

variable [FiniteDimensional ℝ E] [TopologicalSpace X] [CompactSpace X]
  {a b δ Λ : ℝ} {K : ℝ → Set E} {s : ℝ → (sphere (0 : E) 1) → ℝ} {x : ℝ → X → E} {x₀ : E}

private theorem first_contact_on {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {w : ℝ → Y → ℝ} (hc : ContinuousOn (fun p : ℝ × Y => w p.1 p.2) (Icc a b ×ˢ univ))
    (h₀ : ∀ y, 0 < w a y) (hab : a ≤ b) (hbad : ∃ y, w b y ≤ 0) :
    ∃ t ∈ Icc a b, ∃ y, w t y = 0 ∧ (∀ z, 0 ≤ w t z) ∧
      ∀ q ∈ Ico a t, ∀ z, 0 < w q z := by
  let v (t : ℝ) (y : Y) := w (a + t) y
  have hc' : ContinuousOn (fun p : ℝ × Y => v p.1 p.2) (Icc 0 (b - a) ×ˢ univ) := by
    refine hc.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn ?_
    rintro ⟨t, y⟩ ⟨⟨ht, ht'⟩, hy⟩
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, hy⟩
  have hbad' : ∃ t ∈ Icc 0 (b - a), ∃ y, v t y ≤ 0 :=
    ⟨_, right_mem_Icc.mpr (sub_nonneg.mpr hab), by simpa [v] using hbad⟩
  obtain ⟨t, ⟨ht, ht'⟩, y, he, hn, hb⟩ :=
    first_contact hc' (fun y => by simpa [v] using h₀ y) hbad'
  refine ⟨a + t, ⟨by linarith, by linarith⟩, y, he, hn, ?_⟩
  rintro q ⟨hq, hq'⟩ z
  simpa [v] using hb (q - a) ⟨by linarith, by linarith⟩ z

/-- Lemma 5.1 for a family of convex bodies described by their supporting
half-spaces. The boundary parametrization x runs over the entire frontier.
The differential inequality is required only while the center belongs to K. -/
theorem interior_ball (hab : a ≤ b) (hδ : 0 < δ) (hΛ : 0 < Λ)
    (ht : b - a ≤ 6 * δ^2 / Λ)
    (hK : ∀ t ∈ Icc a b, ∀ z, z ∈ K t ↔ ∀ u : S, ⟪z, u.val⟫ ≤ s t u)
    (hs : ContinuousOn (fun p : ℝ × S => s p.1 p.2) (Icc a b ×ˢ univ))
    (hfront : ∀ t ∈ Icc a b, range (x t) = frontier (K t))
    (hc : ContinuousOn (fun p : ℝ × X => x p.1 p.2) (Icc a b ×ˢ univ))
    (h₀ : closedBall x₀ (4 * δ) ⊆ K a)
    (hd : ∀ t ∈ Ioc a b, x₀ ∈ K t → ∀ y, IsMinOn (fun z => dist (x t z) x₀ ^ 2) univ y →
      ∃ d, HasDerivAt (fun r => dist (x r y) x₀ ^ 2) d t ∧ -(2 * Λ) ≤ d) :
    closedBall x₀ (2 * δ) ⊆ K b := by
  have hi := (closedBall_iff (by positivity) (hK a (left_mem_Icc.mpr hab))).mp h₀
  have hw (y) : (4 * δ)^2 ≤ dist (x a y) x₀ ^ 2 := by
    have hy : x a y ∈ frontier (K a) := by
      rw [← hfront a (left_mem_Icc.mpr hab)]
      exact mem_range_self y
    have hm : 4 * δ ≤ dist (x a y) x₀ := by
      by_contra! h
      exact hy.2 (interior_maximal (ball_subset_closedBall.trans h₀) isOpen_ball (mem_ball.mpr h))
    exact pow_le_pow_left₀ (by positivity) hm _
  apply (closedBall_iff (by positivity) (hK b (right_mem_Icc.mpr hab))).mpr
  intro u
  by_contra! hu
  let r := max 0 (s b u - ⟪x₀, u.val⟫)
  have hr : 0 ≤ r := le_max_left _ _
  have hr' : r < 2 * δ := max_lt (by positivity) hu
  let w (t : ℝ) (v : S) := s t v - ⟪x₀, v.val⟫ - r
  have hcw : ContinuousOn (fun p : ℝ × S => w p.1 p.2) (Icc a b ×ˢ univ) :=
    (hs.sub (continuous_const.inner (continuous_subtypeVal.comp continuous_snd)).continuousOn).sub
      continuousOn_const
  have hpos (v) : 0 < w a v := sub_pos.mpr (by linarith [hi v])
  obtain ⟨t, htime, v, heq, hnow, hbefore⟩ := first_contact_on (w := w) hcw hpos hab
    ⟨u, sub_nonpos.mpr (le_max_right _ _)⟩
  have hin : closedBall x₀ r ⊆ K t :=
    (closedBall_iff hr (hK t htime)).mpr fun j => sub_nonneg.mp (hnow j)
  have hcenter (q) (hq : q ∈ Ioc a t) : x₀ ∈ K q := by
    rcases hq.2.eq_or_lt with h | h
    · exact h.symm ▸ hin (mem_closedBall_self hr)
    · apply (hK q ⟨hq.1.le, h.le.trans htime.2⟩ _).mpr
      exact fun j => sub_nonneg.mp (hr.trans (sub_pos.mp (hbefore q ⟨hq.1.le, h⟩ j)).le)
  have hz := contact_frontier hr (hK t htime) hin (u := v) (sub_eq_zero.mp heq)
  rw [← hfront t htime] at hz
  obtain ⟨y, hy⟩ := hz
  have hwc : ContinuousOn (fun p : ℝ × X => dist (x p.1 p.2) x₀ ^ 2) (Icc a b ×ˢ univ) := by
    simp only [dist_eq_norm]
    exact (hc.sub continuousOn_const).norm.pow 2
  have hl := squared_distance_lower (w := fun q z => dist (x q z) x₀ ^ 2)
    htime.1 hΛ ((sub_le_sub htime.2 (le_refl a)).trans ht)
    (hwc.mono (prod_mono (Icc_subset_Icc_right htime.2) (Subset.refl _))) hw
    (fun q hq => hd q ⟨hq.1, hq.2.trans htime.2⟩ (hcenter q hq)) y
  rw [hy] at hl
  have he : dist (x₀ + r • v.val) x₀ = r := by
    simp [dist_eq_norm, norm_smul, norm_eq_of_mem_sphere v, abs_of_nonneg hr]
  rw [he] at hl
  exact (pow_lt_pow_left₀ hr' hr (by decide : (2 : ℕ) ≠ 0)).not_ge hl

/-- The time in Lemma 5.1 can be taken to be 6δ² / Λ. The interval ends
earlier if the maximal time of existence is reached. -/
theorem lemma_5_1 {T : ℝ} (hδ : 0 < δ) (hΛ : 0 < Λ)
    (hK : ∀ t ∈ Ico a T, ∀ z, z ∈ K t ↔ ∀ u : S, ⟪z, u.val⟫ ≤ s t u)
    (hs : ContinuousOn (fun p : ℝ × S => s p.1 p.2) (Ico a T ×ˢ univ))
    (hfront : ∀ t ∈ Ico a T, range (x t) = frontier (K t))
    (hc : ContinuousOn (fun p : ℝ × X => x p.1 p.2) (Ico a T ×ˢ univ))
    (h₀ : closedBall x₀ (4 * δ) ⊆ K a)
    (hd : ∀ t ∈ Ioo a T, x₀ ∈ K t → ∀ y, IsMinOn (fun z => dist (x t z) x₀ ^ 2) univ y →
      ∃ d, HasDerivAt (fun r => dist (x r y) x₀ ^ 2) d t ∧ -(2 * Λ) ≤ d) :
    0 < 6 * δ^2 / Λ ∧ ∀ t ∈ Ico a (min (a + 6 * δ^2 / Λ) T), closedBall x₀ (2 * δ) ⊆ K t := by
  refine ⟨by positivity, ?_⟩
  rintro t ⟨ht, ht'⟩
  obtain ⟨hstep, hT⟩ := lt_min_iff.mp ht'
  have hsub : Icc a t ⊆ Ico a T := fun _ h => ⟨h.1, h.2.trans_lt hT⟩
  refine interior_ball ht hδ hΛ (by linarith) (fun q hq => hK q (hsub hq))
    (hs.mono (prod_mono hsub (Subset.refl _))) (fun q hq => hfront q (hsub hq))
    (hc.mono (prod_mono hsub (Subset.refl _))) h₀ ?_
  exact fun q hq => hd q ⟨hq.1, hq.2.trans_lt hT⟩

end ChristoffelMinkowski.Curvature
