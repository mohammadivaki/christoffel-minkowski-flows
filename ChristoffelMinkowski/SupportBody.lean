module

public import ChristoffelMinkowski.SupportData
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Intersections of supporting half-spaces
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ContDiff

namespace ChristoffelMinkowski.Approximation

open Homotopy WeakLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : Sphere E → ℝ} {k n : ℕ}

/-- The intersection of the closed supporting half-spaces. -/
def body (h : Sphere E → ℝ) : Set E :=
  {z | ∀ u : Sphere E, ⟪z, u.val⟫ ≤ h u}

theorem convex_body (h : Sphere E → ℝ) : Convex ℝ (body h) := by
  intro x hx y hy a b ha hb hab u
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx u) ha)
    (mul_le_mul_of_nonneg_left (hy u) hb)).trans_eq (by rw [← add_mul, hab, one_mul])

theorem body_norm_bound {x : E} (hx : x ∈ body h) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ u, h u ≤ M) : ‖x‖ ≤ M := by
  by_cases hn : x = 0
  · simpa only [hn, norm_zero] using hM
  have hp := norm_pos_iff.mpr hn
  let u : Sphere E := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hp.ne']⟩
  have he : ⟪x, u.val⟫ = ‖x‖ := by
    change ⟪x, ‖x‖⁻¹ • x⟫ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  exact he ▸ (hx u).trans (hu u)

variable [FiniteDimensional ℝ E]

theorem compact_body (hc : Continuous h) : IsCompact (body h) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hclosed : IsClosed (body h) := by
    unfold body
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (continuous_id.inner continuous_const) continuous_const
  refine (isCompact_closedBall (0 : E) |M|).of_isClosed_subset hclosed fun x hx => ?_
  rw [mem_closedBall, dist_zero_right]
  refine body_norm_bound hx (abs_nonneg _) fun u => ?_
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (hM u (mem_univ _)).trans (le_abs_self _)

theorem mem_interior_iff (hc : Continuous h) {z : E} :
    z ∈ interior (body h) ↔ ∀ u, 0 < gap h z u := by
  constructor
  · intro hz u
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hm : z + r • u.val ∈ body h := by
      apply hball
      simp [mem_closedBall, dist_eq_norm, norm_smul, norm_eq_of_mem_sphere u, abs_of_pos hr]
    have H := hm u
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u, one_pow, mul_one] at H
    exact sub_pos.mpr ((lt_add_of_pos_right _ hr).trans_le H)
  · intro hz
    have H : ∀ᶠ y in 𝓝 z, ∀ u ∈ (univ : Set (Sphere E)), 0 < gap h y u := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro u _
      have hgap : Continuous (fun p : E × Sphere E => gap h p.1 p.2) :=
        (hc.comp continuous_snd).sub (continuous_fst.inner (continuous_subtypeVal.comp continuous_snd))
      exact continuousAt_const.eventually_lt hgap.continuousAt (hz u)
    exact mem_interior_iff_mem_nhds.mpr
      (H.mono fun _ hy u => (sub_pos.mp (hy u (mem_univ _))).le)

/-- The reciprocal k-th root of the data on the sphere. -/
def root (k : ℕ) (φ : E → ℝ) (u : Sphere E) : ℝ := φ u.val ^ (-(1 : ℝ) / k)

end ChristoffelMinkowski.Approximation
