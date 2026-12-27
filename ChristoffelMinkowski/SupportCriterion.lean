module

public import ChristoffelMinkowski.SupportBody
public import ChristoffelMinkowski.SupportBounds
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Module

/-!
# The support function criterion

Along a unit speed great circle write g for the restriction of h.
For 0 ≤ t ≤ T ≤ π the derivative of
g(t) cos(T − t) + g′(t) sin(T − t) is (g″(t) + g(t)) sin(T − t).
Its sign implies the supporting inequality at the initial direction.
-/

public section
noncomputable section

open Set Filter Topology InnerProductSpace Real
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Approximation

open Homotopy
open WeakLimit (Sphere)

lemma comparison {g : ℝ → ℝ} {T : ℝ} (hT : T ∈ Icc 0 π)
    (hg : ∀ t, HasDerivAt g (deriv g t) t ∧
      ∃ r ≥ 0, HasDerivAt (deriv g) (r - g t) t) :
    g 0 * cos T + deriv g 0 * sin T ≤ g T := by
  let F := fun t => g t * cos (T - t) + deriv g t * sin (T - t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ a ≥ 0, HasDerivAt F a t := by
    obtain ⟨h, r, hr, h'⟩ := hg t
    have hu := (hasDerivAt_id' t).const_sub T
    refine ⟨r * sin (T - t), mul_nonneg hr
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2)
        ((sub_le_self T ht.1).trans hT.2)), ?_⟩
    exact ((h.mul hu.cos).add (h'.mul hu.sin)).congr_deriv (by ring)
  have hm : MonotoneOn F (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · intro t ht
      obtain ⟨_, _, ha⟩ := hd t ht
      exact ha.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, _, ha⟩ := hd t (interior_subset ht)
      exact ha.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, h, ha⟩ := hd t (interior_subset ht)
      exact ha.deriv.symm ▸ h
  simpa [F] using hm (left_mem_Icc.mpr hT.1) (right_mem_Icc.mpr hT.1) hT.1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : Sphere E → ℝ}

lemma radius_along_circle
    (hr : ∀ (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0), ∃ r ≥ 0, HasRadius u v ho h r)
    (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0) (t : ℝ) :
    let g := fun s => h (circle u v ho s)
    HasDerivAt g (deriv g t) t ∧ ∃ r ≥ 0, HasDerivAt (deriv g) (r - g t) t := by
  let g := fun s => h (circle u v ho s)
  let a := circle u v ho t
  let b := circle u v ho (t + π / 2)
  have hab : ⟪a.val, b.val⟫ = 0 := by
    simp [a, b, circle, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, ho, show ⟪v.val, u.val⟫ = 0 by rw [real_inner_comm, ho],
      cos_add_pi_div_two, sin_add_pi_div_two]
    ring
  obtain ⟨r, hr', d, hd, he⟩ := hr a b hab
  have H : (fun s => h (circle a b hab s)) = fun s => g (s + t) := by
    funext s
    apply congrArg h
    apply Subtype.ext
    simp only [a, b, circle, cos_add, sin_add,
      sin_pi_div_two, cos_pi_div_two]
    module
  rw [H] at hd
  have hs : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuousAt_id' (y := t)).sub_const t
  have hder : ∀ᶠ s in 𝓝 t, HasDerivAt g (d (s - t)) s := by
    filter_upwards [hs.eventually hd] with s h
    simpa [Function.comp_def] using h.comp s ((hasDerivAt_id' s).sub_const t)
  refine ⟨hder.self_of_nhds.differentiableAt.hasDerivAt, r, hr', ?_⟩
  have he' : HasDerivAt d (r - g t) (t - t) := by rw [sub_self]; exact he
  have hh : HasDerivAt (fun s => d (s - t)) (r - g t) t := by
    simpa [Function.comp_def] using he'.comp (h := fun s => s - t) t ((hasDerivAt_id' t).sub_const t)
  exact hh.congr_of_eventuallyEq (hder.mono fun _ hx => hx.deriv)

lemma circle_or_parallel (u w : Sphere E) :
    w = u ∨ w = -u ∨ ∃ (v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0) (T : ℝ),
      T ∈ Icc 0 π ∧ w = circle u v ho T := by
  let c := ⟪w.val, u.val⟫
  let d := w.val - c • u.val
  have h : ‖d‖ ^ 2 = 1 - c ^ 2 := by
    unfold d
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right]
    simp [c, sq_abs]
    ring
  by_cases he : d = 0
  · have hh : c ^ 2 = 1 := by rw [he, norm_zero] at h; linarith
    have hw : w.val = c • u.val := sub_eq_zero.mp he
    rcases sq_eq_one_iff.mp hh with hp | hn
    · exact Or.inl (Subtype.ext (by simpa only [hp, one_smul] using hw))
    · exact Or.inr (Or.inl (Subtype.ext (by simpa [hn] using hw)))
  have hp := norm_pos_iff.mpr he
  let v : Sphere E := ⟨‖d‖⁻¹ • d, by simp [norm_smul, hp.ne']⟩
  have ho : ⟪u.val, v.val⟫ = 0 := by
    rw [real_inner_comm]
    change ⟪‖d‖⁻¹ • d, u.val⟫ = 0
    simp [d, c, real_inner_smul_left, inner_sub_left]
  refine Or.inr (Or.inr ⟨v, ho, arccos c, ⟨arccos_nonneg c, arccos_le_pi c⟩, ?_⟩)
  have hc : |c| ≤ 1 := by simpa [c] using abs_real_inner_le_norm w.val u.val
  apply Subtype.ext
  change w.val = cos (arccos c) • u.val + sin (arccos c) • ‖d‖⁻¹ • d
  rw [cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2, sin_arccos, ← h, Real.sqrt_sq hp.le,
    smul_inv_smul₀ hp.ne']
  exact (add_sub_cancel _ _).symm

variable [FiniteDimensional ℝ E]

/-- A positive function with nonnegative support Hessian is the support function
of the intersection of its supporting half-spaces. -/
theorem isSupport_of_radius {f : E → ℝ}
    (hf : ∀ u : Sphere E, DifferentiableAt ℝ f u.val)
    (hp : ∀ u : Sphere E, 0 < f u.val)
    (hr : ∀ (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (fun w => f w.val) r) :
    Support.IsSupport (body (fun w => f w.val)) (fun w => f w.val) := by
  intro u
  let L := fderiv ℝ f u.val
  let x := (f u.val - L u.val) • u.val + (toDual ℝ E).symm L
  have hx : ⟪x, u.val⟫ = f u.val := by
    simp [x, inner_add_left, real_inner_smul_left, toDual_symm_apply]
  refine ⟨⟨x, ?_, hx⟩, ?_⟩
  · intro w
    rcases circle_or_parallel u w with rfl | rfl | ⟨v, ho, T, hT, rfl⟩
    · exact hx.le
    · rw [coe_neg_sphere, inner_neg_right, hx]
      exact (neg_nonpos.mpr (hp u).le).trans (hp (-u)).le
    have hv : ⟪x, v.val⟫ = L v.val := by
      simp [x, inner_add_left, real_inner_smul_left, toDual_symm_apply, ho]
    let c := fun t => (circle u v ho t).val
    have h0 : c 0 = u.val := by simp [c, circle]
    have hc : HasDerivAt c v.val 0 := by
      simpa [c, circle] using!
        (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
    have hd : HasFDerivAt f L (c 0) := by rw [h0]; exact (hf u).hasFDerivAt
    have hm := comparison (g := f ∘ c) hT (radius_along_circle hr u v ho)
    rw [(hd.comp_hasDerivAt 0 hc).deriv, Function.comp_apply, h0] at hm
    change ⟪x, cos T • u.val + sin T • v.val⟫ ≤ _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hv, mul_comm, mul_comm (sin T)]
    exact hm
  · rintro _ ⟨y, hy, rfl⟩
    exact hy u


end ChristoffelMinkowski.Approximation
