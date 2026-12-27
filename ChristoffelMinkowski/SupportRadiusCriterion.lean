module

public import ChristoffelMinkowski.SupportRadiusBasic

/-!
# Characterization of support functions by the radius form

In positive sphere dimension, comparison along great circles also proves
the converse, with no restriction on the location of the origin.
Antipodal points are joined by a half great circle.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski

open Spherical ConvexBody Homotopy

variable {n : ℕ} {K : ConvexBody (Ambient n)} {u v : Directions n}
    {ho : ⟪u.val,v.val⟫ = 0} {r : ℝ}

namespace Paper

open Approximation

private theorem join_antipode (hn : 0 < n) (u : Directions n) :
    ∃ (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), -u = circle u v ho Real.pi := by
  let e := stdOrthonormalBasis ℝ (Tangent u)
  have he : 0 < Module.finrank ℝ (Tangent u) := by
    rw [show Module.finrank ℝ (Tangent u) = n from finrank_orth_span_sphere (Nat.succ_pos n) u]
    exact hn
  let w := e ⟨0,he⟩
  let v : Directions n := ⟨w.val, mem_sphere_zero_iff_norm.mpr (e.norm_eq_one _)⟩
  have ho : ⟪u.val,v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
  exact ⟨v, ho, Subtype.ext (by simp [circle])⟩

private theorem support_comparison (hn : 0 < n) {f : Ambient n → ℝ}
    (hf : ∀ u : Directions n, ContDiffAt ℝ 2 f u.val)
    (hr : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
      0 ≤ radius (fun w => f w.val) u v ho) :
    Support.IsSupport (body (fun w => f w.val)) (fun w => f w.val) := by
  have hh (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
      ∃ r ≥ 0, HasRadius u v ho (fun w => f w.val) r :=
    ⟨_, hr u v ho, hasRadius_c2 (hf u) v ho⟩
  intro u
  let x := (f u.val - fderiv ℝ f u.val u.val) • u.val + gradient f u.val
  have hx : ⟪x,u.val⟫ = f u.val := by
    simp [x, inner_add_left, real_inner_smul_left, inner_gradient_left]
  have hc (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) (t : ℝ)
      (ht : t ∈ Icc 0 Real.pi) : ⟪x,(circle u v ho t).val⟫ ≤ f (circle u v ho t).val := by
    have hv : ⟪x,v.val⟫ = fderiv ℝ f u.val v.val := by
      simp [x, inner_add_left, real_inner_smul_left, inner_gradient_left, ho]
    let c := fun z => (circle u v ho z).val
    have h₀ : c 0 = u.val := by simp [c,circle]
    have hd : HasDerivAt c v.val 0 := by
      simpa [c,circle] using!
        (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
    have hg : HasFDerivAt f (fderiv ℝ f u.val) (c 0) := by
      rw [h₀]; exact ((hf u).differentiableAt two_ne_zero).hasFDerivAt
    have hm := comparison (g := f ∘ c) ht (radius_along_circle hh u v ho)
    rw [(hg.comp_hasDerivAt 0 hd).deriv, Function.comp_apply, h₀] at hm
    change ⟪x, Real.cos t • u.val + Real.sin t • v.val⟫ ≤ _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hv,
      mul_comm, mul_comm (Real.sin t)]
    exact hm
  refine ⟨⟨x, ?_, hx⟩, ?_⟩
  · intro w
    rcases circle_or_parallel u w with rfl | rfl | ⟨v,ho,t,ht,rfl⟩
    · exact hx.le
    · obtain ⟨v,ho,he⟩ := join_antipode hn u
      rw [he]
      exact hc v ho _ ⟨Real.pi_pos.le, le_rfl⟩
    · exact hc v ho t ht
  · rintro _ ⟨y,hy,rfl⟩
    exact hy u

/-- A $C^2$ function on the sphere is the support of a compact convex
body exactly when its radius form is nonnegative. The body may have
empty interior. -/
theorem support_radius_criterion (hn : 0 < n) {f : Ambient n → ℝ}
    (hf : ∀ u : Directions n, ContDiffAt ℝ 2 f u.val) :
    (∃ K : ConvexBody (Ambient n), bodySupport K = (fun u => f u.val)) ↔
      ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
        0 ≤ radius (fun w => f w.val) u v ho := by
  constructor
  · rintro ⟨K,hK⟩ u v ho
    have hh := hasRadius_c2 (hf u) v ho
    rw [← hK] at hh
    rw [← hK]
    exact support_hasRadius_nonneg hh
  intro hr
  have hs := support_comparison hn hf hr
  have hc : Continuous (fun u : Directions n => f u.val) :=
    continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt.comp
      (f := Subtype.val) continuous_subtypeVal.continuousAt
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨x,hx,_⟩ := (hs u).1
  let K : ConvexBody (Ambient n) := ⟨_, convex_body _, compact_body hc, ⟨x,hx⟩⟩
  exact ⟨K, funext fun v => (support_maximum K v).unique (hs v)⟩

end Paper
end ChristoffelMinkowski
