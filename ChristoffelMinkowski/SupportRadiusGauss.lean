module

public import ChristoffelMinkowski.SupportRadiusNormal
import Mathlib.Tactic.FunProp

/-!
# A local extension of the Gauss map

At $u$ the map $z\mapsto \nabla h_K(z)+(\langle z,z\rangle-1)u$
has an invertible differential. Its local inverse agrees with the Gauss
map on the boundary near the support point with normal $u$.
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

namespace ContactChart

def chart (K : ConvexBody (Ambient n)) (u : Directions n) (z : Ambient n) :=
  gradient K.innerSupportFun z + (⟪z,z⟫ - 1) • u.val

theorem on_sphere (K : ConvexBody (Ambient n)) (u : Directions n)
    (z : Ambient n) (hz : ‖z‖ = 1) : chart K u z = gradient K.innerSupportFun z := by
  simp [chart, hz]

theorem c1 (hK : K.IsC2Plus) (u : Directions n) :
    ContDiffAt ℝ 1 (chart K u) u.val := by
  unfold chart
  exact (gradient_c1 hK (norm_ne_zero_iff.mp (by simp))).add
    (((contDiffAt_id.inner ℝ contDiffAt_id).sub contDiffAt_const).smul contDiffAt_const)

theorem derivative (hK : K.IsC2Plus) (u : Directions n) (w : Ambient n) :
    fderiv ℝ (chart K u) u.val w =
      fderiv ℝ (gradient K.innerSupportFun) u.val w + (2 * ⟪w,u.val⟫) • u.val := by
  let c := fun t : ℝ => u.val + t • w
  have hc : HasDerivAt c w 0 := by
    simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u.val
  have hg : HasFDerivAt (gradient K.innerSupportFun)
      (fderiv ℝ (gradient K.innerSupportFun) u.val) (c 0) := by
    simp only [c, zero_smul, add_zero]
    exact ((gradient_c1 hK (norm_ne_zero_iff.mp (by simp))).differentiableAt
      one_ne_zero).hasFDerivAt
  have h₁ : HasDerivAt (chart K u ∘ c) (fderiv ℝ (chart K u) u.val w) 0 :=
    ((c1 hK u).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt w
  have h₂ := (hg.comp_hasDerivAt 0 hc).add (((hc.inner ℝ hc).sub_const 1).smul_const u.val)
  have he := h₁.unique h₂
  simpa only [c, zero_smul, add_zero, real_inner_comm w u.val, two_mul] using he

theorem invertible (hK : K.IsC2Plus) (u : Directions n) :
    (fderiv ℝ (chart K u) u.val).IsInvertible := by
  let T := fderiv ℝ (chart K u) u.val
  have hi : T.toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun w hw => ?_
    change fderiv ℝ (chart K u) u.val w = 0 at hw
    rw [derivative hK] at hw
    have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
    have hh := congrArg (fun z => ⟪z,u.val⟫) hw
    have ha := (isC2Plus_iff.mp hK).1
    have hb (x : Ambient n) (t : ℝ) (ht : 0 ≤ t) := K.innerSupportFun_smul_of_nonneg x ht
    rw [inner_add_left, inner_fderiv_gradient_symm ha hu, fderiv_gradient_self ha hb hu,
      inner_zero_right, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u, one_pow, mul_one, inner_zero_left] at hh
    have ho := (mul_eq_zero.mp hh).resolve_left two_ne_zero
    rw [ho, mul_zero, zero_smul, add_zero] at hw
    by_contra hn
    let v : Tangent u := ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ho⟩
    have hv : v ≠ 0 := fun h => hn (congrArg Subtype.val h)
    have hp := (isC2Plus_iff.mp hK).2 u v hv
    change 0 < ⟪fderiv ℝ (gradient K.innerSupportFun) u.val w,w⟫ at hp
    simp [hw] at hp
  have hs : T.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hi))
  exact ⟨ContinuousLinearEquiv.ofBijective T hi hs, rfl⟩

end ContactChart

/-- A $C^1$ extension of the outer unit normal near a boundary point. -/
theorem normal_extension (hK : K.IsC2Plus) (hs : K.IsSmooth) (u : Directions n) :
    ∃ N : Ambient n → Ambient n,
      ContDiffAt ℝ 1 N (gradient K.innerSupportFun u.val) ∧
      N (gradient K.innerSupportFun u.val) = u.val ∧
      N =ᶠ[𝓝[frontier (K : Set (Ambient n))] (gradient K.innerSupportFun u.val)]
        K.outerNormal hs := by
  obtain ⟨e,he⟩ := ContactChart.invertible hK u
  have hc := ContactChart.c1 hK u
  have hd : HasFDerivAt (ContactChart.chart K u) (e : Ambient n →L[ℝ] Ambient n) u.val := by
    rw [he]
    exact (hc.differentiableAt one_ne_zero).hasFDerivAt
  let N := hc.localInverse hd one_ne_zero
  have hn := normal_at_gradient hK u
  have ht := (K.continuousOn_outerNormal hs) _ hn.mem_frontier
  have ht' : Tendsto (K.outerNormal hs)
      (𝓝[frontier (K : Set (Ambient n))] (gradient K.innerSupportFun u.val)) (𝓝 u.val) := by
    exact ht.tendsto.mono_right (by rw [← K.eq_outerNormal_of_isOuterNormal hs hn])
  refine ⟨N, ?_, ?_, ?_⟩
  · rw [← ContactChart.on_sphere K u _ (norm_eq_of_mem_sphere u)]
    exact hc.to_localInverse hd one_ne_zero
  · rw [← ContactChart.on_sphere K u _ (norm_eq_of_mem_sphere u)]
    exact hc.localInverse_apply_image hd one_ne_zero
  have hi : ∀ᶠ z in 𝓝 u.val, N (ContactChart.chart K u z) = z :=
    (hc.hasStrictFDerivAt hd one_ne_zero).eventually_left_inverse
  filter_upwards [self_mem_nhdsWithin, ht'.eventually hi] with z hz hz'
  have hz₀ := K.isOuterNormal_outerNormal hs hz
  rwa [ContactChart.on_sphere _ _ _ hz₀.norm_eq_one, gradient_at_normal hK hz₀] at hz'

/-- The differentials of the Gauss map and the support gradient are
inverse on the tangent hyperplane. This holds for every differentiable
extension of the normal off the boundary. -/
theorem normal_derivative (hK : K.IsC2Plus) (hs : K.IsSmooth) (u : Directions n)
    {N : Ambient n → Ambient n}
    (hN : DifferentiableAt ℝ N (gradient K.innerSupportFun u.val))
    (he : N =ᶠ[𝓝[frontier (K : Set (Ambient n))] (gradient K.innerSupportFun u.val)]
      K.outerNormal hs) (w : Tangent u) :
    fderiv ℝ N (gradient K.innerSupportFun u.val)
      (tangentialHessian K.innerSupportFun u.val w).val = w.val := by
  obtain ⟨c,hc,_,hd⟩ := SmoothMaximum.curve u w.val
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop)
  let X := fun t => gradient K.innerSupportFun (c t).val
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc' : HasFDerivAt (gradient K.innerSupportFun)
      (fderiv ℝ (gradient K.innerSupportFun) u.val) (c 0).val := by
    rw [hc]
    exact ((gradient_c1 hK hu).differentiableAt one_ne_zero).hasFDerivAt
  have hX : HasDerivAt X (fderiv ℝ (gradient K.innerSupportFun) u.val w.val) 0 :=
    hc'.comp_hasDerivAt (f := fun t => (c t).val) 0 hd
  have h₀ : X 0 = gradient K.innerSupportFun u.val := by simp only [X,hc]
  have ht : Tendsto X (𝓝 0) (𝓝[frontier (K : Set (Ambient n))]
      (gradient K.innerSupportFun u.val)) := by
    rw [← h₀]
    exact tendsto_nhdsWithin_iff.mpr ⟨hX.continuousAt, Eventually.of_forall fun t =>
      (normal_at_gradient hK (c t)).mem_frontier⟩
  have he' : N ∘ X =ᶠ[𝓝 0] fun t => (c t).val :=
    (ht.eventually he).mono fun t ht' => ht'.trans
      (K.eq_outerNormal_of_isOuterNormal hs (normal_at_gradient hK (c t))).symm
  have hn : HasFDerivAt N (fderiv ℝ N (gradient K.innerSupportFun u.val)) (X 0) := by
    rw [h₀]; exact hN.hasFDerivAt
  rw [coe_tangentialHessian_eq (isC2Plus_iff.mp hK).1
    (fun z _ ha => K.innerSupportFun_smul_of_nonneg z ha) hu w]
  exact (hn.comp_hasDerivAt 0 hX).unique (hd.congr_of_eventuallyEq he')

end Paper
end ChristoffelMinkowski
