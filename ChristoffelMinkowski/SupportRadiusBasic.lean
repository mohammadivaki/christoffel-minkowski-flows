module

public import ChristoffelMinkowski.PaperSphere
public import ChristoffelMinkowski.SmoothAreaC2
public import ChristoffelMinkowski.SupportCriterion
import Mathlib.Tactic.FunProp

/-!
# The maximum and the support radius in Section 2

At a point of support $x$ with normal $u$, the function
$s_K(w)-\langle x,w\rangle$ has a minimum at $u$.
Its second derivative along a unit speed great circle is the value of
$\bar\nabla^2s_K+s_K\bar g$ in the initial direction.
The argument uses only the derivatives along that circle.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski

open Spherical ConvexBody Homotopy

variable {n : ℕ} {K : ConvexBody (Ambient n)} {u v : Directions n}
    {ho : ⟪u.val,v.val⟫ = 0} {r : ℝ}

/-- The radius is nonnegative wherever the great-circle derivatives exist.
The set need only have the specified maxima. -/
theorem Support.IsSupport.radius_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} {s : WeakLimit.Sphere E → ℝ}
    {u v : WeakLimit.Sphere E} {ho : ⟪u.val,v.val⟫ = 0}
    (hs : Support.IsSupport S s) (hr : HasRadius u v ho s r) : 0 ≤ r := by
  obtain ⟨x,hx,he⟩ := (hs u).1
  have hh : HasRadius u v ho (gap s x) r := by
    simpa only [interpolate_one, sub_self, zero_add, one_mul] using
      radius_interpolate u v ho (τ := 1) x hr
  have h₀ : gap s x u = 0 := sub_eq_zero.mpr he.symm
  have hc : circle u v ho 0 = u := Subtype.ext (by simp [circle])
  obtain ⟨d,hd,hdd⟩ := hh
  rw [h₀, sub_zero] at hdd
  refine WeakLimit.second_nonneg ?_ hd hdd
  intro t
  rw [hc, h₀]
  exact sub_nonneg.mpr (hs.inner_le hx _)

namespace Paper

/-- The restriction of the homogeneous support function to the unit sphere. -/
def bodySupport (K : ConvexBody (Ambient n)) (u : Directions n) := K.innerSupportFun u.val

/-- The maximum formula for the support of a compact convex body. -/
theorem support_maximum (K : ConvexBody (Ambient n)) (u : Directions n) :
    IsGreatest ((fun x => ⟪x,u.val⟫) '' (K : Set (Ambient n))) (bodySupport K u) := by
  obtain ⟨x,hx,he⟩ := K.exists_mem_inner_eq_innerSupportFun u.val
  refine ⟨⟨x,hx,he⟩, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact K.inner_le_innerSupportFun u.val hy

theorem isSupport (K : ConvexBody (Ambient n)) :
    Support.IsSupport (K : Set (Ambient n)) (bodySupport K) := support_maximum K

theorem support_hasRadius_nonneg (hr : HasRadius u v ho (bodySupport K) r) : 0 ≤ r :=
  (isSupport K).radius_nonneg hr

theorem hasRadius_of_twice_differentiable {s : Directions n → ℝ}
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun z => s (circle u v ho z)) t)
    (hdd : DifferentiableAt ℝ (deriv (fun z => s (circle u v ho z))) 0) :
    HasRadius u v ho s (radius s u v ho) := by
  refine ⟨deriv (fun z => s (circle u v ho z)), hd.mono fun _ h => h.hasDerivAt, ?_⟩
  rw [radius, add_sub_cancel_right]
  exact hdd.hasDerivAt

/-- The form in Section 2 is nonnegative for a support twice differentiable
in the direction under consideration. -/
theorem support_radius_nonneg_at
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun z => bodySupport K (circle u v ho z)) t)
    (hdd : DifferentiableAt ℝ (deriv (fun z => bodySupport K (circle u v ho z))) 0) :
    0 ≤ radius (bodySupport K) u v ho :=
  support_hasRadius_nonneg (hasRadius_of_twice_differentiable hd hdd)

theorem hasRadius_c2 {f : Ambient n → ℝ} (hf : ContDiffAt ℝ 2 f u.val)
    (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    HasRadius u v ho (fun w => f w.val) (radius (fun w => f w.val) u v ho) := by
  let c := fun z => (circle u v ho z).val
  have hc : ContDiffAt ℝ 2 c 0 := by unfold c circle; dsimp; fun_prop
  have h : ContDiffAt ℝ 2 f (c 0) := by simpa [c,circle] using hf
  have hd : ContDiffAt ℝ 2 (fun z => f (circle u v ho z).val) 0 := h.comp _ hc
  exact hasRadius_of_twice_differentiable
    ((hd.eventually (by simp)).mono fun _ ht => ht.differentiableAt two_ne_zero)
    ((hd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)

/-- The local $C^2$ form of the same assertion. -/
theorem support_radius_nonneg (hK : ContDiffAt ℝ 2 K.innerSupportFun u.val)
    (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    0 ≤ radius (bodySupport K) u v ho :=
  support_hasRadius_nonneg (hasRadius_c2 hK v ho)

/-- The homogeneous Hessian restricted to the tangent plane is the radius form. -/
theorem support_radius_eq (hK : ContDiffOn ℝ 2 K.innerSupportFun {0}ᶜ)
    (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    radius (bodySupport K) u v ho =
      ⟪tangentialHessian K.innerSupportFun u.val (tangentVector u v ho), tangentVector u v ho⟫ :=
  radius_eq (Introduction.Area.hasRadius hK u v ho)

/-- Positive curvature is understood in the $C^2_+$ sense. -/
theorem support_radius_pos (hK : K.IsC2Plus)
    (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    0 < radius (bodySupport K) u v ho := by
  rw [support_radius_eq (isC2Plus_iff.mp hK).1]
  exact hK.tangentialHessian_pos u
    (fun h => (norm_ne_zero_iff.mp (by simp : ‖v.val‖ ≠ 0)) (congrArg Subtype.val h))

theorem isC2Plus_iff_radius_pos (hK : ContDiffOn ℝ 2 K.innerSupportFun {0}ᶜ) :
    K.IsC2Plus ↔ ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
      0 < radius (bodySupport K) u v ho := by
  refine ⟨support_radius_pos, fun h => isC2Plus_iff.mpr ⟨hK, fun u w hw => ?_⟩⟩
  let a := ‖w‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hw)
  have hn : ‖a • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let v : Directions n := ⟨(a • w).val, by rw [mem_sphere, dist_zero_right]; exact hn⟩
  have ho : ⟪u.val,v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (a • w).prop
  have hh := h u v ho
  rw [support_radius_eq hK] at hh
  change 0 < ⟪tangentialHessian K.innerSupportFun u.val (a • w),a • w⟫ at hh
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    inner_tangentialHessian_eq] at hh
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hh ha.le) ha.le

end Paper
end ChristoffelMinkowski
