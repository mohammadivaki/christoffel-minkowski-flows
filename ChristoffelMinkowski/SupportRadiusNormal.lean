module

public import ChristoffelMinkowski.SupportRadiusBasic
public import ChristoffelMinkowski.ZhangPolarContact

/-!
# The inverse Gauss map of a body of class $C^2_+$

The support gradient is the point with the prescribed outer normal.
If the origin lies outside the body, we translate by an interior point
when proving uniqueness of the outer normal.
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

variable {x w : Ambient n}

private theorem centered_inside (hx : x ∈ interior (K : Set (Ambient n))) :
    0 ∈ interior ((-x +ᵥ K : ConvexBody (Ambient n)) : Set (Ambient n)) := by
  rw [coe_vadd, interior_vadd, Set.mem_vadd_set_iff_neg_vadd_mem]
  simpa

theorem normal_contact_value (h : K.IsOuterNormal x w) : ⟪x,w⟫ = K.innerSupportFun w := by
  refine le_antisymm (inner_le_innerSupportFun w h.mem) (innerSupportFun_le_iff.mpr ?_)
  intro z hz
  rw [real_inner_comm w z, real_inner_comm w x]
  exact h.inner_le hz

theorem gradient_c1 (hK : K.IsC2Plus) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (gradient K.innerSupportFun) x := by
  have hc := (isC2Plus_iff.mp hK).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  let L := (toDual ℝ (Ambient n)).toContinuousLinearEquiv
  exact L.symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
    (hc.fderiv_right (m := 1) le_rfl)

private theorem gradient_of_contact (hK : K.IsC2Plus) (hw : ‖w‖ = 1) (hx : x ∈ K)
    (he : ⟪x,w⟫ = K.innerSupportFun w) : gradient K.innerSupportFun w = x := by
  have hn := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  exact Zhang.Polar.contact_gradient (((isC2Plus_iff.mp hK).1.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hn)).differentiableAt two_ne_zero) hx he

theorem gradient_at_normal (hK : K.IsC2Plus) (h : K.IsOuterNormal x w) :
    gradient K.innerSupportFun w = x :=
  gradient_of_contact hK h.norm_eq_one h.mem (normal_contact_value h)

theorem normal_at_gradient (hK : K.IsC2Plus) (u : Directions n) :
    K.IsOuterNormal (gradient K.innerSupportFun u.val) u.val := by
  obtain ⟨x,hx,he⟩ := K.exists_mem_inner_eq_innerSupportFun u.val
  rw [gradient_of_contact hK (norm_eq_of_mem_sphere u) hx he]
  refine isOuterNormal_iff.mpr ⟨?_, norm_eq_of_mem_sphere u, fun y hy => ?_⟩
  · rw [frontier, K.isClosed.closure_eq]
    refine ⟨hx, fun hi => ?_⟩
    have hh := (innerSupportFun_pos_iff (centered_inside hi)).mpr
      (norm_ne_zero_iff.mp (by simp : ‖u.val‖ ≠ 0))
    rw [innerSupportFun_vadd, inner_neg_left, he, neg_add_cancel] at hh
    exact (lt_irrefl _ hh)
  · rw [real_inner_comm y u.val, real_inner_comm x u.val, he]
    exact inner_le_innerSupportFun _ hy

theorem smooth_of_c2Plus (hK : K.IsC2Plus) (hF : Introduction.Full K) : K.IsSmooth := by
  refine isSmooth_iff.mpr ⟨hF, fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := K.exists_isOuterNormal hF hx
  obtain ⟨z, hz⟩ := hF
  have hc := hK.vadd (-z)
  have he (v) (hv : K.IsOuterNormal x v) :
      gradient (-z +ᵥ K).innerSupportFun v = -z + x := by
    refine gradient_of_contact hc hv.norm_eq_one ?_ ?_
    · rw [ConvexBody.mem_vadd, neg_add_cancel_left]
      exact hv.mem
    · rw [inner_add_left, normal_contact_value hv, innerSupportFun_vadd]
  have hp (v : Ambient n) (hv : ‖v‖ = 1) : 0 < (-z +ᵥ K).innerSupportFun v :=
    (innerSupportFun_pos_iff (centered_inside hz)).mpr (norm_ne_zero_iff.mp
      (hv.trans_ne one_ne_zero))
  exact ⟨w,hw,fun v hv => hc.gradient_injOn_sphere hp hv.norm_eq_one hw.norm_eq_one
    ((he _ hv).trans (he _ hw).symm)⟩

end Paper
end ChristoffelMinkowski
