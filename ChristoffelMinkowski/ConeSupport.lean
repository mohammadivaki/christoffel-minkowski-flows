module

public import ChristoffelMinkowski.RadialGauss
public import ChristoffelMinkowski.GaussEmbedding
import Mathlib.Tactic.Linarith

/-!
# The homogeneous extension in the elliptic estimates of §7

On each ray the gradient of the support function is the point of contact.
The Hessian has the principal radii divided by the distance to the origin
as its tangential eigenvalues. Its radial eigenvalue is zero.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Cone

open Newton Continuation

variable {n : ℕ} {x : Ambient n} (B : WeakLimit.Support (Ambient n) n)

def support (x : Ambient n) := ‖x‖ * B.s (unit x)

theorem smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ (support B) x :=
  (contDiffAt_norm ℝ hx).mul ((B.smooth ⟨_, unit_mem hx⟩).comp (f := unit) _ (unit_smooth hx))

@[simp] theorem restrict (u : Directions n) : support B u.val = B.s u.val := by
  simp [support,unit]

theorem norm_unit (hx : x ≠ 0) : ‖x‖ • unit x = x :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

theorem unit_tangent (hx : x ≠ 0) (v : Ambient n) :
    ⟪unit x, fderiv ℝ unit x v⟫ = 0 := by
  have hd := (along (unit_smooth hx) v).norm_sq
  have he : (fun t : ℝ => ‖unit (x + t • v)‖ ^ 2) =ᶠ[𝓝 0] fun _ => 1 := by
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    filter_upwards [hc.eventually_ne (show x + (0 : ℝ) • v ≠ 0 by simpa)] with t ht
    rw [norm_eq_of_mem_sphere (⟨_,unit_mem ht⟩ : Directions n),one_pow]
  have h := hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  simpa [real_inner_comm] using h

theorem unit_component (hx : x ≠ 0) (v w : Ambient n) (ho : ⟪unit x, w⟫ = 0) :
    ⟪fderiv ℝ unit x v,w⟫ = ‖x‖⁻¹ * ⟪v,w⟫ := by
  have hd := (along (contDiffAt_norm ℝ (n := ∞) hx) v).smul (along (unit_smooth hx) v)
  have he : (fun t : ℝ => ‖x + t • v‖ • unit (x + t • v)) =ᶠ[𝓝 0] fun t => x + t • v := by
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact (hc.eventually_ne (show x + (0 : ℝ) • v ≠ 0 by simpa)).mono fun _ ht => norm_unit ht
  have hv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h := congrArg (fun z => ⟪z,w⟫) (hd.unique (hv.congr_of_eventuallyEq he))
  simp only [zero_smul,add_zero,inner_add_left,real_inner_smul_left,ho,mul_zero] at h
  rw [← h, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]

theorem first (hs : B.Strict) (hx : x ≠ 0) (v : Ambient n) :
    fderiv ℝ (support B) x v = ⟪B.gauss (unit x), v⟫ := by
  let u : Directions n := ⟨_,unit_mem hx⟩
  let a := B.gauss u.val
  have hl (y : Ambient n) (hy : y ≠ 0) : ⟪a,y⟫ = ‖y‖ * ⟪a,unit y⟫ := by
    rw [← real_inner_smul_right,norm_unit hy]
  have hm : IsLocalMin (fun t : ℝ => support B (x + t • v) - ⟪a,x + t • v⟫) 0 := by
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    filter_upwards [hc.eventually_ne (show x + (0 : ℝ) • v ≠ 0 by simpa)] with t ht
    rw [zero_smul,add_zero,hl _ hx, show ⟪a,unit x⟫ = B.s (unit x) from B.gauss_normal u,
      support,sub_self,hl _ ht,support]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      ((B.body_support hs).inner_le (B.gauss_mem (B.body_support hs) u) ⟨_,unit_mem ht⟩)
      (norm_nonneg _))
  have hv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h := hm.hasDerivAt_eq_zero ((along (smooth B hx) v).sub
    ((hasDerivAt_const (0 : ℝ) a).inner ℝ hv))
  exact sub_eq_zero.mp (by simpa using h)

theorem second (hs : B.Strict) (hx : x ≠ 0) (v w : Ambient n)
    (u : Directions n) (hu : unit x = u.val) :
    fderiv ℝ (fderiv ℝ (support B)) x v w =
      ∑ i, (‖x‖⁻¹ * B.radii u i) * ⟪v, direction B u i⟫ * ⟪w, direction B u i⟫ := by
  have hg : ContDiffAt ℝ ∞ B.gauss (unit x) := hu.symm ▸ B.gauss_smooth u
  have hd := (along ((smooth B hx).fderiv_right (m := ∞) (by simp)) v).clm_apply
    (hasDerivAt_const (0 : ℝ) w)
  have h' := (along (hg.comp x (unit_smooth hx)) v).inner ℝ (hasDerivAt_const (0 : ℝ) w)
  have he : (fun t : ℝ => fderiv ℝ (support B) (x + t • v) w) =ᶠ[𝓝 0]
      (fun t => ⟪B.gauss (unit (x + t • v)),w⟫) := by
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact (hc.eventually_ne (show x + (0 : ℝ) • v ≠ 0 by simpa)).mono fun _ ht => first B hs ht w
  have h := hd.unique (h'.congr_of_eventuallyEq he)
  simp only [map_zero, zero_add, inner_zero_right, add_zero, fderiv_comp x
    (hg.differentiableAt (by simp)) ((unit_smooth hx).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, hu] at h
  let y : Tangent u := ⟨fderiv ℝ unit x v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by rw [← hu]; exact unit_tangent hx v)⟩
  rw [h]
  change ⟪(B.dGauss u y).val,w⟫ = _
  rw [← (basis B u).sum_repr' (B.dGauss u y), Submodule.coe_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ho : ⟪unit x,direction B u i⟫ = 0 := by
    rw [hu]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (basis B u i).prop
  rw [B.dGauss_component,Submodule.coe_smul_of_tower,real_inner_smul_left,
    real_inner_comm y (basis B u i)]
  change B.radii u i * ⟪fderiv ℝ unit x v, direction B u i⟫ * ⟪direction B u i,w⟫ = _
  rw [unit_component hx v _ ho, real_inner_comm w]
  ring

end ChristoffelMinkowski.Spherical.Cone
