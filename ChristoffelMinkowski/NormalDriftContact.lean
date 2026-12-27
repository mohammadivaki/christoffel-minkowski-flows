module

public import ChristoffelMinkowski.SignedDistance
public import ChristoffelMinkowski.MotionExtension
public import ChristoffelMinkowski.NormalParameters
public import ChristoffelMinkowski.LabelFlowField
public import ChristoffelMinkowski.Angular
public import ChristoffelMinkowski.NormalMotion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
/-!
# Differentiating the point of contact

At the moving normal the spatial differential of the homogeneous support
function represents the position. Its time derivative at fixed normal
is the differential of the speed. The other term in the chain rule is
the differential of the inverse Gauss map applied to the moving normal's
velocity. Translation has no effect on this latter term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.NormalDrift

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ}
  {w : ℝ → Ambient n → ℝ} {B D : WeakLimit.Support (Ambient n) n}

open Space

def support (W : ℝ → Slice n) (t : ℝ) :=
  extend (Embedding.support (W t).X)

theorem smooth_normal (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (ht : 0 < t)
    (u : Directions n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => ((W p.1).ν (directionOf p.2)).val)
      (t,u.val) := by
  let F : ℝ × Ambient n → ℝ × Ambient n := fun p => (p.1,position W p.1 p.2)
  have hF : ContDiffAt ℝ ∞ F (t,u.val) :=
    contDiffAt_fst.prodMk ((hw t ht.le).spacetime.position u)
  have hN : ContDiffAt ℝ ∞ (Signed.N W).uncurry (F (t,u.val)) := by
    simpa only [F,position_label] using Signed.smooth_N (hw t ht.le) u
  apply (hN.comp _ hF).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,u.val)).eventually (lt_mem_nhds ht)] with p hp
  exact (Signed.on_surface (hw p.1 hp.le) (directionOf p.2)).2.symm

theorem normal_derivative (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (ht : 0 < t)
    (y : Directions n) :
    ∃ v, HasDerivAt (fun r => ((W r).ν y).val) v t ∧ ⟪((W t).ν y).val,v⟫ = 0 := by
  have hh := (smooth_normal hw ht y).comp (f := fun r => (r,y.val)) t
    (contDiffAt_id.prodMk contDiffAt_const)
  simp only [Function.comp_def,direction_unit] at hh
  have hd := (hh.differentiableAt (by simp)).hasDerivAt
  refine ⟨_,hd,?_⟩
  have he := (hd.inner ℝ hd).unique
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => by simp))
  rw [real_inner_comm ((W t).ν y).val] at he
  linarith only [he]

theorem dx_contact (hw : SolvesAt k φ W t) (y : Directions n) :
    dx (support W) t ((W t).ν y).val = innerSL ℝ ((W t).X y) := by
  have : Nonempty (Directions n) := ⟨y⟩
  let u := (W t).ν y
  let a := (W t).X y
  have hm : IsLocalMin (fun x => support W t x - ⟪a,x⟫) u.val := by
    apply Eventually.of_forall
    intro x
    simp only [support,extend_dir,u,Embedding.contact_value (hw.outward.supporting y)]
    change ⟪a,u.val⟫ - ⟪a,u.val⟫ ≤ _
    rw [sub_self]
    by_cases hx : x = 0
    · simp [hx,extend]
    rw [extend,dite_eq_right hx]
    have h := mul_le_mul_of_nonneg_left
      ((Embedding.support_max (W t).X (⟨‖x‖⁻¹ • x,by simp [norm_smul,hx]⟩ : Directions n)).2
        (mem_range_self y)) (norm_nonneg x)
    change ‖x‖ * ⟪a, ‖x‖⁻¹ • x⟫ ≤ _ at h
    rw [real_inner_smul_right,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hx)] at h
    exact sub_nonneg.mpr h
  have hs : ContDiffAt ℝ ∞ (support W t) u.val :=
    (hw.smooth_support u).comp (f := fun x => (t,x)) u.val
      (contDiffAt_const.prodMk contDiffAt_id)
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero
    ((hs.differentiableAt (by simp)).hasFDerivAt.sub (innerSL ℝ a).hasFDerivAt))

theorem dt_contact (hkn : k ≤ n) (hw : SolvesAt k φ W t) (y : Directions n) :
    dt (support W) t ((W t).ν y).val =
      speed (area n) k (W t).p (fun v => φ v.val) ((W t).ν y) := by
  have : Nonempty (Directions n) := ⟨y⟩
  let u := (W t).ν y
  have hs := has_dt (g := support W) ((hw.smooth_support u).differentiableAt (by simp))
  have hd := hw.normal_motion hkn y
  have hm : IsLocalMax (fun r => ⟪(W r).X y,u.val⟫ - support W r u.val) t := by
    apply Eventually.of_forall
    intro r
    simp only [support,extend_dir,Embedding.contact_value (hw.outward.supporting y),u,
      sub_self]
    exact sub_nonpos.mpr ((Embedding.support_max (W r).X u).2 (mem_range_self y))
  have h := hm.hasDerivAt_eq_zero ((hd.inner ℝ (hasDerivAt_const t u.val)).sub hs)
  symm
  simpa [u, real_inner_smul_left, sub_eq_zero] using h


/-- The two differential identities hold at every normal, including
those obtained by varying the label while the time stays fixed. -/
theorem contact_formulas {c : Ambient n} (hkn : k ≤ n) (hw : SolvesAt k φ W t) (hB : B.Strict)
    (hr : range (fun y => (W t).X y - c) = range (fun u : Directions n => B.gauss u.val))
    (u : Directions n) :
    dx (support W) t u.val = innerSL ℝ (B.gauss u.val + c) ∧
    dt (support W) t u.val = speed (area n) k (W t).p (fun v => φ v.val) u := by
  have hr' : range B.embedding = range (fun y => (1 : ℝ) • ((W t).X y - c)) := by
    simp only [one_smul]
    exact hr.symm
  obtain ⟨ν,hν,he⟩ := normal_parameters hB hw one_pos hr'
  have hu : (W t).ν (ν.symm u) = u := by rw [← hν,ν.apply_symm_apply]
  have hx : B.gauss u.val + c = (W t).X (ν.symm u) := by
    change B.embedding u + c = _
    rw [he,one_smul,sub_add_cancel]
  rw [hx]
  exact ⟨by simpa only [hu] using dx_contact hw (ν.symm u),
    by simpa only [hu] using dt_contact hkn hw (ν.symm u)⟩

theorem dx_along (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (ht : 0 < t)
    {y : Directions n} {v : Ambient n} (hv : HasDerivAt (fun r => ((W r).ν y).val) v t)
    (hkn : k ≤ n) :
    dx (dt (support W)) t ((W t).ν y).val +
      dx (dx (support W)) t ((W t).ν y).val v =
      innerSL ℝ (speed (area n) k (W t).p (fun u => φ u.val) ((W t).ν y) • ((W t).ν y).val) := by
  let u := (W t).ν y
  have hs : ContDiffAt ℝ ∞ (support W).uncurry (t,u.val) := (hw t ht.le).smooth_support u
  have hd := (smooth_dx hs).differentiableAt (by simp)
  have hX := (innerSL ℝ (E := Ambient n)).hasFDerivAt.comp_hasDerivAt t
    ((hw t ht.le).normal_motion hkn y)
  have he : (fun r => dx (support W) r ((W r).ν y).val) =ᶠ[𝓝 t]
      fun r => innerSL ℝ ((W r).X y) := by
    filter_upwards [lt_mem_nhds ht] with r hr
    exact dx_contact (hw r hr.le) y
  have h := hd.hasFDerivAt.comp_hasDerivAt (f := fun r => (r,((W r).ν y).val)) t
    (HasDerivAt.prodMk (hasDerivAt_id' t) hv)
  rw [← dt_dx (hs.of_le (by simp)),has_dx hd,dt,← map_add]
  simpa only [Prod.mk_add_mk,add_zero,zero_add] using h.unique (hX.congr_of_eventuallyEq he)

theorem dx_fixed {c : Ambient n} (hw : SolvesAt k φ W t)
    (he : ∀ u : Directions n, dx (support W) t u.val = innerSL ℝ (B.gauss u.val + c))
    {y : Directions n} {v : Ambient n} (hv : HasDerivAt (fun r => ((W r).ν y).val) v t) :
    dx (dx (support W)) t ((W t).ν y).val v =
      innerSL ℝ (fderiv ℝ B.gauss ((W t).ν y).val v) := by
  let u := (W t).ν y
  have hs : ContDiffAt ℝ ∞ (support W).uncurry (t,u.val) := hw.smooth_support u
  have hd : ContDiffAt ℝ ∞ (dx (support W) t) u.val :=
    (smooth_dx hs).comp (f := fun x => (t,x)) u.val (contDiffAt_const.prodMk contDiffAt_id)
  have hG := ((B.gauss_smooth u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv
  have h := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv
  exact h.unique (((innerSL ℝ (E := Ambient n)).hasFDerivAt.comp_hasDerivAt t
    (hG.add_const c)).congr_of_eventuallyEq (Eventually.of_forall fun r => he _))


/-- Only the tangential derivatives of the extension of the speed enter. -/
theorem tangential_rate (hw : SolvesAt k φ W t) (u : Directions n) (v : Ambient n)
    (hv : ⟪u.val,v⟫ = 0) {f : Ambient n → ℝ} (hf : ContDiffAt ℝ ∞ f u.val)
    (he : ∀ z : Directions n, dt (support W) t z.val = f z.val) :
    dx (dt (support W)) t u.val v = fderiv ℝ f u.val v := by
  have hs : ContDiffAt ℝ ∞ (support W).uncurry (t,u.val) := hw.smooth_support u
  have hd : ContDiffAt ℝ ∞ (dt (support W) t) u.val :=
    (smooth_dt hs).comp (f := fun x => (t,x)) u.val (contDiffAt_const.prodMk contDiffAt_id)
  have hc : HasDerivAt (fun r => (RadialSlice.curve u v r).val) v 0 := by
    simpa only [RadialSlice.tangent,hv,zero_smul,sub_zero] using RadialSlice.curve_deriv u v
  have hp (g : Ambient n → ℝ) (hg : ContDiffAt ℝ ∞ g u.val) :
      HasDerivAt (fun r => g (RadialSlice.curve u v r).val) (fderiv ℝ g u.val v) 0 := by
    have hg' : HasFDerivAt g (fderiv ℝ g u.val) (RadialSlice.curve u v 0).val := by
      rw [RadialSlice.curve_zero]
      exact (hg.differentiableAt (by simp)).hasFDerivAt
    exact hg'.comp_hasDerivAt 0 hc
  exact (hp _ hd).unique ((hp _ hf).congr_of_eventuallyEq (Eventually.of_forall fun r => he _))

def tangentialGradient (x : Ambient n) (a : Ambient n →L[ℝ] ℝ) :=
  Newton.project x ((toDual ℝ (Ambient n)).symm a)

/-- The velocity of the original normal, pushed forward by the inverse
Gauss map, is minus the spherical gradient of the speed. -/
theorem normal_rate {c : Ambient n} (hkn : k ≤ n)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (ht : 0 < t) (hB : B.Strict)
    (hr : range (fun y => (W t).X y - c) = range (fun u : Directions n => B.gauss u.val))
    {f : Ambient n → ℝ} (hf : ∀ u : Directions n, ContDiffAt ℝ ∞ f u.val)
    (he : ∀ u : Directions n, f u.val = speed (area n) k (W t).p (fun v => φ v.val) u)
    {y : Directions n} {v : Ambient n} (hv : HasDerivAt (fun r => ((W r).ν y).val) v t)
    (ho : ⟪((W t).ν y).val,v⟫ = 0) :
    fderiv ℝ B.gauss ((W t).ν y).val v =
      -tangentialGradient ((W t).ν y).val (fderiv ℝ f ((W t).ν y).val) := by
  let u := (W t).ν y
  let q := fderiv ℝ B.gauss u.val v
  let g := tangentialGradient u.val (fderiv ℝ f u.val)
  have hq : ⟪u.val,q⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (B.derivative_tangent u ⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ho⟩)
  have hg : ⟪u.val,g⟫ = 0 := Newton.project_normal (norm_eq_of_mem_sphere u) _
  have hx := contact_formulas hkn (hw t ht.le) hB hr
  have h := dx_along hw ht hv hkn
  rw [dx_fixed (hw t ht.le) (fun z => (hx z).1) hv] at h
  have htang (z : Ambient n) (hz : ⟪u.val,z⟫ = 0) : ⟪q + g,z⟫ = 0 := by
    have hd := tangential_rate (hw t ht.le) u z hz (hf u)
      (fun p => (hx p).2.trans (he p).symm)
    have ha := DFunLike.congr_fun h z
    change dx (dt (support W)) t u.val z + ⟪q,z⟫ =
      ⟪speed (area n) k (W t).p (fun v => φ v.val) u • u.val,z⟫ at ha
    rw [real_inner_smul_left,hz,mul_zero,hd] at ha
    rw [inner_add_left,add_comm]
    unfold g tangentialGradient Newton.project
    rw [inner_sub_left,real_inner_smul_left,hz,mul_zero,sub_zero,toDual_symm_apply]
    exact ha
  have hzero := inner_self_eq_zero.mp (htang (q + g) (by rw [inner_add_right,hq,hg,zero_add]))
  exact eq_neg_of_add_eq_zero_left hzero

end ChristoffelMinkowski.Spherical.NormalDrift

