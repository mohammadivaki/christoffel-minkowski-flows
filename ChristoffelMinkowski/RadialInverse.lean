module

public import ChristoffelMinkowski.RadialProjection
public import ChristoffelMinkowski.SupportRegularity
public import ChristoffelMinkowski.Angular
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Smooth dependence of the radial graph on time and direction

At a fixed time, the derivative of the parametrization on tangent vectors
has image in the supporting plane. The ray from an interior point is
transverse to this plane. We use the radial variable in the domain to
extend the parametrization to a local diffeomorphism of the ambient spaces.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical RadialSlice

variable {n : ℕ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}

/-- The local geometric assumptions at one time. -/
structure Regular (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) : Prop where
  smooth : SmoothMotionAt W t
  immersion : Immersed (W t).X
  normal : Embedding.Outward (W t).X (W t).ν
  inside : z ∈ interior (body (W t))
  bijective : Function.Bijective (fun y => directionOf ((W t).X y - z))

theorem Regular.height (h : Regular W z t) (y : Directions n) :
    0 < ⟪(W t).X y - z, ((W t).ν y).val⟫ := radial_height h.normal h.inside y

theorem Regular.ne (h : Regular W z t) (y : Directions n) : (W t).X y - z ≠ 0 := by
  intro he
  have hh := h.height y
  rw [he, inner_zero_left] at hh
  exact (lt_irrefl _ hh)

def chart (W : ℝ → Slice n) (z : Ambient n) (p : ℝ × Ambient n) :=
  (p.1, ‖p.2‖ • (position W p.1 p.2 - z))

theorem chart_label (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (y : Directions n) :
    chart W z (t, y.val) = (t, (W t).X y - z) := by
  simp [chart, position_label]

theorem Regular.smooth_chart (h : Regular W z t) (y : Directions n) :
    ContDiffAt ℝ ∞ (chart W z) (t,y.val) := by
  have hn := tube_ne (tube_sphere n y.prop)
  exact contDiffAt_fst.prodMk (((contDiffAt_norm ℝ hn).comp (f := Prod.snd)
    (t, y.val) contDiffAt_snd).smul ((h.smooth.position y).sub contDiffAt_const))

theorem Regular.injective (h : Regular W z t) (y : Directions n) :
    Function.Injective (fderiv ℝ (chart W z) (t, y.val)) := by
  let L := fderiv ℝ (chart W z) (t, y.val)
  have hd : HasFDerivAt (chart W z) L (t, y.val) :=
    ((h.smooth_chart y).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (fun p : ℝ × Ambient n => (chart W z p).1)
      (ContinuousLinearMap.fst ℝ ℝ (Ambient n)) (t, y.val) := hasFDerivAt_fst
  have hzero (p) (hp : L p = 0) : p = 0 := by
    obtain ⟨a,v⟩ := p
    have ha : a = 0 := by
      have hh : (L (a,v)).1 = a := DFunLike.congr_fun (hd.fst.unique hf) (a,v)
      rw [hp] at hh
      exact hh.symm
    subst a
    suffices v = 0 by rw [this]; rfl
    have hc := hd.snd
    rw [← ray_zero y v] at hc
    have hz : HasDerivAt (fun r => ‖ray y v r‖ • (position W t (ray y v r) - z)) 0 0 :=
      (hc.comp_hasDerivAt (f := fun r => (t,ray y v r)) 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (ray_deriv y v))).congr_deriv
          (congrArg Prod.snd hp)
    have hs : ContDiffAt ℝ ∞ (position W t) y.val :=
      (h.smooth.position y).comp (f := fun x => (t, x)) y.val
        (contDiffAt_const.prodMk contDiffAt_id)
    let A := fderiv ℝ (position W t) y.val
    have hX : HasFDerivAt (position W t) A (ray y v 0) := by
      rw [ray_zero]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    have hY := hX.comp_hasDerivAt 0 (ray_deriv y v)
    have he := ((norm_ray_deriv y v).smul (hY.sub_const z)).unique hz
    simp only [Function.comp_apply, ray_zero, position_label, norm_eq_of_mem_sphere, one_smul] at he
    let N := ((W t).ν y).val
    have hm : IsLocalMax (fun r => ⟪position W t (ray y v r), N⟫) 0 := by
      refine Eventually.of_forall fun r => ?_
      dsimp only
      rw [ray_zero, position_label]
      exact h.normal.supporting y _
    have ht : ⟪A v,N⟫ = 0 := by
      simpa only [inner_zero_right, zero_add] using
        hm.hasDerivAt_eq_zero (hY.inner ℝ (hasDerivAt_const 0 N))
    have hu := congrArg (fun w => ⟪w,N⟫) he
    simp only [inner_add_left, real_inner_smul_left, ht, inner_zero_left,
      zero_add] at hu
    have hv := (mul_eq_zero.mp hu).resolve_right (h.height y).ne'
    apply tangent_immersion h.immersion (position_label W t) y hs
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv) (Submodule.zero_mem _)
    rw [map_zero]
    simpa only [hv, zero_smul, add_zero] using he
  exact fun a b he => sub_eq_zero.mp (hzero (a - b) (by rw [map_sub]; exact sub_eq_zero.mpr he))


theorem Regular.inverse (h : Regular W z t) (y : Directions n) :
    ∃ f : ℝ × Ambient n → ℝ × Ambient n,
      ContDiffAt ℝ ∞ f (t, (W t).X y - z) ∧
      (∀ᶠ p in 𝓝 (t, y.val), f (chart W z p) = p) ∧
      (∀ᶠ p in 𝓝 (t, (W t).X y - z), chart W z (f p) = p) := by
  let L := fderiv ℝ (chart W z) (t, y.val)
  have hi := h.injective y
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let e := (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have hs := h.smooth_chart y
  have hd : HasFDerivAt (chart W z) (e : ℝ × Ambient n →L[ℝ] ℝ × Ambient n) (t, y.val) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hd' := hs.hasStrictFDerivAt hd (by simp)
  rw [← chart_label]
  exact ⟨_, hs.to_localInverse hd (by simp), hd'.eventually_left_inverse,
    hd'.eventually_right_inverse⟩

def label (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (u : Directions n) : Directions n :=
  letI := directions_nonempty n
  Function.invFun (fun y => directionOf ((W t).X y - z)) u

def radius (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (w : Ambient n) :=
  ‖(W t).X (label W z t (directionOf w)) - z‖

theorem Regular.onto (h : Regular W z t) : Function.Surjective (label W z t) := by
  have := directions_nonempty n
  exact (Function.leftInverse_invFun h.bijective.1).surjective

theorem Regular.project (h : Regular W z t) (u : Directions n) :
    directionOf ((W t).X (label W z t u) - z) = u := by
  have := directions_nonempty n
  exact Function.rightInverse_invFun h.bijective.2 u

theorem Regular.radial (h : Regular W z t) (u : Directions n) :
    (W t).X (label W z t u) = z + radius W z t u.val • u.val := by
  have he := norm_smul_directionOf ((W t).X (label W z t u) - z)
  rw [h.project] at he
  rw [radius, direction_unit, he, add_sub_cancel]

theorem Regular.positive (h : Regular W z t) (u : Directions n) : 0 < radius W z t u.val :=
  norm_pos_iff.mpr (h.ne _)


private theorem dir_cont {w : Ambient n} (hw : w ≠ 0) : ContinuousAt directionOf w := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  apply (unit_smooth hw).continuousAt.congr
  filter_upwards [eventually_ne_nhds hw] with x hx
  simp [directionOf, hx]

private theorem chart_direction {p : ℝ × Ambient n} (hp : (chart W z p).2 ≠ 0) :
    directionOf ((W p.1).X (directionOf p.2) - z) = directionOf (chart W z p).2 := by
  let v := position W p.1 p.2 - z
  have he : ‖p.2‖ • v ≠ 0 := hp
  have hv : ‖p.2‖ * ‖v‖ ≠ 0 := fun h =>
    he (by rw [← norm_smul_directionOf v, smul_smul, h, zero_smul])
  have hd := directionOf_pos_smul
    ((mul_nonneg (norm_nonneg p.2) (norm_nonneg v)).lt_of_ne hv.symm) (directionOf v)
  rw [← smul_smul, norm_smul_directionOf] at hd
  exact hd.symm

private theorem scale_chart {r : ℝ} {w : Ambient n} {y : Directions n}
    (hw : w ≠ 0) (hy : (W r).X y - z ≠ 0)
    (he : directionOf ((W r).X y - z) = directionOf w) :
    chart W z (r, (‖w‖ / ‖(W r).X y - z‖) • y.val) = (r,w) := by
  let a := ‖w‖ / ‖(W r).X y - z‖
  have ha : 0 < a := div_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hy)
  refine Prod.ext rfl ?_
  change ‖a • y.val‖ • ((W r).X (directionOf (a • y.val)) - z) = w
  rw [directionOf_pos_smul ha, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_eq_abs, abs_of_pos ha]
  have hi := norm_smul_directionOf ((W r).X y - z)
  rw [he] at hi
  exact (congrArg (a • ·) hi.symm).trans (by
    rw [smul_smul, show a * ‖(W r).X y - z‖ = ‖w‖ from
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy), norm_smul_directionOf])


theorem radius_scale (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (w : Ambient n)
    {r : ℝ} (hr : 0 < r) : radius W z t (r • w) = radius W z t w := by
  by_cases hw : w = 0
  · rw [hw, smul_zero]
  have he : directionOf (r • w) = directionOf w := by
    have hh := directionOf_pos_smul (mul_pos hr (norm_pos_iff.mpr hw)) (directionOf w)
    rwa [← smul_smul, norm_smul_directionOf] at hh
  rw [radius, radius, he]

abbrev Variables (n : ℕ) := Ambient n × ℝ × Ambient n

def withCenter (W : ℝ → Slice n) (p : Variables n) :=
  (p.1,chart W p.1 p.2)

theorem Regular.smooth_withCenter (h : Regular W z t) (y : Directions n) :
    ContDiffAt ℝ ∞ (withCenter W) (z,t,y.val) := by
  let a := (z,t,y.val)
  have hn := tube_ne (tube_sphere n y.prop)
  exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (((contDiffAt_norm ℝ hn).comp (f := fun p : Variables n => p.2.2)
       a contDiffAt_snd.snd).smul
      (((h.smooth.position y).comp (f := Prod.snd) a contDiffAt_snd).sub contDiffAt_fst)))

theorem Regular.injective_withCenter (h : Regular W z t) (y : Directions n) :
    Function.Injective (fderiv ℝ (withCenter W) (z,t,y.val)) := by
  let L := fderiv ℝ (withCenter W) (z,t,y.val)
  have hd : HasFDerivAt (withCenter W) L (z,t,y.val) :=
    ((h.smooth_withCenter y).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (fun p : Variables n => (withCenter W p).1)
      (ContinuousLinearMap.fst ℝ (Ambient n) (ℝ × Ambient n)) (z,t,y.val) := hasFDerivAt_fst
  have hzero (p) (hp : L p = 0) : p = 0 := by
    obtain ⟨v,q⟩ := p
    have hv : v = 0 := by
      have hh : (L (v,q)).1 = v := DFunLike.congr_fun (hd.fst.unique hf) (v,q)
      rw [hp] at hh
      exact hh.symm
    subst v
    have hc := hd.snd.comp (f := fun r => (z,r)) (t,y.val)
      ((hasFDerivAt_const z _).prodMk (hasFDerivAt_id _))
    have he := hc.unique ((h.smooth_chart y).differentiableAt (by simp)).hasFDerivAt
    have hz : (L (0,q)).2 = fderiv ℝ (chart W z) (t,y.val) q := DFunLike.congr_fun he q
    suffices q = 0 by rw [this]; rfl
    apply h.injective y
    rw [← hz,hp,map_zero]; rfl
  exact fun a b he => sub_eq_zero.mp (hzero (a - b) (by rw [map_sub]; exact sub_eq_zero.mpr he))

theorem withCenter_label (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (y : Directions n) :
    withCenter W (z,t,y.val) = (z,t,(W t).X y - z) := by simp [withCenter,chart_label]

theorem Regular.inverse_withCenter (h : Regular W z t) (y : Directions n) :
    ∃ f : Variables n → Variables n,
      ContDiffAt ℝ ∞ f (z,t,(W t).X y - z) ∧
      (∀ᶠ p in 𝓝 (z,t,y.val), f (withCenter W p) = p) ∧
      (∀ᶠ p in 𝓝 (z,t,(W t).X y - z), withCenter W (f p) = p) := by
  let L := fderiv ℝ (withCenter W) (z,t,y.val)
  have hi := h.injective_withCenter y
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let e := (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have hs := h.smooth_withCenter y
  have hd : HasFDerivAt (withCenter W) (e : Variables n →L[ℝ] Variables n) (z,t,y.val) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hd' := hs.hasStrictFDerivAt hd (by simp)
  rw [← withCenter_label]
  exact ⟨_, hs.to_localInverse hd (by simp), hd'.eventually_left_inverse,
    hd'.eventually_right_inverse⟩
private theorem Regular.near_center (h : Regular W z t) (y : Directions n)
    {f : Variables n → Variables n}
    (hl : ∀ᶠ p in 𝓝 (z,t,y.val), f (withCenter W p) = p) :
    ∀ᶠ p in 𝓝 (z,t,(W t).X y - z), ∀ b : Directions n,
      directionOf ((W p.2.1).X b - p.1) = directionOf p.2.2 →
      ‖(W p.2.1).X b - p.1‖ = ‖p.2.2‖ / ‖(f p).2.2‖ := by
  simp only [← forall_mem_univ (p := fun b : Directions n =>
    directionOf ((W _).X b - _) = _ → _)]
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro b _
  let a := ((z,t,(W t).X y - z), b)
  let d := fun p : Variables n × Directions n => (W p.1.2.1).X p.2 - p.1.1
  have hc : ContinuousAt d a := by
    have hh := (h.smooth.position b).continuousAt.comp
      (f := fun p : Variables n × Directions n => (p.1.2.1,p.2.val)) (x := a)
      (continuousAt_fst.snd.fst.prodMk (continuous_subtypeVal.comp continuous_snd).continuousAt)
    simpa only [d, Function.comp_def, Function.uncurry, position_label] using!
      hh.sub continuousAt_fst.fst
  have hd : d a ≠ 0 := h.ne b
  have hw : a.1.2.2 ≠ 0 := h.ne y
  have hu : ContinuousAt (fun p : Variables n × Directions n => p.1.2.2) a :=
    continuousAt_fst.snd.snd
  by_cases hb : b = y
  · have hm : ContinuousAt (fun p => (p.1.1,p.1.2.1,(‖p.1.2.2‖ / ‖d p‖) • p.2.val)) a :=
      continuousAt_fst.fst.prodMk (continuousAt_fst.snd.fst.prodMk
        ((hu.norm.div hc.norm (norm_ne_zero_iff.mpr hd)).smul
          (continuous_subtypeVal.comp continuous_snd).continuousAt))
    have he : (a.1.1,a.1.2.1,(‖a.1.2.2‖ / ‖d a‖) • a.2.val) = (z,t,y.val) := by
      simp only [a,d,hb, div_self (norm_ne_zero_iff.mpr (h.ne y)), one_smul]
    have hn := hm.tendsto.eventually (he.symm ▸ hl :
      ∀ᶠ p in 𝓝 (a.1.1,a.1.2.1,(‖a.1.2.2‖ / ‖d a‖) • a.2.val), f (withCenter W p) = p)
    filter_upwards [hn, hu.eventually_ne hw, hc.eventually_ne hd] with p hp hp' hq hr
    dsimp only [d,withCenter] at hp hq
    rw [scale_chart hp' hq hr] at hp
    rw [hp, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (div_pos (norm_pos_iff.mpr hp') (norm_pos_iff.mpr hq)),
      div_div_cancel₀ (norm_ne_zero_iff.mpr hp')]
  · have hn := (((dir_cont hd).comp (f := d) hc).ne_iff_eventually_ne ((dir_cont hw).comp
      (f := fun p : Variables n × Directions n => p.1.2.2) hu)).mp
      (fun he => hb (h.bijective.1 he))
    exact hn.mono fun _ hp he => (hp he).elim

def allRadii (W : ℝ → Slice n) (p : Variables n) := radius W p.1 p.2.1 p.2.2

private theorem Regular.local_center (h : Regular W z t) (y : Directions n) :
    ContDiffAt ℝ ∞ (allRadii W) (z,t,(W t).X y - z) ∧
    ∀ᶠ p in 𝓝 (z,t,(W t).X y - z),
      directionOf ((W p.2.1).X (label W p.1 p.2.1 (directionOf p.2.2)) - p.1) =
        directionOf p.2.2 := by
  obtain ⟨f, hf, hl, hr⟩ := h.inverse_withCenter y
  have he := hl.self_of_nhds
  rw [withCenter_label] at he
  have hn : (f (z,t,(W t).X y - z)).2.2 ≠ 0 := by
    rw [he]
    exact tube_ne (tube_sphere n y.prop)
  have hc : ∀ᶠ p in 𝓝 (z,t,(W t).X y - z),
      directionOf ((W p.2.1).X (label W p.1 p.2.1 (directionOf p.2.2)) - p.1) =
        directionOf p.2.2 := by
    have ht : ContinuousAt (fun p : Variables n => p.2.2) (z,t,(W t).X y - z) :=
      continuousAt_snd.snd
    filter_upwards [hr, ht.eventually_ne (h.ne y)] with p hp hp'
    have h₁ : (chart W (f p).1 (f p).2).2 ≠ 0 := by
      change (withCenter W (f p)).2.2 ≠ 0
      rwa [hp]
    have h₂ := chart_direction h₁
    have hz : (f p).1 = p.1 := by have H := congrArg Prod.fst hp; exact H
    have hs : (f p).2.1 = p.2.1 := by have H := congrArg (fun q => q.2.1) hp; exact H
    have hv : (chart W (f p).1 (f p).2).2 = p.2.2 := by have H := congrArg (fun q => q.2.2) hp; exact H
    rw [hv,hz,hs] at h₂
    have := directions_nonempty n
    exact Function.invFun_eq (f := fun b => directionOf ((W p.2.1).X b - p.1)) ⟨_, h₂⟩
  refine ⟨?_, hc⟩
  have H : ContDiffAt ℝ ∞ (fun p => ‖p.2.2‖ / ‖(f p).2.2‖) (z,t,(W t).X y - z) :=
    ((contDiffAt_norm ℝ (h.ne y)).comp (f := fun p : Variables n => p.2.2)
      (z,t,(W t).X y - z) contDiffAt_snd.snd).div (hf.snd.snd.norm ℝ hn) (norm_ne_zero_iff.mpr hn)
  apply H.congr_of_eventuallyEq
  filter_upwards [hc, h.near_center y hl] with p hp hq using hq _ hp

theorem Regular.smooth_allRadii (h : Regular W z t) (u : Directions n) :
    ContDiffAt ℝ ∞ (allRadii W) (z,t,u.val) := by
  let a := radius W z t u.val
  have ha : 0 < a := h.positive u
  have H := h.local_center (label W z t u)
  rw [h.radial u, add_sub_cancel_left] at H
  have hh := H.1.comp (f := fun p : Variables n => (p.1,p.2.1,a • p.2.2)) (z,t,u.val)
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (ContDiffAt.const_smul a contDiffAt_snd.snd)))
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun p =>
    (radius_scale W p.1 p.2.1 p.2.2 ha).symm)


/-- The extension is constant on rays. The equality with a point of the
moving hypersurface holds across the initial time, even where we impose
no differential equation. -/
theorem Regular.smooth_radius (h : Regular W z t) (u : Directions n) :
    ContDiffAt ℝ ∞ (radius W z).uncurry (t,u.val) ∧
      ∀ᶠ s in 𝓝 t, (W s).X (label W z s u) = z + radius W z s u.val • u.val := by
  refine ⟨(h.smooth_allRadii u).comp (f := fun p => (z,p)) (t,u.val)
    (contDiffAt_const.prodMk contDiffAt_id),?_⟩
  let a := radius W z t u.val
  have ha : 0 < a := h.positive u
  have H := h.local_center (label W z t u)
  rw [h.radial u, add_sub_cancel_left] at H
  have hc : Tendsto (fun s => (z,s,a • u.val)) (𝓝 t) (𝓝 (z,t,a • u.val)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hc.eventually H.2] with s hs
  rw [directionOf_pos_smul ha] at hs
  have he := norm_smul_directionOf ((W s).X (label W z s u) - z)
  rw [hs] at he
  rw [radius, direction_unit, he, add_sub_cancel]

theorem Regular.spatial (h : Regular W z t) (u : Directions n) :
    ContDiffAt ℝ ∞ (radius W z t) u.val :=
  (h.smooth_radius u).1.comp (f := fun w => (t,w)) u.val
    (contDiffAt_const.prodMk contDiffAt_id)

end ChristoffelMinkowski.Continuation.Radial
