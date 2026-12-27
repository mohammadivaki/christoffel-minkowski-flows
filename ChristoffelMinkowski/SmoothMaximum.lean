module

public import ChristoffelMinkowski.FamilyDensity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# Smooth dependence of a maximum on the sphere

Near a strict nondegenerate maximum y, a single ambient equation imposes
stationarity along the sphere and the unit length constraint. Its component
along y is the unit length constraint. Pairing with the velocity of a curve
in the sphere gives the derivative of the objective times a nonzero factor.
The inverse function theorem applies to this equation. Compactness places
all nearby maximizers in the neighborhood where the local inverse is defined.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.SmoothMaximum

open Homotopy

variable {n : ℕ} {y x : Directions n} {g : Ambient n → ℝ}

/-- At a maximum the second derivative vanishes only along curves with
zero initial velocity. -/
def Nondegenerate (g : Ambient n → ℝ) (y : Directions n) : Prop :=
  ∀ c : ℝ → Directions n, c 0 = y → ContDiffAt ℝ ∞ (fun r => (c r).val) 0 →
    ∀ d : Ambient n, HasDerivAt (fun r => (c r).val) d 0 →
    ∀ a : ℝ → ℝ, (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun t => g (c t).val) (a r) r) →
      HasDerivAt a 0 0 → d = 0

theorem curve (x : Directions n) (w : Ambient n) (hw : ⟪x.val,w⟫ = 0) :
    ∃ c : ℝ → Directions n, c 0 = x ∧ ContDiffAt ℝ ∞ (fun r => (c r).val) 0 ∧
      HasDerivAt (fun r => (c r).val) w 0 := by
  by_cases h : w = 0
  · subst w
    exact ⟨fun _ => x, rfl, contDiffAt_const, hasDerivAt_const _ _⟩
  let v : Directions n := ⟨‖w‖⁻¹ • w, by simp [norm_smul, h]⟩
  have ho : ⟪x.val, v.val⟫ = 0 := by simp [v, real_inner_smul_right, hw]
  let f := fun r : ℝ => r * ‖w‖
  refine ⟨fun r => circle x v ho (f r), Subtype.ext (by simp [circle, f]), ?_, ?_⟩
  · have hf : ContDiffAt ℝ ∞ f 0 := contDiffAt_id.mul contDiffAt_const
    exact (hf.cos.smul contDiffAt_const).add (hf.sin.smul contDiffAt_const)
  · have hd : HasDerivAt (fun r => (circle x v ho r).val) v.val (f 0) := by
      simpa [f, circle] using!
        (((Real.hasDerivAt_cos 0).smul_const x.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
    have hf : HasDerivAt f ‖w‖ 0 := by simpa [f] using (hasDerivAt_id' (0 : ℝ)).mul_const ‖w‖
    exact (hd.scomp 0 hf).congr_deriv (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) w)

private def equation (y : Directions n) (g : Ambient n → ℝ) (z : Ambient n) : Ambient n :=
  ⟪z,y.val⟫ • ((toDual ℝ (Ambient n)).symm (fderiv ℝ g z)) -
    fderiv ℝ g z y.val • z + (‖z‖ ^ 2 - 1) • y.val

private theorem pairing (z w : Ambient n) :
    ⟪equation y g z,w⟫ =
      ⟪z,y.val⟫ * fderiv ℝ g z w - fderiv ℝ g z y.val * ⟪z,w⟫ +
      (‖z‖ ^ 2 - 1) * ⟪y.val,w⟫ := by
  simp only [equation, inner_add_left, inner_sub_left, real_inner_smul_left, toDual_symm_apply]

private theorem constraint (z : Ambient n) :
    ⟪equation y g z,y.val⟫ = ‖z‖ ^ 2 - 1 := by
  rw [pairing, mul_comm, sub_self]
  simp

private theorem stationary (y : Directions n) (hg : DifferentiableAt ℝ g x.val)
    (hm : ∀ z : Directions n, g z.val ≤ g x.val) : equation y g x.val = 0 := by
  apply ext_inner_right ℝ
  intro w
  let d := ⟪x.val,y.val⟫ • w - ⟪x.val,w⟫ • y.val
  have hd : ⟪x.val,d⟫ = 0 := by simp [d, inner_sub_right, real_inner_smul_right, mul_comm]
  obtain ⟨c, hc, _, hv⟩ := curve x d hd
  have hg' : DifferentiableAt ℝ g (c 0).val := by rwa [hc]
  have hmax : IsLocalMax (fun t => g (c t).val) 0 :=
    Eventually.of_forall fun t => by simpa only [hc] using hm (c t)
  have he := hmax.hasDerivAt_eq_zero
    (hg'.hasFDerivAt.comp_hasDerivAt (f := fun t => (c t).val) 0 hv)
  rw [hc] at he
  simpa [pairing, d, mul_comm] using he

private theorem tangent_of_kernel {d : Ambient n}
    (h : HasDerivAt (fun r : ℝ => equation y g (y.val + r • d)) 0 0) :
    ⟪y.val,d⟫ = 0 := by
  have hr : HasDerivAt (fun r : ℝ => y.val + r • d) d 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add y.val
  have hh := h.inner ℝ (hasDerivAt_const _ y.val)
  simp_rw [constraint] at hh
  have he := (hr.norm_sq.sub_const 1).unique hh
  simpa using he

private theorem kernel {d : Ambient n} (hs : ContDiffAt ℝ ∞ g y.val)
    (hm : ∀ z : Directions n, g z.val ≤ g y.val) (hn : Nondegenerate g y)
    (ht : ⟪y.val,d⟫ = 0)
    (hk : ∀ c : ℝ → Directions n, c 0 = y → HasDerivAt (fun r => (c r).val) d 0 →
      HasDerivAt (fun r => equation y g (c r).val) 0 0) : d = 0 := by
  obtain ⟨c, hc, hs', hd⟩ := curve y d ht
  let v := fun r => fderiv ℝ (fun t => (c t).val) r 1
  let a := fun r => ⟪equation y g (c r).val, v r⟫ / ⟪(c r).val,y.val⟫
  have hv : ContDiffAt ℝ ∞ v 0 :=
    (hs'.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h₀ := stationary y (hs.differentiableAt (by simp)) hm
  have hinner := hd.inner ℝ (hasDerivAt_const 0 y.val)
  have hne : ⟪(c 0).val,y.val⟫ ≠ 0 := by simp [hc]
  refine hn c hc hs' d hd a ?_ ?_
  · have h₁ : ContDiffAt ℝ 1 (fun t => (c t).val) 0 := hs'.of_le (by simp)
    have h₂ : ContDiffAt ℝ 1 g (c 0).val := by rw [hc]; exact hs.of_le (by simp)
    filter_upwards [h₁.eventually (by simp), hd.continuousAt.eventually (h₂.eventually (by simp)),
      hinner.continuousAt.eventually (eventually_ne_nhds hne)] with r hr hgr hnr
    have hc' : HasDerivAt (fun t => (c t).val) (v r) r :=
      (hr.differentiableAt one_ne_zero).hasDerivAt
    have ho : ⟪(c r).val,v r⟫ = 0 := by
      have hh := hc'.norm_sq
      simp only [norm_eq_of_mem_sphere, one_pow] at hh
      simpa using hh.unique (hasDerivAt_const r (1 : ℝ))
    apply ((hgr.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hc').congr_deriv
    simp [a, pairing, ho, mul_div_cancel_left₀ _ hnr]
  · have hnum := (hk c hc hd).inner ℝ (hv.differentiableAt (by simp)).hasDerivAt
    exact (hnum.div hinner hne).congr_deriv (by simp [hc, h₀])

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → Ambient n → ℝ} {p : D}

private def system (y : Directions n) (f : D → Ambient n → ℝ)
    (z : D × Ambient n) := (z.1, equation y (f z.1) z.2)

private theorem smooth_system (h : ContDiffAt ℝ ∞ f.uncurry (p, y.val)) :
    ContDiffAt ℝ ∞ (system y f) (p, y.val) := by
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := Newton.smooth_spatial_fderiv h
  exact contDiffAt_fst.prodMk
    ((((contDiffAt_snd.inner ℝ (contDiffAt_const (c := y.val))).smul
      (L.contDiff.contDiffAt.comp _ hd)).sub
        ((hd.clm_apply (contDiffAt_const (c := y.val))).smul contDiffAt_snd)).add
        (((contDiffAt_snd.norm_sq ℝ).sub (contDiffAt_const (c := (1 : ℝ)))).smul
          (contDiffAt_const (c := y.val))))

private theorem system_injective (h : ContDiffAt ℝ ∞ f.uncurry (p, y.val))
    (hm : ∀ z : Directions n, f p z.val ≤ f p y.val) (hn : Nondegenerate (f p) y) :
    Function.Injective (fderiv ℝ (system y f) (p, y.val)) := by
  let L := fderiv ℝ (system y f) (p, y.val)
  have hd : HasFDerivAt (system y f) L (p, y.val) :=
    ((smooth_system h).differentiableAt (by simp)).hasFDerivAt
  have hfst : HasFDerivAt (fun z : D × Ambient n => (system y f z).1)
      (ContinuousLinearMap.fst ℝ D (Ambient n)) (p, y.val) := hasFDerivAt_fst
  have hzero (z) (hz : L z = 0) : z = 0 := by
    obtain ⟨q,d⟩ := z
    have hq : q = 0 := by
      have hh : (L (q,d)).1 = q := DFunLike.congr_fun (hd.fst.unique hfst) (q,d)
      rw [hz] at hh
      exact hh.symm
    subst q
    suffices d = 0 by rw [this]; rfl
    have hel (c : ℝ → Ambient n) (hc : c 0 = y.val) (hv : HasDerivAt c d 0) :
        HasDerivAt (fun r => equation y (f p) (c r)) 0 0 := by
      have hh := hd.snd
      rw [← hc] at hh
      have hcomp := hh.comp_hasDerivAt (f := fun t => (p,c t)) 0
        ((hasDerivAt_const (0 : ℝ) p).prodMk hv)
      exact hcomp.congr_deriv (congrArg Prod.snd hz)
    have ht : ⟪y.val,d⟫ = 0 := by
      apply tangent_of_kernel (g := f p)
      apply hel _ (by simp)
      simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add y.val
    exact kernel (h.comp (f := fun z => (p,z)) y.val (contDiffAt_const.prodMk contDiffAt_id))
      hm hn ht (fun c hc hv => hel _ (congrArg Subtype.val hc) hv)
  exact fun z w he => sub_eq_zero.mp (hzero (z - w) (by rw [map_sub]; exact sub_eq_zero.mpr he))

private theorem nearby_slices (h : ∀ z : Directions n, ContDiffAt ℝ ∞ f.uncurry (p, z.val)) :
    ∀ᶠ q in 𝓝 p, ∀ z : Directions n, DifferentiableAt ℝ (f q) z.val := by
  suffices ∀ᶠ q in 𝓝 p, ∀ z ∈ sphere (0 : Ambient n) 1, DifferentiableAt ℝ (f q) z by
    exact this.mono fun _ h' z => h' _ z.prop
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro z hz
  have hc : ContDiffAt ℝ 1 f.uncurry (p,z) := (h ⟨z,hz⟩).of_le (by simp)
  filter_upwards [hc.eventually (by simp)] with r hr
  exact (hr.comp (f := fun w => (r.1,w)) r.2
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

private theorem close_to_maximum (h : ∀ z : Directions n, ContDiffAt ℝ ∞ f.uncurry (p, z.val))
    (hm : ∀ z : Directions n, z ≠ y → f p z.val < f p y.val)
    {P : D × Ambient n → Prop} (hp : ∀ᶠ r in 𝓝 (p, y.val), P r) :
    ∀ᶠ q in 𝓝 p, ∀ z : Directions n, f q y.val ≤ f q z.val → P (q,z.val) := by
  suffices ∀ᶠ q in 𝓝 p, ∀ z ∈ sphere (0 : Ambient n) 1, f q y.val ≤ f q z → P (q,z) by
    exact this.mono fun _ h' z => h' _ z.prop
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro z hz
  by_cases he : z = y.val
  · subst z
    exact hp.mono fun _ h' _ => h'
  have h₁ : ContinuousAt f.uncurry (p,z) := (h ⟨z,hz⟩).continuousAt
  have h₂ : ContinuousAt (fun r : D × Ambient n => f r.1 y.val) (p,z) :=
    (h y).continuousAt.comp (x := (p,z)) (f := fun r : D × Ambient n => (r.1, y.val))
      (continuousAt_fst.prodMk continuousAt_const)
  have hlt : f.uncurry (p,z) < f p y.val := hm ⟨z,hz⟩ (fun e => he (congrArg Subtype.val e))
  filter_upwards [h₁.eventually_lt h₂ hlt] with r hr hh
  exact (hr.not_ge hh).elim

/-- If the maximizer at p is unique and the second derivative is strictly
negative in every nonzero tangent direction, the maximum varies smoothly
near p. No choice of a smooth family of maximizers is needed. -/
theorem smooth [FiniteDimensional ℝ D]
    (h : ∀ z : Directions n, ContDiffAt ℝ ∞ f.uncurry (p, z.val))
    (hm : ∀ z : Directions n, z ≠ y → f p z.val < f p y.val)
    (hn : Nondegenerate (f p) y) :
    ContDiffAt ℝ ∞ (fun q => sSup ((fun z : Directions n => f q z.val) '' univ)) p := by
  have hm' (z : Directions n) : f p z.val ≤ f p y.val := by
    by_cases hz : z = y
    · rw [hz]
    exact (hm z hz).le
  let L := fderiv ℝ (system y f) (p, y.val)
  have hi : Function.Injective L := system_injective (h y) hm' hn
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let e := (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have hs := smooth_system (h y)
  have hd : HasFDerivAt (system y f) (e : D × Ambient n →L[ℝ] D × Ambient n) (p, y.val) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hleft := (hs.hasStrictFDerivAt hd (by simp)).eventually_left_inverse
  have hf : ContDiffAt ℝ ∞ f.uncurry (hs.localInverse hd (by simp) (system y f (p,y.val))) := by
    rw [hs.localInverse_apply_image]
    exact h y
  have hlocal := hf.comp _ (hs.to_localInverse hd (by simp))
  have he : system y f (p,y.val) = (p,0) :=
    Prod.ext rfl (stationary y ((nearby_slices h).self_of_nhds y) hm')
  rw [he] at hlocal
  apply (hlocal.comp (f := fun q => (q, (0 : Ambient n))) p
    (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq
  filter_upwards [nearby_slices h, close_to_maximum h hm hleft] with q hq hq'
  have hc : Continuous (fun z : Directions n => f q z.val) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hq z).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  obtain ⟨z, _, hz, hz'⟩ := isCompact_univ.exists_sSup_image_eq_and_ge
    (show (univ : Set (Directions n)).Nonempty from ⟨y, trivial⟩) hc.continuousOn
  have hz₀ : system y f (q,z.val) = (q,0) :=
    Prod.ext rfl (stationary y (hq z) (fun w => hz' w trivial))
  have hh := hq' z (hz' y trivial)
  rw [hz₀] at hh
  rw [Function.comp_apply, Function.comp_apply, hz]
  exact (congrArg f.uncurry hh).symm

end ChristoffelMinkowski.Spherical.SmoothMaximum
