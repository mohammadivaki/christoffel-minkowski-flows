module

public import ChristoffelMinkowski.InitialHypersurfaceBody

/-!
# Smoothness of the initial support function

The height extends constantly on rays in the parameter space. At a
supporting point its full first derivative vanishes. The second derivative
along a curve therefore depends only on the velocity. The great circle
test implies the nondegeneracy needed to differentiate the maximum.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation Homotopy

variable {n : ℕ} {X : C(Directions n, Ambient n)} {K : Set (Ambient n)}
    {u y w : Directions n}

namespace InitialHypersurface

def radial (X : C(Directions n, Ambient n)) (x : Ambient n) := X (directionOf x)

theorem radial_value (X : C(Directions n, Ambient n)) (z : Directions n) :
    radial X z.val = X z := by rw [radial,direction_unit]

theorem radial_smooth (hi : Immersed X) (z : Directions n) :
    ContDiffAt ℝ ∞ (radial X) z.val := by
  obtain ⟨Z,hZ⟩ := hi
  have ht := tube_sphere n z.prop
  have hs : ContDiffAt ℝ ∞ Z (unit z.val) := by simpa [unit] using (hZ z).2.1
  apply (hs.comp z.val (unit_smooth (tube_ne ht))).congr_of_eventuallyEq
  filter_upwards [(tube_open n).mem_nhds ht] with x hx
  rw [Function.comp_apply,← directionOf_val hx,(hZ _).1]
  rfl

theorem curve_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → E} {d : E} {g : E → ℝ} (hc : ContDiffAt ℝ ∞ c 0)
    (hd : HasDerivAt c d 0) (hg : ContDiffAt ℝ ∞ g (c 0))
    (hz : fderiv ℝ g (c 0) = 0) :
    deriv (deriv (fun t => g (c t))) 0 = fderiv ℝ (fderiv ℝ g) (c 0) d d := by
  have hv : ContDiffAt ℝ ∞ (deriv c) 0 :=
    (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have he : deriv (fun t => g (c t)) =ᶠ[𝓝 0] fun t => fderiv ℝ g (c t) (deriv c t) := by
    have hc' : ContDiffAt ℝ 1 c 0 := hc.of_le (by simp)
    have hg' : ContDiffAt ℝ 1 g (c 0) := hg.of_le (by simp)
    filter_upwards [hc'.eventually (by simp),
      hd.continuousAt.eventually (hg'.eventually (by simp))] with t ht ht'
    exact ((ht'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (ht.differentiableAt one_ne_zero).hasDerivAt).deriv
  have hs := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  have ha := hs.clm_apply (hv.differentiableAt (by simp)).hasDerivAt
  simpa [hz,hd.deriv]
    using (ha.congr_of_eventuallyEq he).deriv

theorem circle_velocity (y w : Directions n) (ho : ⟪y.val,w.val⟫ = 0) :
    HasDerivAt (fun t => (circle y w ho t).val) w.val 0 := by
  simpa [circle] using!
    (((Real.hasDerivAt_cos 0).smul_const y.val).add ((Real.hasDerivAt_sin 0).smul_const w.val))

theorem circle_smooth (y w : Directions n) (ho : ⟪y.val,w.val⟫ = 0) :
    ContDiffAt ℝ ∞ (fun t => (circle y w ho t).val) 0 :=
  (contDiffAt_id.cos.smul contDiffAt_const).add (contDiffAt_id.sin.smul contDiffAt_const)

theorem nondegenerate (h : InitialHypersurface X) (ho : Embedding.Contact X u y) :
    SmoothMaximum.Nondegenerate (fun z => ⟪radial X z,u.val⟫) y := by
  let g := fun z => ⟪radial X z,u.val⟫
  have hg : ContDiffAt ℝ ∞ g y.val := (radial_smooth h.immersion y).inner ℝ contDiffAt_const
  have hm : IsLocalMax g y.val := by
    refine Eventually.of_forall fun z => ?_
    unfold g
    rw [radial_value]
    exact ho (directionOf z)
  have hz := hm.fderiv_eq_zero
  intro c hc hs d hd a ha ha'
  have he : fderiv ℝ (fderiv ℝ g) y.val d d = 0 := by
    have hh := curve_second hs hd (g := g) (by rw [hc]; exact hg) (by rw [hc]; exact hz)
    rw [hc] at hh
    exact hh.symm.trans (ha'.congr_of_eventuallyEq (ha.mono fun _ hr => hr.deriv)).deriv
  by_contra hn
  have ht : ⟪y.val,d⟫ = 0 := by
    have hh := hd.norm_sq
    simp only [norm_eq_of_mem_sphere,one_pow] at hh
    simpa [hc] using hh.unique (hasDerivAt_const _ (1:ℝ))
  let v : Directions n := ⟨‖d‖⁻¹ • d,by simp [norm_smul,hn]⟩
  have hv : ⟪y.val,v.val⟫ = 0 := by simp [v,real_inner_smul_right,ht]
  have h₀ : circle y v hv 0 = y := Subtype.ext (by simp [circle])
  have hh := curve_second (circle_smooth y v hv) (circle_velocity y v hv) (g := g)
    (by rw [h₀]; exact hg) (by rw [h₀]; exact hz)
  have hneg : deriv (deriv (fun t => g (circle y v hv t).val)) 0 < 0 := by
    simpa only [g,radial_value] using h.positive y u ho v hv
  rw [hh,h₀] at hneg
  simp [v,he] at hneg


def maximumHeight (X : C(Directions n, Ambient n)) (p : Ambient n) :=
  sSup ((fun z : Directions n => ⟪radial X z.val,p⟫) '' univ)

theorem maximumHeight_value (X : C(Directions n, Ambient n)) :
    (fun z : Directions n => maximumHeight X z.val) = Embedding.support X := by
  funext z
  simp only [maximumHeight,radial_value]
  rfl

theorem smooth_height (h : InitialHypersurface X) : Newton.Smooth (maximumHeight X) := by
  intro u
  have : Nonempty (Directions n) := ⟨u⟩
  obtain ⟨y,hy⟩ := (Embedding.support_max X u).1
  have ho : Embedding.Contact X u y := fun z =>
    ((Embedding.support_max X u).2 (mem_range_self z)).trans_eq hy.symm
  let f := fun (p z : Ambient n) => ⟪radial X z,p⟫
  apply SmoothMaximum.smooth (f := f) (y := y) _ _ (h.nondegenerate ho)
  · intro z
    exact ((radial_smooth h.immersion z).comp (f := Prod.snd)
      (u.val,z.val) contDiffAt_snd).inner ℝ contDiffAt_fst
  · intro z hz
    simpa only [f,radial_value] using h.strict_maximum ho z hz

end InitialHypersurface

end ChristoffelMinkowski.Spherical
