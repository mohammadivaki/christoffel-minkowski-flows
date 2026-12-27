module

public import ChristoffelMinkowski.BellmanBounds
public import ChristoffelMinkowski.RadialShape
public import ChristoffelMinkowski.PrincipalBasis

/-!
# Curvature in terms of the radial Hessian

In the radial parametrization the tangential derivative of the
position map is orthogonal to the outer normal. Differentiating
this identity yields the second fundamental form used in (6.3).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

open RadialSlice

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {u y : Directions n} {v w : Ambient n} {P : Continuation.Bounds} {e : Basis n}


abbrev outer (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (u : Directions n) :=
  ((W t).ν (label W z t u)).val

abbrev angle (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (u : Directions n) :=
  ⟪u.val,outer W z t u⟫

theorem regular_rays (h : Regular W z t) : OnRays (radius W z t) := by
  have hh : ∀ s ∈ ({t} : Set ℝ), Regular W z s := by simpa
  exact onRays (radiallyConstant hh) (mem_singleton _)

theorem dradius (h : Regular W z t) (u : Directions n) (v : Ambient n) :
    HasDerivAt (fun s => radius W z t (curve u v s).val) (fderiv ℝ (radius W z t) u.val v) 0 := by
  have hd := ((h.spatial (curve u v 0)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt 0 (curve_deriv u v)
  apply hd.congr_deriv
  simp only [curve_zero,tangent,map_sub,map_smul,
    (regular_rays h).radial (tube_ne (tube_sphere n u.prop)),smul_zero,sub_zero]

theorem dposition (h : Regular W z t) (u : Directions n) (v : Ambient n) :
    HasDerivAt (fun s => (W t).X (label W z t (curve u v s)))
      (radius W z t u.val • tangent u v + fderiv ℝ (radius W z t) u.val v • u.val) 0 := by
  simp only [h.radial]
  apply (((dradius h u v).smul (curve_deriv u v)).const_add z).congr_deriv
  simp only [curve_zero]

theorem normal_identity (h : Regular W z t) (u : Directions n) (w : Ambient n) :
    radius W z t u.val * ⟪outer W z t u,w⟫ = angle W z t u *
      (radius W z t u.val * ⟪u.val,w⟫ - fderiv ℝ (radius W z t) u.val w) := by
  have hm : IsLocalMax (fun s => ⟪(W t).X (label W z t (curve u w s)),outer W z t u⟫) 0 :=
    Eventually.of_forall fun s => by
      simp only [curve_zero]
      exact h.normal.supporting (label W z t u) _
  have he := hm.hasDerivAt_eq_zero ((dposition h u w).inner ℝ
    (hasDerivAt_const _ (outer W z t u)))
  simp only [inner_zero_right,zero_add,inner_add_left,real_inner_smul_left,tangent,
    inner_sub_left,real_inner_comm (outer W z t u) w] at he
  unfold angle
  linarith only [he]

theorem tangent_radius (h : Regular W z t) (hw : ⟪outer W z t u,w⟫ = 0) :
    fderiv ℝ (radius W z t) u.val w = radius W z t u.val * ⟪u.val,w⟫ := by
  have he := normal_identity h u w
  rw [hw,mul_zero] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (h.angle u).ne')).symm

theorem dnormal (h : Regular W z t) (hs : SolvesAt k φ W t) (hv : ⟪outer W z t u,v⟫ = 0) :
    HasDerivAt (fun s => outer W z t (curve u v s))
      (radius W z t u.val • fderiv ℝ (Signed.N W t) ((W t).X (label W z t u)) v) 0 := by
  have hp : HasDerivAt (fun s => (W t).X (label W z t (curve u v s)))
      (radius W z t u.val • v) 0 := by
    apply (dposition h u v).congr_deriv
    rw [tangent_radius h hv,tangent,smul_sub,smul_smul,sub_add_cancel]
  have hn : ContDiffAt ℝ ∞ (Signed.N W t) ((W t).X (label W z t (curve u v 0))) :=
    (Signed.smooth_N hs _).comp (f := fun w => (t,w)) _
      (contDiffAt_const.prodMk contDiffAt_id)
  have he := ((hn.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp)
  rw [curve_zero,map_smul] at he
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun _ => (Signed.on_surface hs _).2.symm)

theorem dgradient (h : Regular W z t) (u : Directions n) (v w : Ambient n) :
    HasDerivAt (fun s => fderiv ℝ (radius W z t) (curve u v s).val w)
      (fderiv ℝ (fderiv ℝ (radius W z t)) u.val v w +
        ⟪u.val,v⟫ * fderiv ℝ (radius W z t) u.val w) 0 := by
  have hd := (((h.spatial (curve u v 0)).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 (curve_deriv u v)
  apply (hd.clm_apply (hasDerivAt_const _ w)).congr_deriv
  simp only [curve_zero,tangent,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,
    Function.comp_apply,_root_.map_zero,add_zero]
  rw [(h.spatial u).isSymmSndFDerivAt (by simp) u.val w,
    (regular_rays h).mixed (tube_ne (tube_sphere n u.prop))]
  ring

theorem form_at (h : Regular W z t) (hs : SolvesAt k φ W t) (hv : ⟪outer W z t u,v⟫ = 0)
    (hw : ⟪outer W z t u,w⟫ = 0) :
    UnitGradient.form (Signed.N W t) ((W t).X (label W z t u)) v w =
      angle W z t u / radius W z t u.val * (⟪v,w⟫ - ⟪u.val,v⟫ * ⟪u.val,w⟫) -
      angle W z t u / radius W z t u.val ^ 2 * fderiv ℝ (fderiv ℝ (radius W z t)) u.val v w := by
  have hc := curve_deriv u v
  have hn := dnormal h hs hv
  have hr := dradius h u v
  have hw' := hasDerivAt_const (0 : ℝ) w
  have h₁ := hr.mul (hn.inner ℝ hw')
  have h₂ := (hc.inner ℝ hn).mul (((hr.mul (hc.inner ℝ hw')).sub (dgradient h u v w)))
  have he := h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall fun s => normal_identity h (curve u v s) w))
  simp only [Pi.mul_apply,Pi.sub_apply,curve_zero,hw,inner_zero_right,zero_add,mul_zero,
    real_inner_smul_left,
    tangent_radius h hw,tangent_radius h hv,sub_self,tangent,inner_sub_left] at he
  unfold UnitGradient.form angle
  have hr' := h.positive u
  field_simp
  linarith only [he]

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
