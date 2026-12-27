module

public import ChristoffelMinkowski.RadialInverse

/-!
# Equation (6.1) in radial coordinates

At a fixed normal the derivatives of the two heights at contact coincide.
One is the normal velocity in (1.8). In radial coordinates the other
is the time derivative of the radial function times the cosine of the
angle between the radius and the normal.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation
open Spherical

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {t : ℝ}
    {z : Ambient n} {I : Set ℝ} {δ : ℝ}

theorem SolvesAt.radial (h : SolvesAt k φ W t) (hz : z ∈ _root_.interior (body (W t))) :
    Radial.Regular W z t :=
  ⟨h.spacetime, h.smooth, h.outward, hz, radial_bijective h.outward h.injective h.density hz⟩

namespace Radial

def factor (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (u : Directions n) :=
  ⟪u.val, ((W t).ν (label W z t u)).val⟫⁻¹

theorem Regular.angle (h : Regular W z t) (u : Directions n) :
    0 < ⟪u.val, ((W t).ν (label W z t u)).val⟫ := by
  have hh := h.height (label W z t u)
  rw [h.radial, add_sub_cancel_left, real_inner_smul_left] at hh
  exact pos_of_mul_pos_right hh (h.positive u).le

def graph (h : ∀ t ∈ I, Regular W z t) : Graph W z I where
  ρ := radius W z
  v := factor W z
  label := label W z
  onto t ht := (h t ht).onto
  radial t ht := (h t ht).radial
  smooth t ht := (h t ht).spatial
  positive t ht := (h t ht).positive
  v_pos t ht u := inv_pos.mpr ((h t ht).angle u)

theorem radiallyConstant (h : ∀ t ∈ I, Regular W z t) : (graph h).RadiallyConstant :=
  fun t _ w _ hr => radius_scale W z t w hr

theorem support_rate (hw : SolvesAt k φ W t) (y : Directions n) :
    HasDerivAt (fun s => Embedding.support (W s).X ((W t).ν y))
      (mu k φ W t * φ ((W t).ν y).val ^ (-(1 : ℝ) / k) - speedF k W t y) t := by
  have := directions_nonempty n
  let v := (W t).ν y
  have hs : DifferentiableAt ℝ (fun s => Embedding.support (W s).X v) t := by
    have hh := (hw.smooth_support v).comp (f := fun s => (s,v.val)) t
      (contDiffAt_id.prodMk contDiffAt_const)
    simpa only [Function.comp_def, extend_dir] using hh.differentiableAt (by simp)
  have he := Embedding.derivative_at_contact (X := fun r => (W r).X)
    (D := fun r => (W r).D) (u := v) (y := y) hs.hasDerivAt
    (hw.regular.derivative.self_of_nhds y)
    (Embedding.contact_value (hw.outward.supporting y)).symm
    (Eventually.of_forall fun s => (Embedding.support_max (W s).X v).2 (mem_range_self y))
  apply hs.hasDerivAt.congr_deriv
  rw [he, hw.motion, velocity, real_inner_smul_left]
  simp [v, speedF, mu]

/-- The factor v is the reciprocal of the normal component of the unit ray. -/
theorem evolves (h : ∀ t ∈ I, Regular W z t) (hw : ∀ t ∈ I, SolvesAt k φ W t) :
    (graph h).Evolves k φ := by
  intro t ht u
  have := directions_nonempty n
  let y := label W z t u
  let v := (W t).ν y
  let r := fun s => radius W z s u.val
  obtain ⟨hs, he⟩ := (h t ht).smooth_radius u
  have hr : HasDerivAt r (deriv r t) t :=
    ((hs.comp (f := fun s => (s,u.val)) t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)).hasDerivAt
  have hm : IsLocalMax (fun s => ⟪z + r s • u.val, v.val⟫ -
      Embedding.support (W s).X v) t := by
    filter_upwards [he] with s h'
    change _ ≤ ⟪z + radius W z t u.val • u.val, v.val⟫ - Embedding.support (W t).X v
    rw [← (h t ht).radial, Embedding.contact_value ((hw t ht).outward.supporting y)]
    change _ ≤ ⟪(W t).X y, v.val⟫ - ⟪(W t).X y, v.val⟫
    rw [sub_self]
    apply sub_nonpos.mpr
    change ⟪z + radius W z s u.val • u.val, v.val⟫ ≤ _
    rw [← h']
    exact (Embedding.support_max (W s).X v).2 (mem_range_self _)
  have heq := hm.hasDerivAt_eq_zero ((((hr.smul_const u.val).const_add z).inner ℝ
    (hasDerivAt_const _ v.val)).sub (support_rate (hw t ht) y))
  simp only [inner_zero_right, zero_add, real_inner_smul_left, sub_eq_zero] at heq
  apply hr.congr_deriv
  change deriv r t = (mu k φ W t * φ v.val ^ (-(1 : ℝ) / k) - speedF k W t y) *
    ⟪u.val,v.val⟫⁻¹
  rw [← heq, mul_inv_cancel_right₀ ((h t ht).angle u).ne']

end Radial
end ChristoffelMinkowski.Continuation
