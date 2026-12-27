module

public import ChristoffelMinkowski.GaussJacobian
public import ChristoffelMinkowski.FamilyEstimates
import Mathlib.Tactic.FieldSimp

/-!
# The angular change of variables in Lemma 6.2

Translate the support function to the center of the radial graph. The
inverse Gauss parametrization then has the same direction as the radius.
Its radial projection provides the inverse change of variables, with
Jacobian equal to the reciprocal of pₙ(κ) ρⁿ v.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}

/-- The support function relative to z and the point of contact at each normal. -/
theorem translated_gauss (h : Regular W z t) (hw : SolvesAt k φ W t) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.Strict ∧
      (∀ u : Directions n, B.s u.val = Embedding.support (W t).X u - ⟪z,u.val⟫) ∧
      ∀ y, B.gauss ((W t).ν y).val = (W t).X y - z ∧
        ∀ m : ℕ, pk m (B.radii ((W t).ν y)) = pk m (fun i => ((W t).κ y i)⁻¹) := by
  have : Nonempty (Directions n) := directions_nonempty n
  let s := Embedding.support (W t).X
  let f := fun w => extend s w - ⟪z,w⟫
  have hf (u : Directions n) : f u.val = s u - ⟪z,u.val⟫ := by simp [f, extend_dir]
  have hs := smooth_support hw.density hw.injective hw.smooth
  have hp := hw.density.translate z
  choose r hr _ using hp
  let R := fun u => r u ∘ Tuple.sort (r u)
  have he (u) : PrincipalRadii (fun w : Directions n => f w.val) u (R u) := by
    rw [funext hf]
    exact (hr u).reorder (Tuple.sort _)
  let B : WeakLimit.Support (Ambient n) n := {
    s := f
    smooth := fun u => (hs u).sub (contDiffAt_const.inner ℝ contDiffAt_id)
    positive := fun u => by
      rw [hf]
      exact (Approximation.mem_interior_iff s.continuous).mp h.inside u
    radii := R
    ordered := fun _ => Tuple.monotone_sort _
    principal := fun u => (he u).2 }
  have hb : B.Strict := fun u => (he u).1
  refine ⟨B, hb, hf, fun y => ⟨?_, ?_⟩⟩
  · symm
    apply B.eq_gauss (B.body_support hb)
    · intro u
      change _ ≤ f u.val
      rw [inner_sub_left, hf]
      exact sub_le_sub ((Embedding.support_max (W t).X u).2 (mem_range_self y)) le_rfl
    · change _ = f ((W t).ν y).val
      rw [inner_sub_left, hf]
      exact congrArg (· - ⟪z, ((W t).ν y).val⟫)
        (Embedding.contact_value (h.normal.supporting y)).symm
  · intro m
    have hu := (hw.radii y).translate z
    have hv := he ((W t).ν y)
    rw [funext hf] at hv
    obtain ⟨σ,hσ⟩ := hu.permutation hv
    exact (pk_perm m (B.radii ((W t).ν y)) σ).symm.trans (congrArg (pk m) (funext hσ).symm)

/-- The map from the radial direction to the outward normal is bijective. -/
theorem angular_bijective (h : Regular W z t) (hw : SolvesAt k φ W t) :
    Function.Bijective ((W t).ν ∘ label W z t) := by
  have : Nonempty (Directions n) := directions_nonempty n
  constructor
  · intro u v huv
    have hc : Embedding.Contact (W t).X ((W t).ν (label W z t u)) (label W z t v) := by
      rw [Function.comp_apply, Function.comp_apply] at huv
      rw [huv]
      exact h.normal.supporting _
    have he := RadialSlice.contact_unique (hw.radii _) (h.normal.supporting _) hc
    exact (h.project u).symm.trans ((congrArg (fun x => directionOf (x - z)) he).trans (h.project v))
  · intro u
    obtain ⟨y, hy⟩ := (Embedding.support_max (W t).X u).1
    obtain ⟨v, rfl⟩ := h.onto y
    exact ⟨v, h.normal.unique u _ fun a =>
      ((Embedding.support_max _ u).2 (mem_range_self a)).trans_eq hy.symm⟩

/-- The area element of the change from the radial direction to the normal. -/
def areaFactor (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (u : Directions n) :=
  pk n ((W t).κ (label W z t u)) * (radius W z t u.val ^ n * factor W z t u)

theorem angular_jacobian (h : Regular W z t) (hw : SolvesAt k φ W t) :
    ∃ e : Directions n ≃ₜ Directions n, (∀ u, e u = (W t).ν (label W z t u)) ∧
      (∀ u : Directions n, ContDiffAt ℝ ∞ (cone e.symm) u.val) ∧
      ∀ u, jacobian e.symm (e u) * areaFactor W z t u = 1 := by
  let e := Equiv.ofBijective ((W t).ν ∘ label W z t) (angular_bijective h hw)
  obtain ⟨B, _, _, hg⟩ := translated_gauss h hw
  have he (u) : B.gauss (e u).val = radius W z t u.val • u.val := by
    rw [show e u = (W t).ν (label W z t u) from rfl, (hg _).1, h.radial, add_sub_cancel_left]
  have hdir (v) : (e.symm v).val = unit (B.gauss v.val) := by
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [e.symm_apply_apply, he, unit, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, abs_of_pos (h.positive u), inv_smul_smul₀ (h.positive u).ne']
  have hx : cone e.symm = inverseCone B := by
    funext x
    by_cases hn : x = 0
    · simp [hn, cone, inverseCone]
    rw [cone, hdir, inverseCone, show (directionOf x).val = unit x by simp [directionOf, hn]]
  have hc : Continuous e.symm := by
    apply continuous_iff_continuousAt.mpr
    intro v
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    have hs := (inverseCone_smooth B v).continuousAt
    rw [← hx] at hs
    exact (hs.comp (f := Subtype.val) continuous_subtypeVal.continuousAt).congr
      (Eventually.of_forall (cone_dir _))
  refine ⟨hc.homeoOfEquivCompactToT2.symm, fun _ => rfl, ?_, ?_⟩
  · intro u
    change ContDiffAt ℝ ∞ (cone e.symm) u.val
    rw [hx]
    exact inverseCone_smooth B u
  · intro u
    change jacobian e.symm (e u) * areaFactor W z t u = 1
    have ha : 0 < ⟪u.val,(e u).val⟫ := h.angle u
    have hp := h.positive u
    have hκ : 0 < pk n ((W t).κ (label W z t u)) :=
      pk_pos le_rfl (fun i => inv_pos.mp ((hw.radii _).1 i))
    have hprod : pk n (B.radii (e u)) = (pk n ((W t).κ (label W z t u)))⁻¹ := by
      rw [show e u = (W t).ν (label W z t u) from rfl, (hg _).2, pk_top, pk_top,
        Finset.prod_inv_distrib]
    rw [jacobian, hx, inverseCone_det B hp (he u), hprod, abs_of_pos (by positivity),
      areaFactor, factor]
    change _ * (_ * (_ * ⟪u.val,(e u).val⟫⁻¹)) = 1
    field_simp

theorem areaFactor_continuous (h : Regular W z t) (hw : SolvesAt k φ W t) :
    Continuous (areaFactor W z t) := by
  obtain ⟨e, _, hs, hj⟩ := angular_jacobian h hw
  exact (sphere_change_inverse e hs hj).1

/-- The change of variables used in the two integrals of Lemma 6.2. -/
theorem change (h : Regular W z t) (hw : SolvesAt k φ W t)
    (g : Directions n → ℝ) (hg : Continuous g) :
    (∫ u, g u ∂area n) =
    ∫ u, g ((W t).ν (label W z t u)) *
      (pk n ((W t).κ (label W z t u)) * (radius W z t u.val ^ n * factor W z t u)) ∂area n := by
  obtain ⟨e, he, hs, hj⟩ := angular_jacobian h hw
  simpa only [he, areaFactor] using (sphere_change_inverse e hs hj).2 g hg

/-- The density of the pulled back measure is continuous even at repeated
principal curvatures. -/
theorem continuous_weight (hkn : k ≤ n) (h : Regular W z t) (hw : SolvesAt k φ W t) :
    Continuous (fun u : Directions n => pk (n-k) ((W t).κ (label W z t u)) *
      (radius W z t u.val ^ n * factor W z t u)) := by
  obtain ⟨e, he, hs, hj⟩ := angular_jacobian h hw
  have hc : Continuous (fun u => (W t).p (e u) * areaFactor W z t u) :=
    ((W t).p.continuous.comp e.continuous).mul (sphere_change_inverse e hs hj).1
  apply hc.congr
  intro u
  rw [he, Embedding.density_at_normal hw.density (hw.radii _), areaFactor, ← mul_assoc,
    pk_inv_mul_top hkn (fun i => inv_pos.mp ((hw.radii _).1 i))]

end ChristoffelMinkowski.Continuation.Radial
