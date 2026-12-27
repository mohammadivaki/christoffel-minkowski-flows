module

public import ChristoffelMinkowski.GuanMaSecond
import ChristoffelMinkowski.Evolution
import Mathlib.Tactic.Linarith

/-!
# Second derivatives in the ambient space

We convert the intrinsic estimates of Guan and Ma to bounds on the
first two derivatives of the extension constant along positive rays.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Newton Continuation

variable {n k : ℕ} {R a b : ℝ} {B : WeakLimit.Support (Ambient n) n}

private theorem radial_first (B : WeakLimit.Support (Ambient n) n) {x : Ambient n} (hx : x ≠ 0) :
    fderiv ℝ (radial B).s x x = 0 := by
  have h : ContDiffAt ℝ ∞ (radial B).s x :=
    (B.smooth ⟨_, unit_mem hx⟩).comp (f := unit) _ (unit_smooth hx)
  refine Evolution.radial_eq_zero (h.differentiableAt (by simp)).hasFDerivAt ?_
  intro r hr
  change B.s (unit (r • x)) = B.s (unit x)
  simp only [unit, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

private theorem radial_second (B : WeakLimit.Support (Ambient n) n)
    (u : Directions n) (v : Ambient n) :
    fderiv ℝ (fderiv ℝ (radial B).s) u.val v u.val = -fderiv ℝ (radial B).s u.val v := by
  have hd := ((((radial B).smooth u).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_id _)
  have he : (fun x => fderiv ℝ (radial B).s x x) =ᶠ[𝓝 u.val] fun _ => 0 :=
    (eventually_ne_nhds (norm_ne_zero_iff.mp (by simp))).mono fun _ hx => radial_first B hx
  have hh := hd.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; simpa using DFunLike.congr_fun hh v)

private def project (u : Directions n) (v : Ambient n) : Tangent u :=
  ⟨v - ⟪u.val,v⟫ • u.val, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by simp [inner_sub_right, real_inner_smul_right])⟩

private theorem dot_le (u : Directions n) (v : Ambient n) : |⟪u.val,v⟫| ≤ ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (by simp)

private theorem project_le (u : Directions n) (v : Ambient n) : ‖project u v‖ ≤ 2*‖v‖ := by
  refine (norm_sub_le v (⟪u.val,v⟫ • u.val)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]
  linarith [dot_le u v]

namespace Control

variable (h : Control k R a b (radial B))
include h

theorem first (hR : 0 < R) (u : Directions n) (v : Ambient n) :
    |fderiv ℝ (radial B).s u.val v| ≤ 4*R*‖v‖ := by
  let w := project u v
  have he : fderiv ℝ (radial B).s u.val w.val = fderiv ℝ (radial B).s u.val v := by
    change fderiv ℝ (radial B).s u.val (v - ⟪u.val,v⟫ • u.val) = _
    rw [map_sub, map_smul, radial_first B (norm_ne_zero_iff.mp (by simp)), smul_zero, sub_zero]
  rw [← he]
  by_cases hw : w.val = 0
  · rw [hw, map_zero, abs_zero]; positivity
  let e : Directions n := ⟨_, unit_mem hw⟩
  have ho : ⟪u.val,e.val⟫ = 0 := by
    change ⟪u.val,‖w.val‖⁻¹ • w.val⟫ = 0
    rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop,
      mul_zero]
  have hv : w.val = ‖w‖ • e.val := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w.val).symm
  rw [hv, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul (project_le u v) (h.gradient _ _ ho) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem second_tangent (hR : 0 < R) (hs : B.Strict) (u : Directions n) (v w : Tangent u) :
    |fderiv ℝ (fderiv ℝ (radial B).s) u.val v.val w.val| ≤
      (n*R + 2*R)*‖v‖*‖w‖ := by
  let A := radial B
  have ha : A.Strict := hs
  have he := bilinear A u w v
  rw [form, radial_first B (norm_ne_zero_iff.mp (by simp)), sub_zero] at he
  rw [eq_sub_of_add_eq he]
  refine (abs_sub _ _).trans ?_
  have h₁ (i : Fin n) : |A.radii u i * ⟪basis A u i,w⟫ * ⟪basis A u i,v⟫| ≤ R*‖w‖*‖v‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (ha u i)]
    have hi (z : Tangent u) : |⟪basis A u i,z⟫| ≤ ‖z‖ :=
      (abs_real_inner_le_norm _ _).trans (by simp)
    exact mul_le_mul (mul_le_mul (h.radius u i) (hi w) (abs_nonneg _) hR.le)
      (hi v) (abs_nonneg _) (by positivity)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  rw [abs_mul, abs_of_pos (A.positive u)]
  refine (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hsum)
    (mul_le_mul (h.value u) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity))).trans_eq ?_
  change _ + 2*R*(‖w‖*‖v‖) = _
  ring

theorem second (hR : 0 < R) (hs : B.Strict) (u : Directions n) (v w : Ambient n) :
    |fderiv ℝ (fderiv ℝ (radial B).s) u.val v w| ≤
      (4*(n*R + 2*R) + 8*R)*‖v‖*‖w‖ := by
  let L := fderiv ℝ (radial B).s u.val
  let D := fderiv ℝ (fderiv ℝ (radial B).s) u.val
  have he : D v w = D (project u v).val (project u w).val -
      (⟪u.val,v⟫ * L w + ⟪u.val,w⟫ * L v) := by
    change D v w = D (v - ⟪u.val,v⟫ • u.val) (w - ⟪u.val,w⟫ • u.val) - _
    simp only [D,L,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    rw [((radial B).smooth u).isSymmSndFDerivAt (by simp) u.val w, radial_second B u v,
      radial_second B u w, radial_second B u u.val, radial_first B (norm_ne_zero_iff.mp (by simp))]
    ring
  change |D v w| ≤ _
  rw [he]
  refine (abs_sub _ _).trans ?_
  have h₁ := (h.second_tangent hR hs u (project u v) (project u w)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (project_le u v) (by positivity)) (project_le u w)
      (norm_nonneg _) (by positivity))
  have h₂ (x y : Ambient n) : |⟪u.val,x⟫ * L y| ≤ ‖x‖*(4*R*‖y‖) := by
    rw [abs_mul]
    exact mul_le_mul (dot_le u x) (h.first hR u y) (abs_nonneg _) (norm_nonneg _)
  exact (add_le_add h₁ ((abs_add_le _ _).trans (add_le_add (h₂ v w) (h₂ w v)))).trans_eq (by ring)

theorem low_jets (hR : 0 < R) (hs : B.Strict) (m : ℕ) (hm : m ≤ 2) (u : Directions n) :
    ‖iteratedFDeriv ℝ m (B.s ∘ unit) u.val‖ ≤ 4*(n*R + 2*R) + 8*R := by
  change ‖iteratedFDeriv ℝ m (radial B).s u.val‖ ≤ _
  have hn : 0 ≤ (n : ℝ) * R := by positivity
  interval_cases m
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_pos ((radial B).positive u)]
    linarith [h.value u]
  · rw [norm_iteratedFDeriv_one]
    exact ((fderiv ℝ (radial B).s u.val).opNorm_le_bound (show 0 ≤ 4*R by positivity)
      (fun v => by rw [Real.norm_eq_abs]; exact h.first hR u v)).trans (by linarith)
  · rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
    intro v w
    rw [Real.norm_eq_abs]
    exact h.second hR hs u v w

end Control

end ChristoffelMinkowski.GuanMa
