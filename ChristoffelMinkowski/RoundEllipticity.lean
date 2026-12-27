module

public import ChristoffelMinkowski.RoundSymbol
public import ChristoffelMinkowski.SpeedConcavity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform ellipticity in (6.2)

The differential of the speed is homogeneous of degree zero. Normalize
the curvatures by their sum and use the pinching estimate. The angle
between the normal and the radius controls the loss in ellipticity under
the change of coordinates.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Pinching

variable {n k : ℕ} {x : Fin n → ℝ} {a ε : ℝ}

theorem derivative_scale (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) (ha : 0 < a) :
    fderiv ℝ (curvatureSpeed k) (a • x) = fderiv ℝ (curvatureSpeed k) x := by
  have hp (i) : 0 < (a • x) i := mul_pos ha (hx i)
  have he : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i :=
    eventually_all.mpr fun i => ((continuous_apply i).tendsto x).eventually_const_lt (hx i)
  have hd := ((contDiffAt_curvatureSpeed k hp).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun z => a • z) x ((hasFDerivAt_id x).const_smul a)
  have hf := ((contDiffAt_curvatureSpeed k hx).differentiableAt (by simp)).hasFDerivAt.const_smul a
  have hg := hd.unique (hf.congr_of_eventuallyEq
    (he.mono fun y hy => curvatureSpeed_scale hk hkn hy ha))
  ext v
  apply mul_left_cancel₀ ha.ne'
  simpa only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
    map_smul,smul_eq_mul] using DFunLike.congr_fun hg v

theorem pinched_ellipticity (hk : 0 < k) (hkn : k ≤ n) (hε : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
      (∀ i, ε * (∑ j, x j) ≤ x i) →
      ∀ i, fderiv ℝ (curvatureSpeed k) x (Pi.single i 1) ∈ Icc a b := by
  let K : Set (Fin n → ℝ) := Icc (fun _ => ε) (fun _ => 1)
  have hK : IsCompact K := isCompact_Icc
  let D := fun p : (Fin n → ℝ) × Fin n =>
    fderiv ℝ (curvatureSpeed k) p.1 (Pi.single p.2 1)
  have hp (x) (hx : x ∈ K) (i) : 0 < x i := hε.trans_le (hx.1 i)
  have hD : ContinuousOn D (K ×ˢ univ) := by
    intro p h
    exact ((((contDiffAt_curvatureSpeed k (hp _ h.1)).fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (f := Prod.fst) continuousAt_fst).clm_apply
      (((continuous_of_discreteTopology (f := fun i : Fin n =>
        (Pi.single i 1 : Fin n → ℝ))).comp continuous_snd).continuousAt)).continuousWithinAt
  have hpos (p) (hp' : p ∈ K ×ˢ (univ : Set (Fin n))) : 0 < D p :=
    curvature_elliptic hk hkn (hp p.1 hp'.1) p.2
  obtain ⟨a,ha,hl⟩ := (hK.prod isCompact_univ).exists_forall_le' hD hpos
  obtain ⟨b,hb⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn hD
  refine ⟨a,max 1 b,ha,zero_lt_one.trans_le (le_max_left _ _),fun x hx h i => ?_⟩
  let r := ∑ j, x j
  have hx' j : x j ≤ r := Finset.single_le_sum (f := x) (fun l _ => (hx l).le) (Finset.mem_univ _)
  have hr := (hx i).trans_le (hx' i)
  have hm : (r⁻¹ • x,i) ∈ K ×ˢ (univ : Set (Fin n)) := by
    refine ⟨⟨fun j => ?_,fun j => ?_⟩,trivial⟩
    · change ε ≤ r⁻¹ * x j
      rw [← div_eq_inv_mul,le_div_iff₀ hr]
      exact h j
    · change r⁻¹ * x j ≤ 1
      rw [← div_eq_inv_mul,div_le_one hr]
      exact hx' j
  rw [← derivative_scale hk hkn hx (inv_pos.mpr hr)]
  exact ⟨hl _ hm, (le_abs_self _).trans ((hb _ hm).trans (le_max_right _ _))⟩

end ChristoffelMinkowski.Pinching

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical Newton

variable {n : ℕ} {x y : Ambient n} {a e : Fin n → Ambient n} {c : Fin n → ℝ} {l L : ℝ}

theorem projection_norm (he : Frame x e) (hy : ‖y‖ = 1) :
    (∑ i, ⟪y,e i⟫ ^ 2) = 1 - ⟪y,x⟫ ^ 2 := by
  have h := congrArg (fun w => ⟪y,w⟫) (he.expansion y)
  simp only [inner_sum,real_inner_smul_right,project,inner_sub_right,
    real_inner_self_eq_norm_sq,hy,one_pow,real_inner_comm y (e _),real_inner_comm y x] at h
  simpa only [real_inner_comm y (e _),real_inner_comm y x,sq] using h

theorem diagonal_bounds (ha : Frame y a) (he : Frame x e) (hl : 0 ≤ l) (hL : 0 ≤ L)
    (hc : ∀ i, c i ∈ Icc l L) (j : Fin n) :
    symbolEntry c e a j ∈ Icc (l * ⟪x,y⟫ ^ 2) L := by
  have h₁ := Finset.single_le_sum (f := fun i => ⟪x,a i⟫ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  rw [projection_norm ha he.unit,real_inner_comm (a j)] at h₁
  constructor
  · have hh : ⟪x,y⟫ ^ 2 ≤ ∑ i, ⟪a j,e i⟫ ^ 2 := by
      rw [projection_norm he (ha.norm_dir j)]
      linarith
    refine (mul_le_mul_of_nonneg_left hh hl).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i).1 (sq_nonneg _)
  · refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (hc i).2 (sq_nonneg ⟪a j,e i⟫))).trans ?_
    rw [← Finset.mul_sum,projection_norm he (ha.norm_dir j)]
    exact mul_le_of_le_one_right hL (sub_le_self _ (sq_nonneg _))

end ChristoffelMinkowski.Continuation.Radial
