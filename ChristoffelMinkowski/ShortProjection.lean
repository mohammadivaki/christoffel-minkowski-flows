module

public import ChristoffelMinkowski.ShortCorrection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Projecting a solution of the auxiliary Cauchy problem

We differentiate the radial average in time on the closed slab, including
the one-sided derivatives at its endpoints.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {hT : 0 < T}

def solution (u : Classical n α hT) (t : ℝ) :=
  average weight (slice u (projIcc 0 T hT.le t))

theorem solution_slice (u : Classical n α hT) (t : Icc (0:ℝ) T) :
    solution u t = average weight (slice u t) := by
  rw [solution,projIcc_of_mem hT.le t.property]

theorem solution_initial {u : Classical n α hT} (hu : ZeroInitial u) :
    solution u 0 = 0 := by
  rw [show (0:ℝ) = (initial hT).val from rfl,solution_slice]
  ext x
  unfold ZeroInitial at hu
  simp [average,slice,hu]

theorem time_slope (u : Classical n α hT) (x : Ambient n) (t : Icc (0:ℝ) T)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) T \ {t.val}) :
    |slope (timeExtension hT.le u x) t.val s| ≤ ‖timeDerivL u‖ := by
  have hh := norm_apply_slabMk_sub_le u x ⟨s,hs.1⟩ t
  have hn : s ≠ t.val := hs.2
  simp only [slope_def_field,timeExtension_def,projIcc_of_mem hT.le hs.1,
    projIcc_of_mem hT.le t.property]
  rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))]
  simpa only [Real.norm_eq_abs] using! hh

theorem solution_time (u : Classical n α hT) (x : Ambient n) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => solution u s x)
      (∫ r in (1:ℝ)..2, weight r * timeDerivL u (slabMk (r • x) t)) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let F := fun s r => weight r * slope (timeExtension hT.le u (r • x)) t.val s
  have hc (s : ℝ) : Continuous (fun r : ℝ => timeExtension hT.le u (r • x) s) := by
    simp only [timeExtension_def]
    exact (u.contDiff_spatialSlice _).continuous.comp
      (show Continuous (fun r : ℝ => r • x) from continuous_id.smul continuous_const)
  have he (s : ℝ) : (∫ r in (1:ℝ)..2, F s r) = slope (fun s => solution u s x) t.val s := by
    have hi (w) : IntervalIntegrable (fun r => weight r * timeExtension hT.le u (r • x) w)
        volume 1 2 := (weight_cont.mul (hc w)).intervalIntegrable _ _
    simp only [F,slope_def_field,← mul_div_assoc,mul_sub]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (hi s) (hi t.val)]
    simp only [solution,average,smul_eq_mul,slice,timeExtension_def]
  simp_rw [show slope (fun s => solution u s x) t.val = fun s => ∫ r in (1:ℝ)..2, F s r
    from (funext he).symm]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun r => |weight r| * ‖timeDerivL u‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun s => Continuous.aestronglyMeasurable ?_
    simp only [F,slope_def_field]
    exact weight_cont.mul (((hc s).sub (hc t.val)).div_const _)
  · refine eventually_of_mem self_mem_nhdsWithin fun s hs => Eventually.of_forall fun r _ => ?_
    unfold F
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (time_slope u _ t hs) (abs_nonneg _)
  · exact (weight_cont.abs.mul continuous_const).intervalIntegrable _ _
  · exact Eventually.of_forall fun r _ => (hasDerivWithinAt_iff_tendsto_slope.mp
      (u.hasTimeDerivWithinAt (r • x) t)).const_mul _


theorem solution_spatial (u : Classical n α hT) (t : ℝ) :
    ContDiff ℝ 2 (solution u t) := by
  have hv : ContDiff ℝ 2 (slice u (projIcc 0 T hT.le t)) := u.contDiff_spatialSlice _
  have hw : ContDiff ℝ 2 weight := by unfold weight; fun_prop
  have hc : ContDiff ℝ 2 (fun p : Ambient n × ℝ =>
      weight p.2 • slice u (projIcc 0 T hT.le t) (p.2 • p.1)) :=
    (hw.comp contDiff_snd).smul (hv.comp (contDiff_snd.smul contDiff_fst))
  exact ContDiff.parametric_intervalIntegral (n := 2) hc

def AnnulusPDE (A : Directions n → Array n) (u : Classical n α hT) (f : Round n α T) : Prop :=
  ∀ (x : Directions n) t r, r ∈ Icc (1:ℝ) 2 →
    timeDerivL u (slabMk (r • x.val) t) - annular (A x) x.val r (slice u t) =
      f (slabMk x t)

def SpherePDE (A : Directions n → Array n) (u : Classical n α hT) (f : Round n α T) : Prop :=
  ∀ (x : Directions n) (t : Icc (0:ℝ) T), HasDerivWithinAt (fun s => solution u s x.val)
    (angular (A x) (solution u t) x.val + f (slabMk x t)) (Icc 0 T) t

theorem project_equation {A : Directions n → Array n} {u : Classical n α hT}
    {g f : Round n α T} (hu : AnnulusPDE A u g)
    (hf : ∀ (x : Directions n) t, g (slabMk x t) + average second (slice u t) x.val =
      f (slabMk x t)) : SpherePDE A u f := by
  intro x t
  refine (solution_time u x.val t).congr_deriv ?_
  have hi : IntervalIntegrable (fun r : ℝ => weight r * timeDerivL u (slabMk (r • x.val) t))
      volume 1 2 := by
    have hc := (spatialSlice t).continuous.comp
      (show Continuous (fun r : ℝ => r • x.val) from continuous_id.smul continuous_const)
    apply Continuous.intervalIntegrable
    simpa only [Function.comp_def,spatialSlice_apply] using!
      weight_cont.mul ((timeDerivL u).continuous.comp hc)
  have hj : IntervalIntegrable (fun r : ℝ => weight r * g (slabMk x t)) volume 1 2 :=
    (weight_cont.mul continuous_const).intervalIntegrable _ _
  have he : (∫ r in (1:ℝ)..2, weight r * timeDerivL u (slabMk (r • x.val) t) -
      weight r * g (slabMk x t)) =
      (∫ r in (1:ℝ)..2, weight r * annular (A x) x.val r (slice u t)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num)] at hr
    dsimp only
    rw [← mul_sub,← hu x t r hr,sub_sub_cancel]
  have hv : ContDiff ℝ 2 (slice u t) := u.contDiff_spatialSlice t
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_mul_const,weight_mass,
    one_mul,angular_average (A x) hv x.val] at he
  rw [solution_slice,← hf]
  exact (sub_eq_iff_eq_add.mp he).trans (by ring)

attribute [local semireducible] TauCeti.ParabolicC2HolderSpace

theorem project_solver (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) {K : ℝ} (hK : 0 < K) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {T} {hT : 0 < T}, T ≤ τ → ∀ A : Directions n → Array n,
      ∀ S : Source n α hT, ‖S‖ ≤ K → (∀ f, ZeroInitial (S f) ∧ AnnulusPDE A (S f) f) →
      ∃ V : Source n α hT, ‖V‖ ≤ 2 * K ∧
        ∀ f, ZeroInitial (V f) ∧ SpherePDE A (V f) f := by
  obtain ⟨τ,hτ,hh⟩ := correct_forcing n hα hα₁ hK
  refine ⟨τ,hτ,?_⟩
  intro T hT ht A S hS he
  obtain ⟨L,hl,hL⟩ := hh ht S hS fun f => (he f).1
  refine ⟨S.comp L, (S.opNorm_comp_le L).trans ?_, fun f => ⟨(he (L f)).1,
    project_equation (he (L f)).2 (hL f)⟩⟩
  rw [mul_comm]
  exact mul_le_mul hl hS (norm_nonneg _) (by norm_num)

end ChristoffelMinkowski.Short

