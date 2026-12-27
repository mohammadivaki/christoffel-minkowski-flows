module

public import ChristoffelMinkowski.ShortProjection
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Hölder bounds for the projected spatial derivatives

Differentiating a radial average once multiplies its weight by the
radius. The first and second spatial derivatives therefore satisfy
uniform bounds of the same kind as the solution.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {hT : 0 < T}

abbrev Dual (n : ℕ) := Ambient n →L[ℝ] ℝ
abbrev Derivatives (n : ℕ) := ℝ × Dual n × Bilinear n

def jet (s : Ambient n → ℝ) (x : Ambient n) : Derivatives n :=
  (s x, fderiv ℝ s x, fderiv ℝ (fderiv ℝ s) x)

theorem pair_bound {X E Y : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X E) (g : HolderSpace α X Y) :
    ‖HolderSpace.prodMkL (f,g)‖ ≤ ‖f‖ + ‖g‖ := by
  have he : HolderSpace.prodMkL (f,g) =
      HolderSpace.compLeftL (.inl ℝ E Y) f + HolderSpace.compLeftL (.inr ℝ E Y) g := by
    exact HolderSpace.ext fun x => by simp
  rw [he]
  apply (norm_add_le _ _).trans
  exact add_le_add (((HolderSpace.compLeftL _).le_of_opNorm_le
    ((HolderSpace.norm_compLeftL_le _).trans (ContinuousLinearMap.norm_inl_le_one ℝ E Y)) f).trans_eq
      (one_mul _))
    (((HolderSpace.compLeftL _).le_of_opNorm_le
      ((HolderSpace.norm_compLeftL_le _).trans (ContinuousLinearMap.norm_inr_le_one ℝ E Y)) g).trans_eq
        (one_mul _))

attribute [local semireducible] TauCeti.ParabolicC2HolderSpace

theorem projected_jet (n : ℕ) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T} (hT : 0 < T),
      ∃ V : Classical n α hT →L[ℝ] Field n α T (Derivatives n),
        ‖V‖ ≤ B ∧ ∀ u (x : Directions n) t, V u (slabMk x t) =
          jet (solution u t.val) x.val := by
  have hw : ContDiff ℝ 1 weight := by unfold weight; fun_prop
  have hr : ContDiff ℝ 1 (fun t => weight t * t) := hw.mul contDiff_id
  obtain ⟨A,hA,hU⟩ := mean_operator ℝ n hα weight weight_cont
  obtain ⟨B,hB,hV⟩ := mean_operator (Dual n) n hα _ hr.continuous
  obtain ⟨C,hC,hW⟩ := mean_operator (Bilinear n) n hα (fun t => weight t * t * t)
    (hr.continuous.mul continuous_id)
  refine ⟨A * 24 + (B * 24 + C),by positivity,?_⟩
  intro T hT
  obtain ⟨U,hu,h₀⟩ := hU T
  obtain ⟨V,hv,h₁⟩ := hV T
  obtain ⟨W,hw',h₂⟩ := hW T
  let L : Classical n α hT →L[ℝ] Field n α T (Dual n × Bilinear n) :=
    HolderSpace.prodMkL.comp ((V.comp (spatialFDerivHolderL hα₁)).prod
      (W.comp spatialSecondFDerivL))
  let J : Classical n α hT →L[ℝ] Field n α T (Derivatives n) :=
    HolderSpace.prodMkL.comp ((U.comp (valueHolderL hα₁)).prod L)
  refine ⟨J,J.opNorm_le_bound (by positivity) ?_,?_⟩
  · intro u
    have hu' := (U.le_of_opNorm_le hu (valueHolderL hα₁ u)).trans
      (mul_le_mul_of_nonneg_left (norm_valueHolderL_le_mul _ _) hA.le)
    have hv' := (V.le_of_opNorm_le hv (spatialFDerivHolderL hα₁ u)).trans
      (mul_le_mul_of_nonneg_left (norm_spatialFDerivHolderL_le_mul _ _) hB.le)
    have hh := (W.le_of_opNorm_le hw' (spatialSecondFDerivL u)).trans
      (mul_le_mul_of_nonneg_left (norm_spatialSecondFDerivL_le _) hC.le)
    rw [add_mul,add_mul,mul_assoc A,mul_assoc B]
    exact (pair_bound _ _).trans (add_le_add hu'
      ((pair_bound _ _).trans (add_le_add hv' hh)))
  · intro u x t
    have hs : ContDiff ℝ 2 (slice u t) := u.contDiff_spatialSlice t
    rw [solution_slice,jet,average_fderiv hw (hs.of_le (by decide)),average_fderiv hr
      (hs.fderiv_right (m := 1) (by decide))]
    have h₁' (y) : fderiv ℝ (slice u t) y = spatialFDerivL u (slabMk y t) := u.fderiv_eq _ _
    have h₂' (y) : fderiv ℝ (fderiv ℝ (slice u t)) y =
        spatialSecondFDerivL u (slabMk y t) := u.fderiv_fderiv_eq _ _
    simp only [J,L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      HolderSpace.prodMkL_apply,h₀,h₁,h₂,mean,ray,space_slabMk,slabTime_slabMk,
      valueHolderL_apply,spatialFDerivHolderL_apply,average,slice,
      h₁',h₂']

end ChristoffelMinkowski.Short

