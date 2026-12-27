module

public import ChristoffelMinkowski.ShortHolder
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Removing the radial second derivative

When the initial value vanishes, the parabolic Hölder norm of the
solution is small compared with its Schauder norm on sufficiently short
intervals. Hence the term involving the second derivative of the weight
can be absorbed by a bounded linear change of forcing.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {hT : 0 < T}

abbrev initial (hT : 0 < T) : Icc (0:ℝ) T := ⟨0,le_rfl,hT.le⟩

def ZeroInitial (u : Classical n α hT) : Prop :=
  ∀ x, u (slabMk x (initial hT)) = 0

theorem value_norm (u : Classical n α hT) (hu : ZeroInitial u) :
    ‖valueL u‖ ≤ T * ‖u‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro p
  have hh := norm_apply_slabMk_sub_le u p.val.space (slabTime p) (initial hT)
  have he : |(slabTime p).val - (initial hT).val| = (slabTime p).val := by
    rw [show (initial hT).val = 0 from rfl,sub_zero,abs_of_nonneg (slabTime p).property.1]
  rw [slabMk_space_slabTime,hu,sub_zero,he] at hh
  rw [mul_comm]
  exact hh.trans (mul_le_mul (norm_timeDerivL_le u) (slabTime p).property.2
    (slabTime p).property.1 (norm_nonneg _))

theorem lower_small (n : ℕ) (hα : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {T} {hT : 0 < T}, T ≤ τ → ∀ u : Classical n α hT,
      ZeroInitial u → ‖valueHolderL hα.le u‖ + ‖spatialFDerivHolderL hα.le u‖ ≤ ε * ‖u‖ := by
  obtain ⟨C,hC⟩ := exists_norm_valueHolderL_add_norm_spatialFDerivHolderL_le
    (E := Ambient n) (F := ℝ) hα (half_pos hε)
  have hc : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨ε / 2 / max C 1,by positivity,?_⟩
  intro T hT h u hu
  have ht := (le_div_iff₀' hc).mp h
  have hb : C * ‖valueL u‖ ≤ ε / 2 * ‖u‖ := by
    calc
      _ ≤ max C 1 * (T * ‖u‖) :=
        mul_le_mul (le_max_left _ _) (value_norm _ hu) (norm_nonneg _) hc.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  exact (hC u).trans (by linarith)

theorem invert_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : E →L[ℝ] E) (hM : ‖M‖ ≤ 1/2) :
    ∃ L : E →L[ℝ] E, ‖L‖ ≤ 2 ∧ ∀ x, L x + M (L x) = x := by
  let U := Units.oneSub (-M) (by rw [norm_neg]; linarith)
  let L : E →L[ℝ] E := ↑U⁻¹
  have he (x : E) : L x + M (L x) = x := by
    have hu : U.val = 1 + M := by rw [show U.val = 1 - -M from Units.val_oneSub _ _,sub_neg_eq_add]
    have h := U.mul_inv
    rw [hu] at h
    exact congrArg (fun A : E →L[ℝ] E => A x) h
  refine ⟨L, L.opNorm_le_bound (by norm_num) (fun x => ?_),he⟩
  have ht := norm_le_norm_add_norm_sub x (L x)
  rw [show x - L x = M (L x) from by nth_rw 1 [← he x]; abel] at ht
  linarith [M.le_of_opNorm_le hM (L x)]


abbrev Source (n : ℕ) (α : ℝ≥0) {T : ℝ} (hT : 0 < T) :=
  Round n α T →L[ℝ] Classical n α hT

def slice (u : Classical n α hT) (t : Icc (0:ℝ) T) (x : Ambient n) :=
  u (slabMk x t)

attribute [local semireducible] TauCeti.ParabolicC2HolderSpace

theorem correct_forcing (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) {K : ℝ} (hK : 0 < K) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {T} {hT : 0 < T}, T ≤ τ → ∀ S : Source n α hT,
      ‖S‖ ≤ K → (∀ f, ZeroInitial (S f)) →
      ∃ L : Round n α T →L[ℝ] Round n α T, ‖L‖ ≤ 2 ∧
        ∀ f (x : Directions n) t, L f (slabMk x t) +
          average second (slice (S (L f)) t) x.val = f (slabMk x t) := by
  obtain ⟨B,hB,hJ⟩ := mean_operator ℝ n hα second second_cont
  have hpos : 0 < 1 / 2 / B / K := by positivity
  obtain ⟨τ,hτ,hs⟩ := lower_small n hα₁ hpos
  refine ⟨τ,hτ,?_⟩
  intro T hT ht S hS h₀
  obtain ⟨J,hj,he⟩ := hJ T
  let M := J.comp ((valueHolderL hα₁.le).comp S)
  have hM : ‖M‖ ≤ 1 / 2 := by
    refine M.opNorm_le_bound (by norm_num) (fun f => ?_)
    have hv : ‖valueHolderL hα₁.le (S f)‖ ≤ 1 / 2 / B / K * ‖S f‖ :=
      (le_add_of_nonneg_right (norm_nonneg (spatialFDerivHolderL hα₁.le (S f)))).trans
        (hs ht (S f) (h₀ f))
    have hb : ‖S f‖ ≤ K * ‖f‖ := S.le_of_opNorm_le hS f
    have hc : ‖valueHolderL hα₁.le (S f)‖ ≤ 1 / 2 / B / K * (K * ‖f‖) :=
      hv.trans (mul_le_mul_of_nonneg_left hb hpos.le)
    calc
      _ ≤ B * ‖valueHolderL hα₁.le (S f)‖ := J.le_of_opNorm_le hj _
      _ ≤ B * (1 / 2 / B / K * (K * ‖f‖)) :=
        mul_le_mul_of_nonneg_left hc hB.le
      _ = _ := by field_simp
  obtain ⟨L,hl,hL⟩ := invert_error M hM
  refine ⟨L,hl,fun f x t => ?_⟩
  have ha := congrArg (fun g : Round n α T => g (slabMk x t)) (hL f)
  simpa only [M,ContinuousLinearMap.comp_apply,HolderSpace.add_apply,he,mean,ray,
    space_slabMk,slabTime_slabMk,valueHolderL_apply,average,smul_eq_mul,slice] using! ha

end ChristoffelMinkowski.Short

