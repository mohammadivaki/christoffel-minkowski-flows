/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in Vendor/PaperLib/LICENSE.
Authors: The PaperLib contributors
Adapted here from PaperLib.Analysis.PDE.EvansKrylov.SchauderStep.
The changes separate the linear estimate from differentiation of
the equation and allow a time-dependent Hölder multiplier.
-/
module

public import PaperLib.Analysis.PDE.EvansKrylov.SchauderStep
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep
import PaperLib.Analysis.ParabolicCauchyRegularity.InteriorSmoothing.Smoothing
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.PDE.Parabolic.Holder.Operator

/-!
# Linear interior Schauder estimate on a smaller space-time cylinder

The coefficients and right hand side may depend on the solution.
We use only their Hölder bounds. In particular no derivative of
the multiplier enters this estimate.
-/

public section
noncomputable section

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal BoundedContinuousFunction
open PaperLib.Analysis.PDE.EvansKrylov

namespace ChristoffelMinkowski.SpatialSchauder

open ParabolicC2HolderSpace

variable {n : ℕ}

private lemma extend_coeff {W : Set (Rn n)}
    {η : Rn n → ℝ} {α : ℝ≥0} {lam₀ Lam₀ C_A : ℝ}
    (hlam₀ : 0 < lam₀) (hlam_le : lam₀ ≤ Lam₀)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hCA0 : 0 ≤ C_A) (hη : ContDiff ℝ ∞ η)
    (hη_ran : Set.range η ⊆ Icc 0 1) (hη_cpt : HasCompactSupport η) (hη_ts : tsupport η ⊆ W) :
    ∃ K_coeff ≥ 0, ∀ (a T : ℝ) (A : Rn n × ℝ → Mat n),
      (∀ z ∈ closure W ×ˢ Icc a T, IsUniformlyParabolicMatrix lam₀ Lam₀ (A z)) →
      (∀ i j : Fin n, HasParHolder (α : ℝ) C_A (closure W ×ˢ Icc a T)
        (fun z ↦ A z i j)) →
      ∃ a_ext : Fin n → Fin n → HolderSpace α (SlabE n a T) ℝ,
        (∀ i j p, a_ext i j p = η (slabSpace p) * A (slabSpace p, slabTimeVal p) i j +
          (1 - η (slabSpace p)) * (lam₀ * (1 : Mat n) i j)) ∧
        (∀ i j, ‖a_ext i j‖ ≤ K_coeff) ∧ IsUniformlyParabolic a_ext lam₀ Lam₀ := by
  obtain ⟨C_η1, hCη10, hη1⟩ := exists_cutoff_mul_holderSpace hα0 hα1 hη hη_cpt hη_ts
  obtain ⟨C_η2, hCη20, hη2⟩ := exists_spatial_cutoff_holderSpace hα0 hα1 hη hη_cpt
  refine ⟨C_η1 * C_A + |lam₀| * (1 + C_η2), by positivity, fun a T A hparab hA_par ↦ ?_⟩
  obtain ⟨h_η, hh_η, hh_η_bd⟩ := hη2 a T
  choose h_ηA hh_ηA hh_ηA_bd using fun i j : Fin n ↦ hη1 hCA0 (hA_par i j)
  let a_ext : Fin n → Fin n → HolderSpace α (SlabE n a T) ℝ := fun i j ↦
    h_ηA i j + (lam₀ * (1 : Mat n) i j) • (HolderSpace.const 1 - h_η)
  have ha_val : ∀ i j p, a_ext i j p = η (slabSpace p) *
      A (slabSpace p, slabTimeVal p) i j +
      (1 - η (slabSpace p)) * (lam₀ * (1 : Mat n) i j) := fun i j p ↦ by
    simp [a_ext, hh_ηA, hh_η, HolderSpace.const_apply]; ring
  refine ⟨a_ext, ha_val, fun i j ↦ ?_, ?_⟩
  · have h2 : |lam₀ * (1 : Mat n) i j| ≤ |lam₀| := by
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have h3 : ‖HolderSpace.const (α := α) (X := SlabE n a T) (1 : ℝ) - h_η‖ ≤ 1 + C_η2 :=
      (norm_sub_le _ _).trans
        (add_le_add ((HolderSpace.norm_const_le (1 : ℝ)).trans (by simp)) hh_η_bd)
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (hh_ηA_bd i j) (mul_le_mul h2 h3 (norm_nonneg _) (abs_nonneg _)))
  · rw [isUniformlyParabolic_iff]; refine ⟨hlam₀, fun p ξ ↦ ?_⟩
    have hid_sum : ∑ i : Fin n, ∑ j : Fin n, (lam₀ * (1 : Mat n) i j) * ξ i * ξ j =
        lam₀ * ‖ξ‖ ^ 2 := by
      rw [show ‖ξ‖ ^ 2 = ∑ i : Fin n, ξ i ^ 2 by
        simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq ξ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [Matrix.one_apply, mul_ite, Finset.sum_ite_eq, sq]; ring
    have hql : lam₀ * ‖ξ‖ ^ 2 ≤ Lam₀ * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hlam_le (sq_nonneg _)
    rw [show (Matrix.of fun i j ↦ a_ext i j p).toQuadraticForm' ξ =
      ∑ i : Fin n, ∑ j : Fin n, a_ext i j p * ξ i * ξ j by
        simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
          mul_left_comm, mul_comm]]
    by_cases hxW : slabSpace p ∈ W
    · have hp_mat := (isUniformlyParabolicMatrix_iff.mp
        (hparab (slabSpace p,slabTimeVal p) ⟨subset_closure hxW, slabTimeVal_mem p⟩)).2.2.2 ξ
      have hsum_split : ∑ i : Fin n, ∑ j : Fin n, a_ext i j p * ξ i * ξ j =
          η (slabSpace p) * (∑ i : Fin n, ∑ j : Fin n,
            A (slabSpace p, slabTimeVal p) i j * ξ i * ξ j) +
          (1 - η (slabSpace p)) * (lam₀ * ‖ξ‖ ^ 2) := by
        rw [← hid_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ha_val]; ring
      have hη_mem := hη_ran (Set.mem_range_self (slabSpace p))
      rw [hsum_split]; constructor <;> nlinarith [hη_mem.1, hη_mem.2, hp_mat.1, hp_mat.2, hql]
    · have hη0 : η (slabSpace p) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxW (hη_ts h)
      rw [show ∑ i : Fin n, ∑ j : Fin n, a_ext i j p * ξ i * ξ j = lam₀ * ‖ξ‖ ^ 2 by
        rw [← hid_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [ha_val, hη0]; ring]
      exact ⟨le_rfl, hql⟩

/-- Linear Schauder estimate for a differentiated equation. -/
theorem linear_step {U W W' : Set (EuclideanSpace ℝ (Fin n))}
    {lam₀ Lam₀ β τ C_k C_A C_R : ℝ}
    (hW : IsOpen W) (hW_cpt : IsCompact (closure W)) (hW_sub : closure W ⊆ U)
    (hW'_sub : closure W' ⊆ W) (hlam₀ : 0 < lam₀) (hlam_le : lam₀ ≤ Lam₀)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hCk : 0 ≤ C_k) (hCA0 : 0 ≤ C_A) (hCR0 : 0 ≤ C_R) :
    ∃ B ≥ 0, ∀ (t₀ T a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
      (A : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ)
      (R : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (l : List (ParDir n)),
      t₀ < a → a + τ < T →
      (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ z ∈ closure W ×ˢ Icc a T, IsUniformlyParabolicMatrix lam₀ Lam₀ (A z)) →
      (∀ i j, HasParHolder β C_A (closure W ×ˢ Icc a T) (fun z ↦ A z i j)) →
      HasParHolder β C_R (closure W ×ˢ Icc a T) R →
      (∀ z ∈ U ×ˢ Ioc t₀ T, parDeriv (Sum.inr () :: l) (uncurry u) z =
          (∑ i : Fin n, ∑ j : Fin n, A z i j *
            parDeriv (Sum.inl i :: Sum.inl j :: l) (uncurry u) z) + R z) →
      HasParHolder β C_k (closure W ×ˢ Icc a T) (parDeriv l (uncurry u)) →
      (∀ i, HasParHolder β C_k (closure W ×ˢ Icc a T)
        (parDeriv (Sum.inl i :: l) (uncurry u))) →
      HasParHolder β B (closure W' ×ˢ Icc (a + τ) T) (parDeriv (Sum.inr () :: l) (uncurry u)) ∧
      ∀ i j : Fin n, HasParHolder β B (closure W' ×ˢ Icc (a + τ) T)
        (parDeriv (Sum.inl i :: Sum.inl j :: l) (uncurry u)) := by
  let α : ℝ≥0 := ⟨β, hβ0.le⟩; have hα0 : 0 < α := hβ0; have hα1 : α < 1 := hβ1
  obtain ⟨χ, hχ, hχ_ran, hχ_one, hχ_cpt, hχ_ts⟩ := (hW_cpt.of_isClosed_subset isClosed_closure
    (hW'_sub.trans subset_closure)).exists_contDiff_cutoff hW hW'_sub
  obtain ⟨η, hη, hη_ran, hη_one, hη_cpt, hη_ts⟩ := hχ_cpt.exists_contDiff_cutoff hW hχ_ts
  obtain ⟨K_coeff, hKc0, hcoeff⟩ := extend_coeff hlam₀ hlam_le
    hα0 hα1.le hCA0 hη hη_ran hη_cpt hη_ts
  obtain ⟨C_χ0, hCχ0, hχ0⟩ := exists_cutoff_mul_holderSpace hα0 hα1.le hχ hχ_cpt hχ_ts
  choose C_χ1_i hCχ10_i hχ1_i using fun i : Fin n ↦
    exists_cutoff_mul_holderSpace hα0 hα1.le (spDeriv1_contDiff hχ i)
      (spDeriv1_hasCompactSupport hχ_cpt i) ((spDeriv1_tsupport i).trans hχ_ts)
  choose C_χ2_ij hCχ20_ij hχ2_ij using fun i j : Fin n ↦
    exists_cutoff_mul_holderSpace hα0 hα1.le (spDeriv1_contDiff (spDeriv1_contDiff hχ j) i)
      (spDeriv1_hasCompactSupport (spDeriv1_hasCompactSupport hχ_cpt j) i)
      (((spDeriv1_tsupport i).trans (spDeriv1_tsupport j)).trans hχ_ts)
  obtain ⟨C_sch, hCsch0, hsch⟩ :=
    exists_norm_restrictL_le_euclideanParabolicOperatorL_add_rpow_mul_norm_valueL
      (ι := Fin n) hα0 hα1 (Lam := Lam₀) hlam₀ hKc0
  let C_rhs : ℝ := C_χ0 * C_R + ∑ i : Fin n, ∑ j : Fin n,
    (C_χ2_ij i j * (2 * C_A * C_k) + C_χ1_i i * (2 * C_A * C_k) + C_χ1_i j * (2 * C_A * C_k))
  let B : ℝ := C_sch * (C_rhs + τ ^ (-((2 + β) / (1 - β))) * C_k)
  have hCrhs0 : 0 ≤ C_rhs := add_nonneg (mul_nonneg hCχ0 hCR0) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ by
      have := hCχ20_ij i j; have := hCχ10_i i; have := hCχ10_i j; positivity)
  refine ⟨B, by positivity, fun t₀ T a u A R l ht₀a haτT hu_sm hp hA_par hR hu_pde hbd hx' ↦ ?_⟩
  have haT : a < T := by linarith
  have hIcc : Icc a T ⊆ Ioc t₀ T := fun t ht ↦ ⟨ht₀a.trans_le ht.1, ht.2⟩
  have hS_sub : closure W ×ˢ Icc a T ⊆ U ×ˢ Ioc t₀ T := prod_mono hW_sub hIcc
  obtain ⟨a_ext, ha_ext_val, ha_ext_norm, ha_parab⟩ := hcoeff a T A hp hA_par
  obtain ⟨v, hv_val, hv_hess, hv_t⟩ := liftCutoffToParabolicC2 (α := α) hα0 hα1.le hW_cpt hW_sub
    hχ hχ_cpt hχ_ts haT hIcc fun z hz ↦ parDeriv_contDiffAt (hu_sm z hz)
  obtain ⟨h_χR, hh_χR, hh_χR_bd⟩ := hχ0 hCR0 hR
  choose h_t2 hh_t2 hh_t2_bd using fun i j : Fin n ↦
    hχ2_ij i j (by positivity) ((hA_par i j).mul hCA0 hCk hbd)
  choose h_t1a hh_t1a hh_t1a_bd using fun i j : Fin n ↦
    hχ1_i i (by positivity) ((hA_par i j).mul hCA0 hCk
      (hx' j))
  choose h_t1b hh_t1b hh_t1b_bd using fun i j : Fin n ↦
    hχ1_i j (by positivity) ((hA_par i j).mul hCA0 hCk
      (hx' i))
  have hop_eq : euclideanParabolicOperatorL hα1.le a_ext 0 0 v =
      h_χR - ∑ i : Fin n, ∑ j : Fin n, (h_t2 i j + h_t1a i j + h_t1b i j) := by
    ext p; rw [euclideanParabolicOperatorL_apply]
    simp only [Pi.zero_apply, HolderSpace.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      HolderSpace.sub_apply, HolderSpace.sum_apply, HolderSpace.add_apply, hv_t, hv_hess, hh_χR,
      hh_t2, hh_t1a, hh_t1b]
    by_cases hxp : slabSpace p ∈ tsupport χ
    · have hz : (slabSpace p, slabTimeVal p) ∈ U ×ˢ Ioc t₀ T :=
        hS_sub ⟨subset_closure (hχ_ts hxp), slabTimeVal_mem p⟩
      have ha_p : ∀ i j, a_ext i j p = A (slabSpace p,slabTimeVal p) i j := fun i j ↦ by
        rw [ha_ext_val, show η (slabSpace p) = 1 from interior_subset (hη_one hxp)]; ring
      have hpde := hu_pde _ hz
      simp_rw [ha_p]
      let z := (slabSpace p, slabTimeVal p)
      change χ (slabSpace p) * parDeriv (Sum.inr () :: l) (uncurry u) z -
        ∑ i, ∑ j, A z i j * (spDeriv2 χ i j (slabSpace p) * parDeriv l (uncurry u) z +
          spDeriv1 χ i (slabSpace p) * parDeriv (Sum.inl j :: l) (uncurry u) z +
          spDeriv1 χ j (slabSpace p) * parDeriv (Sum.inl i :: l) (uncurry u) z +
          χ (slabSpace p) * parDeriv (Sum.inl i :: Sum.inl j :: l) (uncurry u) z) = _
      rw [hpde, mul_add, Finset.mul_sum]
      have hterm : ∀ i j, A z i j * (spDeriv2 χ i j (slabSpace p) * parDeriv l (uncurry u) z +
          spDeriv1 χ i (slabSpace p) * parDeriv (Sum.inl j :: l) (uncurry u) z +
          spDeriv1 χ j (slabSpace p) * parDeriv (Sum.inl i :: l) (uncurry u) z +
          χ (slabSpace p) * parDeriv (Sum.inl i :: Sum.inl j :: l) (uncurry u) z) =
          (spDeriv1 (spDeriv1 χ j) i (slabSpace p) * (A z i j * parDeriv l (uncurry u) z) +
           spDeriv1 χ i (slabSpace p) * (A z i j * parDeriv (Sum.inl j :: l) (uncurry u) z) +
           spDeriv1 χ j (slabSpace p) * (A z i j * parDeriv (Sum.inl i :: l) (uncurry u) z)) +
          χ (slabSpace p) * (A z i j * parDeriv (Sum.inl i :: Sum.inl j :: l) (uncurry u) z) :=
        fun i j ↦ by simp only [spDeriv2]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]; ring
    · have hz0 := spDeriv_eq_zero_of_notMem hxp
      have h3 : ∀ i j, spDeriv1 (spDeriv1 χ j) i (slabSpace p) = 0 := hz0.2.2
      simp [spDeriv2, hz0.1, hz0.2.1, h3]
  have hop_norm : ‖euclideanParabolicOperatorL hα1.le a_ext 0 0 v‖ ≤ C_rhs := by
    rw [hop_eq]
    exact ((norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))))).trans
      (add_le_add hh_χR_bd (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        add_le_add (add_le_add (hh_t2_bd i j) (hh_t1a_bd i j)) (hh_t1b_bd i j)))
  have hval_norm : ‖valueL v‖ ≤ C_k := by
    rw [BoundedContinuousFunction.norm_le hCk]; intro p; rw [hv_val, Real.norm_eq_abs, abs_mul]
    by_cases hxW : slabSpace p ∈ W
    · have hχ_mem := hχ_ran (Set.mem_range_self (slabSpace p))
      have hχ1 : |χ (slabSpace p)| ≤ 1 := abs_le.mpr ⟨by linarith [hχ_mem.1], hχ_mem.2⟩
      have hw_bd := hbd.1 (slabSpace p, slabTimeVal p)
        ⟨subset_closure hxW, slabTimeVal_mem p⟩
      nlinarith [abs_nonneg (parDeriv l (uncurry u) (slabSpace p, slabTimeVal p))]
    · simp [(spDeriv_eq_zero_of_notMem fun h ↦ hxW (hχ_ts h)).1, hCk]
  let w_r := restrictL (le_add_of_nonneg_right hτ0.le) le_rfl haτT v
  have hsch_v := hsch hτ0 hτ1 haτT (ht := haT) a_ext 0 0 ha_parab ha_ext_norm
    (fun _ ↦ by simpa using hKc0) (by simpa using hKc0) v
  rw [norm_eq] at hsch_v
  have hB_rhs : C_sch * (‖euclideanParabolicOperatorL hα1.le a_ext 0 0 v‖ +
      τ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) * ‖valueL v‖) ≤ B :=
    mul_le_mul_of_nonneg_left (add_le_add hop_norm
      (mul_le_mul_of_nonneg_left hval_norm (Real.rpow_nonneg hτ0.le _))) hCsch0.le
  have hsum_le := hsch_v.trans hB_rhs
  have ht_le : ‖timeDerivL w_r‖ ≤ B :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_left (add_nonneg (norm_nonneg (valueL w_r))
        (norm_nonneg (spatialFDerivL w_r)))).trans hsum_le)
  have hxx_le : ‖spatialSecondFDerivL w_r‖ ≤ B :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_left (add_nonneg (norm_nonneg (valueL w_r))
        (norm_nonneg (spatialFDerivL w_r)))).trans hsum_le)
  refine ⟨hasParHolder_of_holderSpace_post (L := ContinuousLinearMap.id ℝ ℝ)
      ContinuousLinearMap.norm_id_le ht_le fun x t hx ↦ ?_,
    fun i j ↦ hasParHolder_of_holderSpace_post
      (L := (ContinuousLinearMap.apply ℝ ℝ (eVec j)).comp (ContinuousLinearMap.apply ℝ _ (eVec i)))
      ?_ hxx_le fun x t hx ↦ ?_⟩
  · dsimp only [w_r]
    rw [ContinuousLinearMap.id_apply, timeDerivL_restrictL, hv_t,
      ParabolicSpaceTime.inclusion_slabMk, slabSpace_slabMk, slabTimeVal_slabMk,
      show χ x = 1 from interior_subset (hχ_one hx)]; simp [parDeriv]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H ↦ ?_
    have hei : ‖eVec i‖ = 1 := by simp [eVec, PiLp.norm_single]
    have hej : ‖eVec j‖ = 1 := by simp [eVec, PiLp.norm_single]
    exact ((H _).le_opNorm _).trans (by
      rw [hej, mul_one]; exact (H.le_opNorm _).trans (by rw [hei]; ring_nf; rfl))
  · dsimp only [w_r]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.apply_apply, spatialSecondFDerivL_restrictL, hv_hess,
      ParabolicSpaceTime.inclusion_slabMk, slabSpace_slabMk, slabTimeVal_slabMk,
      show χ x = 1 from interior_subset (hχ_one hx)]
    have hz1 := spDeriv_eq_zero_of_const_one (hχ_one hx); simp [hz1.1, hz1.2, parDeriv]

end ChristoffelMinkowski.SpatialSchauder
