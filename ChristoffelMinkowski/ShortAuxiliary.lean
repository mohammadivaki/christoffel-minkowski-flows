module

public import ChristoffelMinkowski.ShortCauchy

/-!
# Solving the annular equation with zero initial data

We prescribe the extended forcing in the Euclidean Cauchy problem and
apply the radial correction on the sphere.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace

variable {α : ℝ≥0} {l M : ℝ}

attribute [local semireducible] TauCeti.ParabolicC2HolderSpace

theorem annulus_solver (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) (hl : 0 < l) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T} (hT : 0 < T), T ≤ 1 → ∀ A : Directions n → Array n,
      ∀ a : Principal n α T, ∀ b : Drift n α T, ∀ c : Euclidean n α T,
      Extended A l M a b c → ∃ S : Source n α hT, ‖S‖ ≤ K ∧
        ∀ f, ZeroInitial (S f) ∧ AnnulusPDE A (S f) f := by
  obtain ⟨B,hB,hE⟩ := extension_operator n hα hα₁.le
  obtain ⟨C,hC,hU⟩ := exists_norm_euclideanCauchyDataCLE_symm_le_of_norm_le
    (ι := Ind n) hα hα₁ hl hM zero_le_one
  refine ⟨C * B,mul_pos hC hB,?_⟩
  intro T hT ht A a b c he
  obtain ⟨L,hL,hf⟩ := hE T
  have hc := (hU hT (by rwa [sub_zero]) a b c he.lower he.a_bound he.b_bound he.c_bound).1
  let U := euclideanCauchyDataCLE hT hα hα₁ a b c hl he.lower
  let S : Source n α hT := U.symm.toContinuousLinearMap.comp (L.prod 0)
  have hS (f) : U.symm (L f,0) = S f := rfl
  refine ⟨S, S.opNorm_le_bound (mul_pos hC hB).le ?_,fun f => ?_⟩
  · intro f
    rw [← hS,mul_assoc]
    refine (hc (L f) 0).trans ?_
    rw [norm_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (L.le_of_opNorm_le hL _) hC.le
  · obtain ⟨hp,hz⟩ := (euclideanCauchyDataCLE_symm_eq_iff hT hα hα₁ a b c hl he.lower
      (L f) 0 (S f)).mp (hS f)
    constructor
    · intro x
      rw [← spatialTraceL_apply,hz]
      simp
    · intro x t r hr
      rw [← he.equation hα₁.le (S f) x t hr,hp,hf]
      simpa only [ray,space_slabMk,slabTime_slabMk] using!
        extension_ray f (slabMk x t) hr.1

theorem sphere_solver_extended (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) (hl : 0 < l) (hM : 0 ≤ M) :
    ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧ ∀ {T} (hT : 0 < T), T ≤ τ → ∀ A : Directions n → Array n,
      ∀ a : Principal n α T, ∀ b : Drift n α T, ∀ c : Euclidean n α T,
      Extended A l M a b c → ∃ S : Source n α hT, ‖S‖ ≤ K ∧
        ∀ f, ZeroInitial (S f) ∧ SpherePDE A (S f) f := by
  obtain ⟨K,hK,hs⟩ := annulus_solver n hα hα₁ hl hM
  obtain ⟨τ,hτ,hp⟩ := project_solver n hα hα₁ hK
  refine ⟨min 1 τ,2 * K,lt_min zero_lt_one hτ,by positivity,?_⟩
  intro T hT ht A a b c h
  obtain ⟨S,hS,he⟩ := hs hT (ht.trans (min_le_left _ _)) A a b c h
  exact hp (ht.trans (min_le_right _ _)) A S hS he

end ChristoffelMinkowski.Short

