module

public import ChristoffelMinkowski.ZhangTraceKernel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite dimensionality of the averaging polynomials

Expanding the scalar product in an orthonormal basis places all the
kernels of a fixed degree in the span of finitely many monomials.
We integrate inside the span of the kernels themselves. This keeps
the averaged function in that span and avoids differentiating any
integral with respect to the spatial variable.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Submodule
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Zhang.Trace

open Spherical
variable {n : ℕ} {p : Directions n → ℝ}

def polynomial (i : ℕ) (y : Directions n) : C(Directions n,ℝ) :=
  ⟨fun u => kernel i u y,(continuous_subtypeVal.inner continuous_const).pow _⟩

def space (n i : ℕ) : Submodule ℝ C(Directions n,ℝ) :=
  span ℝ (range (polynomial (n := n) i))

private def monomial (i : ℕ) (σ : Fin (2*i) → Fin (n+1)) : C(Directions n,ℝ) :=
  ⟨fun u => ∏ j, ⟪u.val,EuclideanSpace.basisFun (Fin (n+1)) ℝ (σ j)⟫,
    continuous_finsetProd _ fun _ _ => continuous_subtypeVal.inner continuous_const⟩

private theorem expansion (i : ℕ) (y : Directions n) :
    polynomial i y =
      ∑ σ : Fin (2*i) → Fin (n+1),
        (∏ j, ⟪EuclideanSpace.basisFun (Fin (n+1)) ℝ (σ j),y.val⟫) • monomial i σ := by
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  ext u
  simp only [sum_apply,smul_apply,smul_eq_mul]
  change ⟪u.val,y.val⟫ ^ (2*i) = ∑ σ : Fin (2*i) → Fin (n+1),
    (∏ j, ⟪e (σ j),y.val⟫) * ∏ j, ⟪u.val,e (σ j)⟫
  rw [← e.sum_inner_mul_inner u.val y.val]
  have h := Fintype.prod_sum (κ := fun _ : Fin (2*i) => Fin (n+1))
    (fun _ j => ⟪u.val,e j⟫ * ⟪e j,y.val⟫)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem finite_space (n i : ℕ) : FiniteDimensional ℝ (space n i) := by
  let S := range (monomial (n := n) i)
  have h : space n i ≤ span ℝ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    rw [expansion i y]
    exact (span ℝ S).sum_mem fun σ _ => (span ℝ S).smul_mem _ (subset_span (mem_range_self σ))
  have : FiniteDimensional ℝ (span ℝ S) :=
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem average_mem (hc : Continuous p) (i : ℕ) :
    ∃ F ∈ space n i, ∀ u, F u = average i p u := by
  have : FiniteDimensional ℝ (space n i) := finite_space n i
  have : CompleteSpace (space n i) := FiniteDimensional.completeSpace ℝ _
  let g : Directions n → space n i := fun y =>
    ⟨p y • polynomial i y,(space n i).smul_mem _ (subset_span (mem_range_self y))⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hc.comp continuous_fst).mul
      (((continuous_subtypeVal.comp continuous_snd).inner
        (continuous_subtypeVal.comp continuous_fst)).pow (2*i))
  have hi : Integrable g (area n) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let G := ∫ y, g y ∂area n
  obtain ⟨u₀⟩ := directions_nonempty n
  refine ⟨(mass i u₀)⁻¹ • G.val,(space n i).smul_mem _ G.prop,fun u => ?_⟩
  let L : (space n i) →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ (M := ℝ) u).comp (space n i).subtypeL
  change (mass i u₀)⁻¹ * L (∫ y, g y ∂area n) = _
  have hL : (∫ y, L (g y) ∂area n) = L (∫ y, g y ∂area n) :=
    ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := ↥(space n i)) (Fₗ := ℝ) L hi
  rw [← hL,average,mass_eq i u₀ u,div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => mul_comm (p y) (kernel i u y)

end ChristoffelMinkowski.Zhang.Trace
