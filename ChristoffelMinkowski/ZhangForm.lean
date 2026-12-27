module

public import ChristoffelMinkowski.ZhangBound

/-!
# The second derivative as a bilinear form
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

open ContinuousLinearMap

theorem coordinates_injective (n : ℕ) : Function.Injective (coordinates n) := by
  intro B L h
  have he (i j : Fin (n+1)) :
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    congrArg (fun A : Mat n => A i j) h
  ext v w
  rw [← (EuclideanSpace.basisFun _ ℝ).sum_repr' v,← (EuclideanSpace.basisFun _ ℝ).sum_repr' w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,EuclideanSpace.basisFun_apply,he]

abbrev Operator (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

theorem leftInverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] F) (ht : Function.Injective T) :
    ∃ L : F →L[ℝ] E, ∀ b, L (T b) = b := by
  have ht' : LinearMap.ker T.toLinearMap = ⊥ := by rw [LinearMap.ker_eq_bot]; exact ht
  obtain ⟨L,hL⟩ := T.toLinearMap.exists_leftInverse_of_injective ht'
  exact ⟨L.toContinuousLinearMap,fun b => DFunLike.congr_fun hL b⟩

theorem inverse_exists (n : ℕ) :
    ∃ T : Operator (Mat n) (Form n), ∀ b, T (coordinates n b) = b :=
  leftInverse (E := Form n) (F := Mat n) (coordinates n) (coordinates_injective n)

def recover (n : ℕ) : Operator (Mat n) (Form n) := Classical.choose (inverse_exists n)

theorem recover_hess (f : Ambient n → ℝ) (x : Ambient n) :
    recover n (hessianMatrix f x) = fderiv ℝ (fderiv ℝ f) x := by
  rw [← coordinates_hess]
  exact Classical.choose_spec (inverse_exists n) _

theorem Bound.second (hf : Bound α C f) :
    Control α (‖recover n‖ * C) (fun u : Directions n => fderiv ℝ (fderiv ℝ f) u.val) := by
  have h := hf.hessian.compLinear (recover n)
  simpa only [Function.comp_def,recover_hess] using h

/-- Uniform positivity for a small perturbation in the C² norm. -/
theorem Positive.perturb (hp : Positive f) (hf : Regular f) :
    ∃ ε > 0, ∀ {g : Ambient n → ℝ} {β : ℝ}, Bound β ε g → Positive (f+g) := by
  obtain ⟨a,ha,hv,ht⟩ := hp.margin hf
  let L := max 1 ‖recover n‖
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  let ε := a/2/L
  have he : 0 < ε := div_pos (half_pos ha) hL
  have h₂ : ε ≤ a/2 := div_le_self (half_pos ha).le (le_max_left _ _)
  refine ⟨ε,he,?_⟩
  intro g β hg
  constructor
  · intro u
    rw [Pi.add_apply]
    have h := hg.value u
    rw [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1,hv u]
  intro u v ho
  have h₃ : ‖recover n‖ * ε ≤ a/2 :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) he.le).trans_eq (mul_div_cancel₀ _ hL.ne')
  have hh := le_of_opNorm_le _ (le_of_opNorm_le _ ((hg.second.bound u).trans h₃) v.val) v.val
  rw [norm_eq_of_mem_sphere v,mul_one,mul_one,Real.norm_eq_abs] at hh
  rw [second_add hf hg.toRegular]
  change 0 < fderiv ℝ (fderiv ℝ f) u.val v.val v.val + fderiv ℝ (fderiv ℝ g) u.val v.val v.val
  linarith [(abs_le.mp hh).1,ht u v ho]

end ChristoffelMinkowski.Zhang
