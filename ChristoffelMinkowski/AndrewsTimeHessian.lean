module

public import ChristoffelMinkowski.AndrewsTimeGradient

/-!
# Lemma 6.2(iii) for a short time difference

Subtract the spatial first-order expansions of the two gradients.
Part (ii) controls the time increments of both gradients, and the
spatial Hölder estimate controls the remainders.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.AndrewsTime
open Spherical


variable {n : ℕ} {u : Directions n} {v : Ambient n}
    {α B C d M K : ℝ} {f g : Ambient n → ℝ}

theorem comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b x y p q : E} (hd : 0 < d) (h₁ : ‖x - a - d • p‖ ≤ K * d)
    (h₂ : ‖y - b - d • q‖ ≤ K * d) (h₃ : ‖x - y‖ ≤ M * d) (h₄ : ‖a - b‖ ≤ M * d) :
    ‖p - q‖ ≤ 2 * K + 2 * M := by
  have he : d • (p - q) =
      (y - b - d • q - (x - a - d • p)) + (x - y - (a - b)) := by
    rw [smul_sub]
    abel
  apply le_of_mul_le_mul_left _ hd
  rw [← Real.norm_of_nonneg hd.le,← norm_smul,he,Real.norm_of_nonneg hd.le]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₂ h₁))
    ((norm_sub_le _ _).trans (add_le_add h₃ h₄))).trans_eq ?_)
  ring

theorem hessian_component (hf : Control f α B C) (hg : Control g α B C)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : d ∈ Ioc (0:ℝ) 1)
    (h : ∀ y : Directions n, ‖fderiv ℝ f y.val - fderiv ℝ g y.val‖ ≤ M * d ^ α * d)
    (hv : ‖v‖ = 1) (ho : 0 ≤ ⟪u.val,v⟫) :
    ‖(fderiv ℝ (fderiv ℝ f) u.val - fderiv ℝ (fderiv ℝ g) u.val) v‖ ≤
      (2 * (2 * C + 2 * B) + 2 * M) * d ^ α := by
  have h₁ := hf.gradient_error hα hB hC (Ioc_subset_Icc_self hd)
    (right_mem_Icc.mpr hd.1.le) hv ho
  have h₂ := hg.gradient_error hα hB hC (Ioc_subset_Icc_self hd)
    (right_mem_Icc.mpr hd.1.le) hv ho
  have h₃ := gradient_outside hf.rays hg.rays h (outward (mul_nonneg hd.1.le ho))
  exact (comparison hd.1 h₁ h₂ h₃ (h u)).trans_eq (by ring)

theorem hessian_sphere (hf : Control f α B C) (hg : Control g α B C)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : d ∈ Ioc (0:ℝ) 1)
    (hM : 0 ≤ M)
    (h : ∀ y : Directions n, ‖fderiv ℝ f y.val - fderiv ℝ g y.val‖ ≤ M * d ^ α * d)
    (u : Directions n) :
    ‖fderiv ℝ (fderiv ℝ f) u.val - fderiv ℝ (fderiv ℝ g) u.val‖ ≤
      (2 * (2 * C + 2 * B) + 2 * M) * d ^ α := by
  have hd' := hd.1
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  rcases le_total 0 ⟪u.val,v⟫ with h₀ | h₀
  · exact hessian_component hf hg hα hB hC hd h hv h₀
  · have hh := hessian_component hf hg hα hB hC hd h ((norm_neg v).trans hv)
      (u := u) (by rwa [inner_neg_right,neg_nonneg])
    rwa [map_neg,norm_neg] at hh

end ChristoffelMinkowski.Continuation.Radial.AndrewsTime
