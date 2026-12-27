module

public import ChristoffelMinkowski.UniformHomotopyCenter
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith

/-!
# Integral formula for the Steiner point

Rotational invariance and the trace of the Gram operator determine
the coefficient in the first spherical harmonic projection.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Submodule
open scoped RealInnerProductSpace

namespace ChristoffelMinkowski.Spherical

variable {n : ℕ}

private theorem gram_pair (x y : Ambient n) :
    ⟪y,GuanMa.gram n x⟫ = ∫ u : Directions n, ⟪x,u.val⟫ * ⟪y,u.val⟫ ∂area n := by
  have hi : Integrable (fun u : Directions n => ⟪x,u.val⟫ • u.val) (area n) :=
    ((continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).smul
      continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ⟪y,∫ u : Directions n, ⟪x,u.val⟫ • u.val ∂area n⟫ = _
  rw [← integral_inner (𝕜 := ℝ) hi y]
  simp only [real_inner_smul_right]

private theorem gram_unit (x : Ambient n) (hx : ‖x‖ = 1) :
    ((n : ℝ) + 1) * ⟪x,GuanMa.gram n x⟫ = (area n).real univ := by
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have he (i) : (∫ u : Directions n, ⟪e i,u.val⟫ ^ 2 ∂area n) = ⟪x,GuanMa.gram n x⟫ := by
    let R := (ℝ ∙ (x - e i))ᗮ.reflection
    have hr : R x = e i := reflection_sub (hx.trans (e.norm_eq_one i).symm)
    rw [← (Newton.sphereIso_preserving R).integral_comp (Newton.sphereIso R).measurableEmbedding
      (fun u => ⟪e i,u.val⟫ ^ 2), gram_pair]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    change ⟪e i,R u.val⟫ ^ 2 = _
    rw [← hr,R.inner_map_map,sq]
  have hi (i) : Integrable (fun u : Directions n => ⟪e i,u.val⟫ ^ 2) (area n) :=
    ((continuous_const.inner continuous_subtypeVal).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_finsetSum (μ := area n) Finset.univ (fun i _ => hi i)
  simpa only [e.sum_sq_inner_right, norm_eq_of_mem_sphere, one_pow, integral_const, smul_eq_mul,
    mul_one, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] using h.symm

private theorem gram_diagonal (x : Ambient n) :
    ((n : ℝ) + 1) * ⟪x,GuanMa.gram n x⟫ = (area n).real univ * ⟪x,x⟫ := by
  by_cases hx : x = 0
  · simp [hx]
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hx]
  have he : ‖x‖ • u = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  calc
    _ = ‖x‖ ^ 2 * (((n : ℝ) + 1) * ⟪u,GuanMa.gram n u⟫) := by
      conv_lhs => rw [← he,map_smul,real_inner_smul_left,real_inner_smul_right]
      ring
    _ = _ := by rw [gram_unit u hu,real_inner_self_eq_norm_sq,mul_comm]

theorem gram_formula (x : Ambient n) :
    ((n : ℝ) + 1) • GuanMa.gram n x = (area n).real univ • x := by
  apply ext_inner_left ℝ
  intro y
  have hs : ⟪x,GuanMa.gram n y⟫ = ⟪y,GuanMa.gram n x⟫ := by
    rw [gram_pair,gram_pair]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => mul_comm _ _)
  have h := gram_diagonal (x+y)
  simp only [map_add,inner_add_left,inner_add_right,hs,real_inner_comm x y] at h
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm x y]
  linarith only [h,gram_diagonal x,gram_diagonal y]

/-- For the unnormalized spherical area in the paper the coefficient
of the vector integral is (n+1)/|Sⁿ|. -/
theorem steinerPoint_eq (s : Directions n → ℝ) :
    steinerPoint s = (((n : ℝ) + 1) / (area n).real univ) • (∫ u, s u • u.val ∂area n) := by
  have : Nonempty (Directions n) := directions_nonempty n
  have hA : 0 < (area n).real univ := measureReal_univ_pos
  let L := LinearEquiv.ofBijective (GuanMa.gram n) (GuanMa.gram_bijective n)
  have hL : GuanMa.gram n (steinerPoint s) = ∫ u, s u • u.val ∂area n :=
    L.apply_symm_apply _
  apply smul_right_injective (Ambient n) hA.ne'
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ hA.ne',← hL,gram_formula]

end ChristoffelMinkowski.Spherical
