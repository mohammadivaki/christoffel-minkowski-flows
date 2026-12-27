module

public import ChristoffelMinkowski.AFJVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quantitative form of the comparison after (6.6)

This additional estimate is used only for the convergence of the
original labels. In the proof of uniqueness the two densities are equal.
Here we keep the logarithm in the Newton inequality and combine the
two comparisons with the supports interchanged.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Stability

open NewtonInequality

variable {n k : ℕ} {B D : WeakLimit.Support (Ambient n) n} {u : Directions n}
    {c R a b p q x y g h : ℝ}

open Matrix Finset

theorem comparison (hk : 0 < k) (hkn : k ≤ n) {v w : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    ((k:ℝ) + Real.log (pk k w / pk k v) + gap 1 v w) * pk k v ≤
      fderiv ℝ (pk k) v (M *ᵥ w) := by
  obtain ⟨coeff,h₀,h₁,h⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  rw [← h,Matrix.sum_mulVec,map_sum]
  let T := ((k:ℝ) + Real.log (pk k w / pk k v) + gap 1 v w) * pk k v
  calc
    _ = ∑ σ, coeff σ * T := by rw [← Finset.sum_mul,h₁,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [smul_mulVec,map_smul,smul_eq_mul,permMatrix_mulVec]
      have hp (j : ℕ) : pk j (w ∘ σ) = pk j w := pk_perm _ _ _
      have hh := gap_mono (y := w ∘ σ) hk hkn hv (fun i => hw (σ i))
      rw [gap_base,gap,hp,hp] at hh
      refine mul_le_mul_of_nonneg_left ?_ (h₀ σ)
      unfold T
      rw [gap_base,← le_div_iff₀ (pk_pos hkn hv)]
      linarith

theorem log_lower (hp : 0 < p) (hq : 0 < q) :
    (q-p) - (q-p)^2 / q ≤ Real.log (q/p) * p := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [← inv_div,Real.log_inv,inv_div] at hh
  have he : (q-p) - (q-p)^2 / q = (1-p/q)*p := by field_simp; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith) hp.le

theorem gap_sum (hx : 0 < x) (hy : 0 < y) :
    (y/x-1-Real.log (y/x)) + (x/y-1-Real.log (x/y)) = (x-y)^2 / (x*y) := by
  rw [show x/y = (y/x)⁻¹ from (inv_div _ _).symm,Real.log_inv,inv_div]
  field_simp
  ring

theorem lower (hR : 0 < R) (hc : 0 < c) (ha : a ∈ Icc c R)
    (hp : p ∈ Icc c R) (hq : q ∈ Icc c R)
    (hg : 0 ≤ g) (ht : (Real.log (q/p)+g)*p ≤ h) :
    a * (q-p) + c^2 * g ≤ a * h + (R/c) * (q-p)^2 := by
  have hp' := hc.trans_le hp.1
  have hq' := hc.trans_le hq.1
  have ha' := hc.trans_le ha.1
  have h₁ : a/q ≤ R/c := div_le_div₀ hR.le ha.2 hc hq.1
  have h₂ : c ^ 2 ≤ a*p := by rw [sq]; exact mul_le_mul ha.1 hp.1 hc.le ha'.le
  have h₃ : a * ((q-p)^2 / q) ≤ R/c * (q-p)^2 := by
    exact (show a * ((q-p)^2 / q) = a/q * (q-p)^2 by ring).trans_le
      (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _) )
  have h₄ := mul_le_mul_of_nonneg_left (log_lower hp' hq') ha'.le
  linarith only [mul_le_mul_of_nonneg_right h₂ hg,h₃,h₄,mul_le_mul_of_nonneg_left ht ha'.le]

theorem trace_lower (hc : 0 < c) (hR : 0 < R) (hx : x ∈ Ioc 0 R) (hy : y ∈ Ioc 0 R) :
    c^2 / R^2 * (x-y)^2 ≤
      c^2 * (y/x-1-Real.log (y/x)) + c^2 * (x/y-1-Real.log (x/y)) := by
  rw [← mul_add,gap_sum hx.1 hy.1,div_mul_eq_mul_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_left (by positivity) (mul_pos hx.1 hy.1) ?_
  rw [sq]
  exact mul_le_mul hx.2 hy.2 hy.1.le hR.le

end ChristoffelMinkowski.Spherical.Stability
