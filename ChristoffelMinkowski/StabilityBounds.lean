module

public import ChristoffelMinkowski.StabilityPairing

/-!
# Control by the difference of the area densities

First absorb the mixed term in the estimate of the traces. We then
control the error in the first variation and the squared difference
of the conserved quantities by the same integral.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Stability

open NewtonInequality

variable {n k : ℕ} {B D : WeakLimit.Support (Ambient n) n} {u : Directions n}
    {c R a b p q x y g h : ℝ}

theorem compare_sq (hk : 0 < k) (hkn : k ≤ n) (hc : 0 < c) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B D : Body n}, Bounded k c R B → Bounded k c R D →
      err 1 B D ≤ C * err k B D := by
  let a := c^2/R^2
  let b := (k:ℝ)-1
  let d := 2*(R/c)
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  refine ⟨(b^2+2*a*d)/a^2,by positivity,?_⟩
  intro B D hB hD
  have h : a * err 1 B D ≤ b * cross k B D + d * err k B D :=
    (integrated hk hkn hc hR hB hD).2
  have h' : 2*a*b*cross k B D ≤ a^2*err 1 B D + b^2 * err k B D := by
    rw [cross_eq hk hB.strict hD.strict]
    exact (prod_bound (residual_cont B D) (diff_cont k B D) a b).trans
      (add_le_add (mul_le_mul_of_nonneg_left (residual_le (hk.trans_le hkn)
        hB.strict hD.strict) (sq_nonneg _)) le_rfl)
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos ha)]
  linarith only [mul_le_mul_of_nonneg_left h ha.le,h']

theorem first_error (hk : 0 < k) (hkn : k ≤ n) (hc : 0 < c) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B D : Body n}, Bounded k c R B → Bounded k c R D →
      mixed k B D - mixed k B B + k * (mixed k B D - mixed k D D) ≤ C * err k B D := by
  obtain ⟨C,hC,h⟩ := compare_sq hk hkn hc hR
  refine ⟨R/c + k * ((C+1)/2),by positivity,?_⟩
  intro B D hB hD
  have hh : cross k B D ≤ (C+1)/2 * err k B D := by
    have h₀ : 2 * 1 * 1 * cross k B D ≤ (1:ℝ)^2 * err 1 B D + (1:ℝ)^2 * err k B D := by
      rw [cross_eq hk hB.strict hD.strict]
      exact (prod_bound (residual_cont B D) (diff_cont k B D) 1 1).trans
        (add_le_add (mul_le_mul_of_nonneg_left (residual_le (hk.trans_le hkn)
          hB.strict hD.strict) (sq_nonneg _)) le_rfl)
    linarith only [h₀,h hB hD]
  unfold cross at hh
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k),(integrated hk hkn hc hR hB hD).1]

theorem sq_bound {f : Directions n → ℝ} (hf : Continuous f) (hc : 0 < c)
    (h : ∀ u, f u ∈ Icc c R) : sq f ≤ (area n).real univ * R^2 := by
  have hi : Integrable (fun u => f u ^ 2) (area n) := integrable_cont _ (hf.pow 2)
  have hh := integral_mono hi (integrable_const (R^2)) (fun u =>
    pow_le_pow_left₀ (hc.trans_le (h u).1).le (h u).2 2)
  rw [integral_const,smul_eq_mul] at hh
  exact hh

theorem mass_error (hk : 0 < k) (hkn : k ≤ n) (hc : 0 < c) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B D : Body n}, Bounded k c R B → Bounded k c R D →
      (mixed k B B - mixed k D D)^2 ≤ C * err k B D := by
  obtain ⟨C,hC,h⟩ := compare_sq hk hkn hc hR
  let A := (area n).real univ * R^2
  have hA : 0 ≤ A := mul_nonneg measureReal_nonneg (sq_nonneg _)
  refine ⟨1+2*(A+C*A),by positivity,?_⟩
  intro B D hB hD
  have h₁ : (mixed k B D - mixed k B B)^2 ≤ A * err k B D := by
    rw [←int_diff]
    exact (prod_sq (support_cont B) (diff_cont k B D)).trans
      (mul_le_mul_of_nonneg_right (sq_bound (support_cont B) hc hB.size) (err_nonneg _ _ _))
  have h₂ : (mixed k B D - mixed k D D)^2 ≤ C * err k B D * A := by
    rw [←residual_integral hk hD.strict]
    exact (prod_sq (residual_cont B D) (P_cont k D)).trans
      (mul_le_mul ((residual_le (hk.trans_le hkn) hB.strict hD.strict).trans (h hB hD))
        (sq_bound (P_cont k D) hc hD.density) (sq_nonneg' _) (mul_nonneg hC.le (err_nonneg _ _ _)))
  linarith only [h₁,h₂,err_nonneg k B D,sq_nonneg
    ((mixed k B D - mixed k B B)+(mixed k B D - mixed k D D))]

end ChristoffelMinkowski.Spherical.Stability
