module

public import ChristoffelMinkowski.CabreComparison

/-!
# Decay of the oscillation of the Hessian

The support inequality at the common point controls the loss in each
direction by the sum of the losses at that point. Uniform positivity
of the coefficients in the rank-one decomposition is essential here.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

variable {ρ ε : ℝ} (F : Frame n l L)

theorem Frame.weighted (hw : Supported (closedBall x R) l L K β w)
    (hK : 0 ≤ K) (hβ : 0 < β) (hR : 0 < R)
    {z : E n} (hz : z ∈ closedBall x (R/2))
    (hu : ∀ i : Fin F.N, high w x R (F.γ i) - second w (F.γ i) z ≤ D)
    (hy : y ∈ closedBall x (R/2)) (i : Fin F.N) :
    F.a * (high w x R (F.γ i) - second w (F.γ i) y) ≤
      (F.N : ℝ) * (F.b * D) + K * R ^ β := by
  have hi := closedBall_subset_closedBall (x := x) (by linarith : R/2 ≤ R)
  obtain ⟨A,hA,hS⟩ := hw.support z (hi hz)
  obtain ⟨c,hc,he⟩ := F.decompose A hA
  have hb (j) : 0 < c j := F.positive.trans_le (hc j).1
  let d (u : E n) (j : Fin F.N) := high w x R (F.γ j) - second w (F.γ j) u
  have hd (u) (h : u ∈ closedBall x (R/2)) (j) : 0 ≤ d u j :=
    sub_nonneg.mpr (hw.range le_rfl (hi h) _).2
  have h₀ : F.a * d y i ≤ ∑ j, c j * d y j :=
    (mul_le_mul_of_nonneg_right (hc i).1 (hd y hy i)).trans
      (Finset.single_le_sum (f := fun j => c j * d y j)
        (fun j _ => mul_nonneg (hb j).le (hd y hy j)) (Finset.mem_univ _))
  have h₁ : ∑ j, c j * d z j ≤ (F.N:ℝ) * (F.b * D) := by
    rw [show (F.N:ℝ) * (F.b * D) = ∑ _ : Fin F.N, F.b * D by simp]
    exact Finset.sum_le_sum fun j _ => mul_le_mul (hc j).2 (hu j) (hd z hz j)
      (F.positive.le.trans F.order)
  have he' (u : E n) : ∑ j, c j * d u j =
      (∑ j, c j * high w x R (F.γ j)) - contract A (hessianMatrix w u) := by
    simp only [he,d,second,mul_sub,Finset.sum_sub_distrib]
  have h₂ : dist z y ≤ R := by
    linarith [dist_triangle_right z y x,mem_closedBall.mp hz,mem_closedBall.mp hy]
  have h₃ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg h₂ hβ.le) hK
  rw [he'] at h₀ h₁
  exact h₀.trans (by linarith only [h₁,hS y (hi hy),h₃])

def Frame.cost (p C : ℝ) :=
  (F.N:ℝ) * (((F.N:ℝ) * (F.b * (multiplicity F.N p C + 1)) + 1) / F.a)

theorem Frame.cost_pos (p : ℝ) (hC : 0 < C) : 0 < F.cost p C := by
  have h₁ := F.positive
  have h₂ := h₁.trans_le F.order
  have h₃ := F.count
  unfold cost multiplicity
  positivity

theorem Frame.control (hw : Supported (closedBall x R) l L K β w)
    (hK : 0 ≤ K) (hβ : 0 < β) (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R)
    (p C : ℝ) {z : E n} (hz : z ∈ closedBall x (R/2))
    (hu : ∀ i : Fin F.N, high w x R (F.γ i) - second w (F.γ i) z ≤
      (multiplicity F.N p C + 1) * D) (hD : K*R^β ≤ D) :
    F.osc w x (r/4) ≤ F.cost p C * D := by
  have hr' : r/4 ≤ R := by linarith
  rw [cost,mul_assoc]
  apply F.osc_le hw (by positivity) hr'
  intro i y hy u hu'
  have hu'' := closedBall_subset_closedBall (by linarith : r/4 ≤ R/2) hu'
  have h₀ := F.weighted hw hK hβ hR hz hu hu'' i
  have h₁ := mul_le_mul_of_nonneg_left (hw.range le_rfl
    (closedBall_subset_closedBall hr' hy) (F.γ i)).2 F.positive.le
  rw [div_mul_eq_mul_div,le_div_iff₀ F.positive]
  linarith only [h₀,h₁,hD]

def Frame.ratio (p C : ℝ) := F.cost p C / (1 + F.cost p C)

theorem Frame.ratio_mem (p : ℝ) (hC : 0 < C) : F.ratio p C ∈ Ioo (0:ℝ) 1 := by
  have hc := F.cost_pos p hC
  exact ⟨div_pos hc (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem contract_gap {a b d u : ℝ} (hd : 0 < d) (hu : 0 ≤ u)
    (h : b ≤ d * (a-b+u)) : b ≤ d / (1+d) * a + u := by
  have h₀ : b - u ≤ d / (1+d) * a := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  linarith

theorem Frame.decay (hn : 0 < n) (hL : 0 < L)
    (H : Harnack n l L 0 p C ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hrR : r ≤ R) (hQ : 10 * √(n:ℝ) * r ≤ R/2)
    (hw : Supported (closedBall x R) l L K β w) (hK : 0 ≤ K) (hβ : 0 < β)
    (hh : 0 < h) (hhR : h ≤ R/2) (hε : 0 ≤ ε) (ha : F.Approx w x R h ε) :
    F.osc w x (r/4) ≤ F.ratio p C * F.osc w x R +
      (ε + r^2*(2*K*R^β/h^2) + K*R^β) := by
  have hR := hr.trans_le hrR
  have hr' : r/4 ≤ R := by linarith
  have hg := F.gap_nonneg hw (by positivity) hr'
  have he : 0 ≤ r^2*(2*K*R^β/h^2) := by positivity
  have hk : 0 ≤ K*R^β := by positivity
  have hm : 0 ≤ multiplicity F.N p C := by have := H.constant; unfold multiplicity; positivity
  obtain ⟨z,hz,hz'⟩ := F.common hn hL H hr hrρ hrR hQ hw hK hβ hh hhR hε ha
  apply contract_gap (F.cost_pos p H.constant) (by positivity)
  have hg' := F.gap_le hw (by positivity) hr'
  refine F.control hw hK hβ hR hr hrR p C hz (fun i => (hz' i).trans ?_) (by linarith)
  rw [add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hm) (by linarith)

end ChristoffelMinkowski.Cabre
