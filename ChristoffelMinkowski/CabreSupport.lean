module

public import ChristoffelMinkowski.ParabolicHarnack
public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet

/-!
# The spatial estimate in Lemma 6.2(i)

At a fixed time, the concave Bellman operator in (6.4) has supporting
planes with uniformly elliptic linear parts. The spatial Hölder estimates
on the data and the bound on the Hessian permit an error of order
`dist x y ^ β` in the support inequality. We prove the required interior
estimate from this inequality. No derivative of the coefficients occurs.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

/-- The support inequality at x for the Hessian at y. -/
structure Supported (S : Set (E n)) (l L K β : ℝ) (w : E n → ℝ) : Prop where
  smooth : ∀ x ∈ S, ContDiffAt ℝ ∞ w x
  support : ∀ x ∈ S, ∃ A : M n, Coefficients l L 0 A 0 ∧
    ∀ y ∈ S, contract A (hessianMatrix w x) ≤
      contract A (hessianMatrix w y) + K * dist x y ^ β

theorem Supported.mono (hw : Supported S l L K β w) (h : T ⊆ S) :
    Supported T l L K β w := by
  refine ⟨fun x hx => hw.smooth x (h hx), fun x hx => ?_⟩
  obtain ⟨A,hA,hS⟩ := hw.support x (h hx)
  exact ⟨A,hA,fun y hy => hS y (h hy)⟩

theorem Supported.twice (hw : Supported S l L K β w) (hx : x ∈ S) :
    ContDiffAt ℝ 2 w x := (hw.smooth x hx).of_le (by simp)

def second (w : E n → ℝ) (v x : E n) := quadForm (hessianMatrix w x) v

theorem second_smooth (hw : ContDiffAt ℝ ∞ w x) (v : E n) :
    ContDiffAt ℝ ∞ (second w v) x := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ w) x := hw.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ w)) x := h₁.fderiv_right (by simp)
  have he : second w v = fun y => fderiv ℝ (fderiv ℝ w) y v v :=
    funext fun _ => hessian_quad _ _ _
  rw [he]
  exact (h₂.clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem Supported.continuous (hw : Supported S l L K β w) (v : E n) :
    ContinuousOn (second w v) S :=
  fun x hx => (second_smooth (hw.smooth x hx) v).continuousAt.continuousWithinAt

/-- The directions are common to all the supporting planes.
Their quadratic forms also determine every symmetric matrix. -/
structure Frame (n : ℕ) (l L : ℝ) where
  N : ℕ
  γ : Fin N → E n
  a : ℝ
  b : ℝ
  count : 0 < N
  positive : 0 < a
  order : a ≤ b
  unit : ∀ i, ‖γ i‖ = 1
  decompose : ∀ A : M n, Coefficients l L 0 A 0 →
    ∃ c : Fin N → ℝ, (∀ i, c i ∈ Icc a b) ∧
      ∀ H : M n, contract A H = ∑ i, c i * quadForm H (γ i)
  recover : ∀ i j : Fin n, ∃ η : Fin N → ℝ, ∀ H : M n, H.IsSymm →
    H i j = ∑ k, η k * quadForm H (γ k)

theorem frame (hn : 0 < n) (hl : 0 < l) (hL : l ≤ L) : Nonempty (Frame n l L) := by
  obtain ⟨N,γ,a,b,hN,ha,hb,hγ,hc,he⟩ := exists_rankOne_cone_decomposition hn hl hL
  refine ⟨N,γ,a,b,hN,ha,hb,hγ,?_,he⟩
  intro A hA
  obtain ⟨c,hc',hij⟩ := hc A hA.symmetric hA.bounds
  refine ⟨c,hc',fun H => ?_⟩
  simp only [contract,hij,Finset.sum_mul,quadForm_eq,Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- Uniform second derivative bounds for the solution on a closed ball. -/
def Bounded (S : Set (E n)) (K : ℝ) (w : E n → ℝ) :=
  ∀ x ∈ S, ∀ v, ‖v‖ = 1 → |second w v x| ≤ K

theorem bounded_of_norm {B : ℝ}
    (hw : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ B) : Bounded S B w := by
  intro x hx v hv
  rw [second,hessian_quad,← Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ w) x v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ w) x‖ * ‖v‖ * ‖v‖ := by
      exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ _ := by rw [hv,mul_one,mul_one]; exact hw x hx

end ChristoffelMinkowski.Cabre
