module

public import ChristoffelMinkowski.RoundLinearMap

/-!
# The two exponential weights in Lemma 6.4

The sign of the time derivative in the annular operator is
opposite to that in L₀. We keep the original signs in the
two weighted functions.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B t s p C R r : ℝ}
    {x y : E m}
open Spherical Continuation Continuation.Radial

variable {n : ℕ} {a b d T : ℝ} {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ}

open LowerSpeed

def multiple (a s : ℝ) (w : E m → ℝ → ℝ) (x : E m) (t : ℝ) :=
  Real.exp (a * (t-s)) * w x t

theorem operator_multiple {w : E m → ℝ → ℝ} (A : M m) (b : E m) (a s : ℝ)
    (hw : ContDiffAt ℝ ∞ w.uncurry (x,t)) :
    operator A b (multiple a s w) x t = Real.exp (a * (t-s)) *
      (operator A b w x t + a * w x t) := by
  let c := Real.exp (a * (t-s))
  have hd : DifferentiableAt ℝ (w x) t :=
    (hw.differentiableAt (by simp)).comp t
      ((differentiableAt_const (𝕜 := ℝ) x).prodMk (differentiableAt_id (𝕜 := ℝ)))
  have he := (((hasDerivAt_id' t).sub_const s).const_mul a).exp
  rw [mul_one] at he
  have ht : deriv (multiple a s w x) t = c * a * w x t + c * deriv (w x) t :=
    (he.mul hd.hasDerivAt).deriv
  have hg : gradient (fun y => multiple a s w y t) x = c • gradient (fun y => w y t) x := by
    change gradient (c • (fun y => w y t)) x = _
    rw [gradient,gradient,fderiv_const_smul_field, Pi.smul_apply,map_smul]
  have hh : contract A (hessianMatrix (fun y => multiple a s w y t) x) =
      c * contract A (hessianMatrix (fun y => w y t) x) := by
    change contract A (hessianMatrix (c • (fun y => w y t)) x) = _
    rw [hessianMatrix_smul]
    simp only [contract,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm c]
  rw [operator,ht,hg,hh,inner_smul_right,operator]
  unfold c
  ring

variable {k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {z : Ambient n}
    {I : Set ℝ} {P : Bounds} {Q : Parameters} {G : Graph W z I} {u : Directions n}
    {A : ℝ → (Directions n → ℝ) →ₗ[ℝ] (Directions n → ℝ)}

theorem lower_estimate (q : CoordinateChange k P G l L t u) (hu : G.F k t u ≤ U) (i : Fin n) :
    |lowerCoeff q i| ≤ driftBound P U L := by
  let p := q.p
  have hp : 0 < p.A.F := p.speed.symm ▸ curvatureSpeed_pos k p.positive
  have hM := P.multiplier_nonneg
  have he : |p.A.μ * p.A.f - p.A.F| ≤ P.M * L + U := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (mul_nonneg p.multiplier_nonneg p.f_nonneg)]
      exact mul_le_mul p.multiplier_bound q.f_bound p.f_nonneg hM
    · rw [abs_of_pos hp,← p.value]; exact hu
  have hR : |p.A.μ * q.R i| ≤ P.M * L := by
    rw [abs_mul, abs_of_nonneg p.multiplier_nonneg]
    exact mul_le_mul p.multiplier_bound (q.bounds i).2.1 (abs_nonneg _) hM
  unfold lowerCoeff driftBound
  refine (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (q.bounds i).1 hR)) ?_)
  rw [abs_mul]
  exact mul_le_mul he (q.bounds i).2.2 (abs_nonneg _) ((abs_nonneg _).trans he)

theorem angular_multiple (a b : ℝ) (hkn : k ≤ n) (hw : ∀ t ∈ I, SolvesAt k φ W t)
    (h : ∀ t ∈ I, Regular W z t) (hi : Icc s T ⊆ I) :
    Angular s T (multiple a b (speed k W z)) (weighted a b ((graph h).F k)) := by
  constructor
  · intro t ht x hx
    have hc : ContDiffAt ℝ 2 (fun p : Ambient n × ℝ => Real.exp (a * (p.2-b))) (x,t) := by
      fun_prop
    exact hc.mul ((speed_smooth hkn (hw _ (hi ht)) (h _ (hi ht)) hx).of_le (by simp))
  · intro t ht x hx
    rw [multiple,weighted,speed_at hkn (hw _ (hi ht)) (h _ (hi ht)) hx]
    rfl
  · intro t ht y
    have hr := (hw t (hi ht)).radii ((graph h).label t y)
    exact mul_nonneg (Real.exp_pos _).le (curvatureSpeed_pos k fun i => inv_pos.mp (hr.1 i)).le

end ChristoffelMinkowski.Parabolic
