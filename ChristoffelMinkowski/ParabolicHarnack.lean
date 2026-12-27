module

public import ChristoffelMinkowski.AnnulusEquation
public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderOscillation

/-!
# The local weak Harnack inequality used in Section 6

The spatial operator is in nondivergence form. We need the inequality
only at radii for which the rescaled drift satisfies the smallness
condition. All constants are uniform on the annulus.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {S T : Set (E m × ℝ)} {l L U B D t p C R : ℝ} {w : E m → ℝ → ℝ}

structure Super (S : Set (E m × ℝ)) (l L B D : ℝ) (w : E m → ℝ → ℝ) : Prop where
  smooth : ∀ z ∈ S, ContDiffAt ℝ 2 w.uncurry z
  nonneg : ∀ z ∈ S, 0 ≤ w z.1 z.2
  equation : ∀ z ∈ S, ∃ A b, Coefficients l L B A b ∧ -D ≤ operator A b w z.1 z.2

theorem Super.mono (h : Super S l L B D w) (hT : T ⊆ S) : Super T l L B D w :=
  ⟨fun z hz => h.smooth z (hT hz),fun z hz => h.nonneg z (hT hz),
    fun z hz => h.equation z (hT hz)⟩

theorem operator_sub_const (A : M m) (b : E m) (w : E m → ℝ → ℝ) (x : E m) (t a : ℝ) :
    operator A b (fun y s => w y s - a) x t = operator A b w x t := by
  have he : fderiv ℝ (fun y => w y t - a) = fderiv ℝ (fun y => w y t) :=
    funext fun _ => fderiv_sub_const _
  simp only [operator,deriv_sub_const,contract,hessianMatrix_apply,he,gradient]

theorem operator_const_sub (A : M m) (b : E m) (w : E m → ℝ → ℝ) (x : E m) (t a : ℝ) :
    operator A b (fun y s => a - w y s) x t = -operator A b w x t := by
  have he : fderiv ℝ (fun y => a - w y t) = -fderiv ℝ (fun y => w y t) :=
    funext fun _ => fderiv_const_sub _
  simp only [operator,deriv_const_sub,contract,hessianMatrix_apply,he,gradient,
    fderiv_neg,Pi.neg_apply,neg_apply,mul_neg,Finset.sum_neg_distrib,map_neg,inner_neg_right]
  ring

theorem Equation.above (h : Equation S l L B D U w) {a : ℝ} (ha : ∀ z ∈ S, a ≤ w z.1 z.2) :
    Super S l L B D (fun y s => w y s - a) := by
  refine ⟨fun z hz => ((h.smooth z hz).sub contDiffAt_const).of_le (by simp),
    fun z hz => sub_nonneg.mpr (ha z hz),fun z hz => ?_⟩
  obtain ⟨A,b,hc,he⟩ := h.equation z hz
  exact ⟨A,b,hc, by rw [operator_sub_const]; exact (abs_le.mp he).1⟩

theorem Equation.below (h : Equation S l L B D U w) {a : ℝ} (ha : ∀ z ∈ S, w z.1 z.2 ≤ a) :
    Super S l L B D (fun y s => a - w y s) := by
  refine ⟨fun z hz => (contDiffAt_const.sub (h.smooth z hz)).of_le (by simp),
    fun z hz => sub_nonneg.mpr (ha z hz),fun z hz => ?_⟩
  obtain ⟨A,b,hc,he⟩ := h.equation z hz
  exact ⟨A,b,hc, by rw [operator_const_sub]; exact neg_le_neg (abs_le.mp he).2⟩

def meanPower (S : Set (E m × ℝ)) (p : ℝ) (w : E m → ℝ → ℝ) :=
  ⨍ z in S, (w z.1 z.2) ^ p

structure Harnack (m : ℕ) (l L B p C R : ℝ) : Prop where
  exponent : p ∈ Ioc (0:ℝ) (1/2)
  constant : 0 < C
  radius : 0 < R
  estimate : ∀ {x : E m} {t r D : ℝ} {w : E m → ℝ → ℝ},
    0 < r → r ≤ R → 0 ≤ D →
    Super (parabolicCylinder m L x t r) l L B D w →
    ∀ z ∈ parabolicTopCylinder m L x t r,
      meanPower (parabolicBottomCylinder m L x t r) p w ^ p⁻¹ ≤
        C * (w z.1 z.2 + r ^ 2 * D)

theorem harnack (hm : 0 < m) (hl : 0 < l) (hL : l ≤ L) (B : ℝ) :
    ∃ p C R : ℝ, Harnack m l L B p C R := by
  let d := parabolicMaxDrift l / (8 * √(m:ℝ))
  have hd : 0 < d := div_pos (parabolicMaxDrift_pos hl) (by positivity)
  have hb : 0 < |B| + 1 := by positivity
  obtain ⟨p,C,hp,hp',hC,h⟩ := parabolic_weak_harnack hm hl hL
  refine ⟨p,C,_,⟨hp,hp'⟩,hC,div_pos hd hb,?_⟩
  intro x t r D w hr hr' hD hw z hz
  choose! A b hc he using hw.equation
  apply h (a := fun y s => A (y,s)) (b := fun y s => b (y,s)) hr hD hw.smooth hw.nonneg
    (fun y hy => (hc y hy).symmetric) (fun y hy v => by simpa only [quadForm_eq] using ((hc y hy).bounds v).1)
    (fun y hy v => by simpa only [quadForm_eq] using ((hc y hy).bounds v).2) _ he hz
  intro y hy
  exact (mul_le_mul_of_nonneg_left ((hc y hy).drift.trans
    ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) hr.le).trans
      ((le_div_iff₀ hb).mp hr')

end ChristoffelMinkowski.Parabolic
