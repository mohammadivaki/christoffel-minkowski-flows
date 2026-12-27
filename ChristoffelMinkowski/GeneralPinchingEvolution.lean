module

public import ChristoffelMinkowski.GeneralPinchingBarrier
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The tensor evolution for a general curvature function

The coefficient $\sum_i F_i\kappa_i-F$ vanishes for a curvature function
homogeneous of degree one. At a null direction its contribution to the
evolution of $h-\varepsilon Hg$ has a favorable sign whenever the
coefficient is nonnegative. We retain this term until the contact test.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Pinching

open Evolution

variable {n : ℕ} {X : Type*} {A : ℝ → X → Frame n} {t T ε δ : ℝ} {x : X} {i : Fin n}

namespace Frame

variable (P : Frame n)

/-- The difference between the radial derivative and the speed. -/
def eulerDifference := (∑ j, P.dF j * P.κ j) - P.F

theorem eulerDifference_eq_zero (he : Euler P) : P.eulerDifference = 0 :=
  sub_eq_zero.mpr he

/-- The null-direction reaction has the sign of the global multiplier.
Consequently the sign argument of Proposition 3.1 requires a
nonnegative multiplier. -/
theorem reaction_nonneg_iff {a b : ℝ} (hi : P.S ε i = 0) (hH : 0 < P.H)
    (hb : 0 < b) (hε : 0 < ε) (hsmall : ε * (b * n) < a)
    (hf : ∀ j, P.f + P.q j ∈ Icc a b) :
    0 ≤ P.reaction ε i ↔ 0 ≤ P.μ := by
  let R := {P with μ := 1}
  have hr : R.S ε i = 0 := hi
  have hp := R.reaction_pos hr hH zero_lt_one hb hε hsmall (fun j => (hf j).1) (hf i).2
  have he : P.reaction ε i = P.μ * R.reaction ε i := by
    rw [P.reaction_eq hi, R.reaction_eq hr]
    simp only [R, Frame.H]
    ring
  rw [he, mul_nonneg_iff_of_pos_right hp]

/-- At contact, $\kappa_i=\varepsilon H$ is the smallest curvature. -/
theorem square_control (hi : P.S ε i = 0) (hp : ∀ j, 0 ≤ P.κ j)
    (hs : ∀ j, 0 ≤ P.S ε j) (hε : 0 ≤ ε) :
    (P.κ i)^2 ≤ ε * ∑ j, (P.κ j)^2 := by
  have he : P.κ i = ε * P.H := sub_eq_zero.mp hi
  have h : P.κ i * P.H ≤ ∑ j, (P.κ j)^2 := by
    rw [H, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (he.trans_le (sub_nonneg.mp (hs j))) (hp j)
  calc
    _ = ε * (P.κ i * P.H) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hε

end Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spatial and temporal frames of the flow with the mixed tensor
variation (2.3) and the two Hessian chain rules. None of these data
depend on the pinching constant or a choice of null direction. -/
structure TensorEvolution (A : ℝ → X → Frame n) (t : ℝ) (x : X)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  N : Normal (A t x) E
  C : Covariant (A t x)
  G : TemporalCurve A t x N
  D : ∀ j, SpatialCurve A t x C j
  B : Entries n
  b : Entries n
  variation : Variation (A t x) G.dt B b
  speed_hessian : ∀ i j, B i j =
    (∑ l, (A t x).dF l * C.d₂ l l i j) + quadratic (A t x) i j
  anisotropy_hessian : N.HessianRule b

namespace TensorEvolution

variable (P : TensorEvolution A t x E)

private theorem commutator (i : Fin n) :
    ∑ l, (A t x).dF l * P.C.d₂ l l i i =
      (∑ l, (A t x).dF l * P.C.d₂ i i l l) -
      (∑ l, (A t x).dF l * (A t x).κ l) * h₂ (A t x) i i +
      traceSquare (A t x) * h (A t x) i i := by
  simp_rw [P.C.commute i i, mul_add, mul_sub, ← mul_assoc, sum_add_distrib,
    sum_sub_distrib, ← sum_mul]
  rfl

theorem diagonal (i : Fin n) :
    L (A t x) (P.G.dt i i) (P.C.d₂ i i) =
      traceSquare (A t x) * (A t x).κ i -
      (A t x).eulerDifference * (A t x).κ i ^ 2 -
      (A t x).μ * (((A t x).f + (A t x).q i) * (A t x).κ i ^ 2) +
      (A t x).secondDerivativeTerm i -
      (A t x).μ * (∑ m, P.N.grad m * (A t x).T i i m) := by
  rw [L, P.variation, P.speed_hessian, P.commutator, P.N.hessian P.C P.anisotropy_hessian]
  simp only [h, h₂, ite_true, Normal.hess, P.N.diagonal, quadratic, Frame.secondDerivativeTerm,
    Frame.eulerDifference]
  ring

private theorem trace :
    ∑ i, L (A t x) (P.G.dt i i) (P.C.d₂ i i) =
      traceSquare (A t x) * (A t x).H -
      (A t x).eulerDifference * (∑ j, (A t x).κ j ^ 2) -
      (A t x).μ * (∑ j, ((A t x).f + (A t x).q j) * (A t x).κ j ^ 2) +
      (∑ j, (A t x).secondDerivativeTerm j) -
      (A t x).μ * (∑ m, P.N.grad m * ∑ j, (A t x).T j j m) := by
  simp_rw [P.diagonal, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, Frame.H]
  rw [sum_comm (f := fun i m => P.N.grad m * (A t x).T i i m)]
  simp_rw [← mul_sum]

/-- Null-direction identity before the correction for variation of the
test vector. The tangential drift vanishes by the first derivative test. -/
theorem at_null (hi : (A t x).S ε i = 0)
    (hg : ∀ m, (A t x).T i i m = ε * (∑ j, (A t x).T j j m)) :
    pinchingL P.C P.G.dt ε i =
      (A t x).reaction ε i + (A t x).gradientTerm ε i +
      (A t x).eulerDifference * (ε * (∑ j, (A t x).κ j ^ 2) - (A t x).κ i ^ 2) := by
  have he : (A t x).κ i = ε * (A t x).H := sub_eq_zero.mp hi
  have hd : (∑ m, P.N.grad m * (A t x).T i i m) =
      ε * ∑ m, P.N.grad m * (∑ j, (A t x).T j j m) := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ => by rw [hg, mul_left_comm]
  rw [pinchingL_eq, P.diagonal, P.trace, (A t x).reaction_eq hi, hd, he, Frame.gradientTerm]
  ring

include P in
theorem moving_contact (hell : ∀ l, 0 ≤ (A t x).dF l)
    (he : 0 ≤ (A t x).eulerDifference) (hε : 0 < ε) (hδ : 0 < δ)
    (ht : 0 < t) (hn : MovingNull A ε δ t x i)
    (hH : ∀ s ∈ Icc 0 t, ∀ y, 0 ≤ (A s y).H) (Γ : Entries n) :
    (A t x).reaction ε i + (A t x).gradientTerm ε i +
      2 * (A t x).correction ε i Γ + δ * (A t x).H ≤ 0 := by
  have hκ (j) : 0 ≤ (A t x).κ j :=
    (mul_nonneg hε.le (hH t ⟨ht.le, le_rfl⟩ x)).trans (sub_nonneg.mp (hn.nonneg x j))
  obtain ⟨hg, hΓ⟩ := moving_null_test P.G P.D hell ht hn hδ.le
    (fun s hs => hH s (Ico_subset_Icc_self hs))
  have hl := hΓ Γ
  rw [P.at_null hn.null hg] at hl
  have hq := (A t x).square_control hn.null hκ (hn.nonneg x) hε.le
  linarith only [hl, mul_nonneg he (sub_nonneg.mpr hq)]

end TensorEvolution

end ChristoffelMinkowski.Pinching
