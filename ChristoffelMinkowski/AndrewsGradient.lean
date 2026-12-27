module

public import ChristoffelMinkowski.PinchingTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The gradient terms of Proposition 3.1

We work in the principal frame with null direction i. Write M for the
covariant derivative of h in this direction. The diagonal part of the
Hessian of the curvature function satisfies the concavity and inverse
concavity inequalities. Its off-diagonal part is described by the
nonnegative divided differences b. The argument includes repeated principal
curvatures and does not require the supremum in (3.1) to be attained.
-/

@[expose] public section
noncomputable section

open Finset
namespace ChristoffelMinkowski.Pinching
open Evolution

variable {n : ℕ} {A : Frame n} {i : Fin n} {ε : ℝ}

/-- The second derivative formula in a principal frame, together with the
two scalar concavity inequalities and their divided differences. -/
structure SpectralHessian (A : Frame n) where
  D : (Fin n → ℝ) → ℝ
  b : Entries n
  positive : ∀ p, 0 < A.dF p
  diag : ∀ p, b p p = 0
  symm : ∀ p q, b p q = b q p
  nonneg : ∀ p q, 0 ≤ b p q
  upper : ∀ p q, b p q ≤ A.dF p / A.κ q + A.dF q / A.κ p
  diff : ∀ p q, b p q * (A.κ q - A.κ p) = A.dF p - A.dF q
  concave : ∀ z, D z ≤ 0
  inverse : ∀ z, -(2 * ∑ p, A.dF p * (z p)^2 / A.κ p) ≤ D z
  expansion : ∀ m, A.secondDerivativeTerm m =
    D (fun p => A.T p p m) - ∑ p, ∑ q, b p q * (A.T p q m)^2
  swap : ∀ a b c, A.T a b c = A.T b a c
  codazzi : ∀ a b c, A.T a b c = A.T a c b

namespace SpectralHessian

def residual (A : Frame n) (ε : ℝ) (i q p : Fin n) :=
  A.T i p q - if i = p then ε * (∑ j, A.T j j q) else 0

def mass (A : Frame n) (ε : ℝ) (i q p : Fin n) :=
  A.dF q * (A.T i p q)^2 / A.S ε p

variable (B : SpectralHessian A)
    (hp : ∀ p, 0 < A.κ p) (hε : 0 < ε) (hi : A.S ε i = 0)
    (hs : ∀ p, 0 ≤ A.S ε p)

include B in
private theorem unbounded {q p : Fin n} (hz : A.S ε p = 0) (hne : residual A ε i q p ≠ 0)
    (L : ℝ) : ∃ Γ, A.correction ε i Γ = L := by
  let c := L / (2 * A.dF q * residual A ε i q p)
  let Γ := fun a b => if q = a then if p = b then c else 0 else 0
  refine ⟨Γ, ?_⟩
  have he (a b) :
      2 * Γ a b * residual A ε i a b - (Γ a b)^2 * A.S ε b =
      if q = a then if p = b then 2 * c * residual A ε i q p else 0 else 0 := by
    by_cases h : q = a
    · subst a
      by_cases h' : p = b
      · subst b; simp [Γ, hz]
      · simp [Γ, h']
    · simp [Γ, h]
  change (∑ a, A.dF a * ∑ b, (2 * Γ a b * residual A ε i a b - (Γ a b)^2 * A.S ε b)) = L
  simp_rw [he]
  rw [sum_eq_single q]
  · simp
    have hq := B.positive q
    unfold c
    field_simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

include hi in
private theorem attain : ∃ Γ, A.correction ε i Γ = ∑ q, ∑ p, mass A ε i q p := by
  let Γ := fun q p => A.T i p q / A.S ε p
  refine ⟨Γ, ?_⟩
  rw [Frame.correction]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : A.S ε p = 0
  · simp [Γ, mass, h]
  have hne : i ≠ p := fun e => h (e ▸ hi)
  simp only [Γ, mass, ite_eq_right hne, sub_zero]
  field_simp
  ring

include B in
private theorem curvature_upper (i p : Fin n) :
    A.secondDerivativeTerm p ≤ -(2 * (B.b i p * (A.T i p p)^2)) := by
  rw [B.expansion]
  let f := fun a b => B.b a b * (A.T a b p)^2
  have hn (a b) : 0 ≤ f a b := mul_nonneg (B.nonneg _ _) (sq_nonneg _)
  have he : f i p + f p i ≤ ∑ a, ∑ b, f a b := by
    have hu (a b) : f a b ≤ ∑ j, f a j :=
      single_le_sum (f := f a) (fun j _ => hn a j) (mem_univ b)
    by_cases h : i = p
    · subst p
      have hh : f i i = 0 := by simp [f, B.diag]
      rw [hh, add_zero]
      exact sum_nonneg fun a _ => sum_nonneg fun b _ => hn a b
    rw [← sum_erase_add _ _ (mem_univ p)]
    exact add_le_add ((hu i p).trans <| single_le_sum (f := fun a => ∑ b, f a b)
      (fun a _ => sum_nonneg fun b _ => hn a b) (mem_erase.mpr ⟨h, mem_univ _⟩)) (hu p i)
  have hh : f p i = f i p := by unfold f; rw [B.symm p i, B.swap p i p]
  rw [hh, ← two_mul] at he
  exact (sub_le_sub (B.concave _) he).trans_eq (zero_sub _)

variable (hz : ∀ q p, A.S ε p = 0 → residual A ε i q p = 0)

include hi in
private theorem gap (p) : A.S ε p = A.κ p - A.κ i := by
  rw [Frame.S, sub_eq_zero.mp hi]

include hp hi in
private theorem eps_le : ε ≤ 1 := by
  have ha : A.κ i ≤ A.H := single_le_sum (f := A.κ) (fun j _ => (hp j).le) (mem_univ i)
  apply le_of_mul_le_mul_right _ ((hp i).trans_le ha)
  rw [one_mul, ← sub_eq_zero.mp hi]
  exact ha

include hz in
private theorem vanishing {p : Fin n} (h : A.S ε p = 0) (hne : i ≠ p) (q : Fin n) :
    A.T i p q = 0 := by simpa only [residual, ite_eq_right hne, sub_zero] using hz q p h

include B in
private theorem cyclic (p q m : Fin n) : A.T p q m = A.T m p q := by
  rw [B.codazzi p q m, B.swap p m q]

include B hp hε hi hs hz in
private theorem trace_bound :
    (1 - ε) * (A.T i i i ^ 2 / A.κ i) ≤ ε * ∑ p, A.T i p p ^ 2 / A.S ε p := by
  let c := A.T i i i / A.κ i
  have he : A.T i i i = ε * ∑ p, A.T i p p := by
    have hh := hz i i hi
    simp only [residual, ite_true, sub_eq_zero, cyclic B _ _ i] at hh
    exact hh
  have hh (p : Fin n) :
      2 * c * (A.T i p p - if i = p then A.T i i i else 0) -
        c ^ 2 * (A.κ p - if i = p then A.κ i else 0) ≤ A.T i p p ^ 2 / A.S ε p := by
    by_cases h : i = p
    · subst p; simp [hi]
    rw [ite_eq_right h, ite_eq_right h, sub_zero, sub_zero]
    rcases (hs p).eq_or_lt with h' | h'
    · rw [vanishing hz h'.symm h, ← h']
      simpa using mul_nonneg (sq_nonneg c) (hp p).le
    have hg : A.S ε p ≤ A.κ p := by rw [gap hi]; exact sub_le_self _ (hp i).le
    apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hg (sq_nonneg c)) _)
    apply (le_div_iff₀ h').mpr
    nlinarith only [sq_nonneg (A.T i p p - c * A.S ε p)]
  have he' := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun p _ => hh p)) hε.le
  simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true] at he'
  refine le_trans (le_of_eq ?_) he'
  change _ = ε * (2 * c * ((∑ p, A.T i p p) - _) - c ^ 2 * (A.H - _))
  have hk : A.κ i = ε * A.H := sub_eq_zero.mp hi
  rw [mul_sub ε, mul_left_comm ε, mul_left_comm ε, mul_sub ε, mul_sub ε, ← he, ← hk]
  unfold c
  have ha := hp i
  field_simp
  ring

include B hp hi hs hz in
private theorem diagonal_bound (p : Fin n) :
    (1 - ε) * (A.dF p * A.T i p p ^ 2 / A.κ p) +
    ε * (A.dF i * (A.T i p p ^ 2 / A.S ε p)) ≤
    mass A ε i p p + ε * (B.b i p * A.T i p p ^ 2) +
      (if i = p then (1-ε) * (A.dF i * A.T i i i ^ 2 / A.κ i) else 0) := by
  by_cases h : i = p
  · subst p; simp [hi, mass, B.diag]
  rw [ite_eq_right h, add_zero]
  rcases (hs p).eq_or_lt with h' | h'
  · simp [mass, vanishing hz h'.symm h]
  have hg : A.S ε p ≤ A.κ p := by rw [gap hi]; exact sub_le_self _ (hp i).le
  have hd : A.dF i = A.dF p + B.b i p * A.S ε p := by rw [gap hi, B.diff]; ring
  have hb := div_le_div_of_nonneg_left (mul_nonneg (B.positive p).le
    (sq_nonneg (A.T i p p))) h' hg
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hb
    (sub_nonneg.mpr (eps_le hp hi))) _) (le_of_eq ?_)
  rw [hd, mass]
  field_simp
  ring

include B hp hε hi hs hz in
private theorem diagonal_sum :
    (1 - ε) * (∑ p, A.dF p * A.T i p p ^ 2 / A.κ p) ≤
    (∑ p, mass A ε i p p) + ε * (∑ p, B.b i p * A.T i p p ^ 2) := by
  have hh := sum_le_sum (s := univ) (fun p _ => diagonal_bound B hp hi hs hz p)
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true] at hh
  have ht := mul_le_mul_of_nonneg_left (trace_bound B hp hε hi hs hz) (B.positive i).le
  rw [mul_div_assoc (A.dF i)] at hh
  linarith only [ht, hh]

include B hi in
private theorem null_coeff {q : Fin n} (hq : 0 < A.S ε q) :
    B.b i q ≤ A.dF i / A.S ε q := by
  apply (le_div_iff₀ hq).mpr
  rw [gap hi, B.diff]
  exact sub_le_self _ (B.positive q).le

include B hp hi hs hz in
private theorem off_coeff (q p : Fin n) (h : q ≠ p) (ht : A.T i p q ≠ 0) :
    B.b q p ≤ A.dF q / A.S ε p + A.dF p / A.S ε q := by
  have hh (a b : Fin n) (ht' : A.T i a b ≠ 0) : i = a ∨ 0 < A.S ε a := by
    rcases (hs a).eq_or_lt with he | he
    · exact .inl (by_contra fun hn => ht' (vanishing hz he.symm hn b))
    exact .inr he
  have hdiv (a b : Fin n) (ha : 0 < A.S ε a) : A.dF b / A.κ a ≤ A.dF b / A.S ε a :=
    div_le_div_of_nonneg_left (B.positive b).le ha (by rw [gap hi]; exact sub_le_self _ (hp i).le)
  rcases hh p q ht with he | he <;>
      rcases hh q p (by rw [B.codazzi i q p]; exact ht) with he' | he'
  · exact (h (he'.symm.trans he)).elim
  · subst p
    rw [hi, div_zero, zero_add, B.symm]
    exact null_coeff B hi he'
  · subst q
    rw [hi, div_zero, add_zero]
    exact null_coeff B hi he
  exact (B.upper q p).trans <| add_le_add (hdiv p q he) (hdiv q p he')

include B hp hi hs hz in
private theorem off_sum :
    (∑ q, ∑ p, B.b q p * A.T i q p ^ 2) + 2 * (∑ p, mass A ε i p p) ≤
    2 * ∑ q, ∑ p, mass A ε i q p := by
  have hpair (q p : Fin n) :
      B.b q p * A.T i q p ^ 2 + (if q = p then 2 * mass A ε i q q else 0) ≤
      mass A ε i q p + mass A ε i p q := by
    by_cases h : q = p
    · subst p; simp [B.diag, two_mul]
    rw [ite_eq_right h, add_zero, B.codazzi i q p]
    unfold mass
    rw [B.codazzi i q p]
    by_cases ht : A.T i p q = 0
    · simp [ht]
    refine le_trans (mul_le_mul_of_nonneg_right (off_coeff B hp hi hs hz q p h ht)
      (sq_nonneg _)) (le_of_eq ?_)
    ring
  have hh := sum_le_sum (s := univ) fun q _ => sum_le_sum (s := univ) fun p _ => hpair q p
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum] at hh
  rw [sum_comm (f := fun q p => mass A ε i p q), ← two_mul] at hh
  exact hh

include B in
private theorem total_upper (i : Fin n) :
    (∑ p, A.secondDerivativeTerm p) ≤ A.secondDerivativeTerm i -
      2 * ∑ p, B.b i p * A.T i p p ^ 2 := by
  have hh (p : Fin n) : A.secondDerivativeTerm p ≤
      (if i = p then A.secondDerivativeTerm i else 0) - 2 * (B.b i p * A.T i p p ^ 2) := by
    by_cases h : i = p
    · subst p; simp [B.diag]
    rw [ite_eq_right h, zero_sub]
    exact B.curvature_upper i p
  simpa only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum] using
    sum_le_sum (s := univ) fun p _ => hh p

include B in
private theorem null_lower (i : Fin n) :
    -(2 * ∑ p, A.dF p * A.T i p p ^ 2 / A.κ p) -
      (∑ q, ∑ p, B.b q p * A.T i q p ^ 2) ≤ A.secondDerivativeTerm i := by
  rw [B.expansion]
  simp_rw [cyclic B _ _ i]
  exact sub_le_sub (B.inverse _) le_rfl

include B hp hε hi hs in
theorem gradient : ∃ Γ, 0 ≤ A.gradientTerm ε i + 2 * A.correction ε i Γ := by
  by_cases h : ∀ q p, A.S ε p = 0 → residual A ε i q p = 0
  · obtain ⟨Γ, hΓ⟩ := attain hi
    refine ⟨Γ, ?_⟩
    rw [hΓ, Frame.gradientTerm]
    have hn : 0 ≤ ∑ q, ∑ p, B.b q p * A.T i q p ^ 2 :=
      sum_nonneg fun q _ => sum_nonneg fun p _ => mul_nonneg (B.nonneg q p) (sq_nonneg _)
    linarith only [diagonal_sum B hp hε hi hs h, off_sum B hp hi hs h,
      mul_le_mul_of_nonneg_left (null_lower B i) (sub_nonneg.mpr (eps_le hp hi)),
      mul_le_mul_of_nonneg_left (total_upper B i) hε.le, mul_nonneg hε.le hn]
  push Not at h
  obtain ⟨q, p, hh, hn⟩ := h
  obtain ⟨Γ, hΓ⟩ := unbounded B hh hn (-A.gradientTerm ε i / 2)
  exact ⟨Γ, by rw [hΓ]; linarith⟩

end SpectralHessian
end ChristoffelMinkowski.Pinching
