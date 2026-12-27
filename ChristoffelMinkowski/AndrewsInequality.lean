module

public import ChristoffelMinkowski.SpectralDecomposition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Andrews' gradient inequality in Proposition 3.1

We apply the second derivative formula to the quotient speed in (1.8).
The two scalar concavity inequalities yield the sign and upper bound for
each off-diagonal coefficient, also when the principal curvatures agree.
The Codazzi equation and symmetry of the second fundamental form then
give the sign in (3.1).
-/

@[expose] public section
noncomputable section

open Finset
namespace ChristoffelMinkowski.Pinching
open Evolution Spectral

variable {n k : ℕ} {P : Frame n} {F : Entries n → ℝ}
    (S : SpeedDerivatives P F)
    (hF : ∀ (Q : Frame n) (M : Entries n), Spectral Q M → F M = curvatureSpeed k Q.κ)
    (hk : 0 < k) (hkn : k ≤ n) (hp : ∀ i, 0 < P.κ i)
    (hD : S.D ≠ 0) (hd : ∀ i, P.dF i = fderiv ℝ (curvatureSpeed k) P.κ (Pi.single i 1))

include hd hk hkn hp in
private theorem dF_eq {p q : Fin n} (he : P.κ p = P.κ q) : P.dF p = P.dF q := by
  rw [hd, hd]
  exact le_antisymm (curvature_derivative_anti hk hkn hp _ _ he.ge)
    (curvature_derivative_anti hk hkn hp _ _ he.le)

private theorem divided_bound {x y a b c : ℝ} (hx : 0 < x) (h : x < y)
    (hab : b ≤ a) (hw : a * x ^ 2 ≤ b * y ^ 2) (he : c * (y - x) = a - b) :
    0 ≤ c ∧ c ≤ a / y + b / x := by
  have hy := hx.trans h
  constructor
  · exact nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hab).trans_eq he.symm) (sub_pos.mpr h)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  rw [he]
  field_simp
  nlinarith only [hw]

private theorem pair_sum (p q : Fin n) (hpq : p ≠ q) :
    (∑ i, P.dF i * ((Pi.single p (1 : ℝ) - Pi.single q (1 : ℝ) : Fin n → ℝ) i) ^ 2 / P.κ i) =
      P.dF p / P.κ p + P.dF q / P.κ q := by
  let v : Fin n → ℝ := Pi.single p 1 - Pi.single q 1
  have hh (i : Fin n) : P.dF i * (v i)^2 / P.κ i =
      (if p = i then P.dF p / P.κ p else 0) + (if q = i then P.dF q / P.κ q else 0) := by
    by_cases h : p = i
    · subst i; simp [v, hpq, Ne.symm hpq]
    by_cases h' : q = i
    · subst i; simp [v, hpq, Ne.symm hpq]
    simp [v, h, h', Ne.symm h, Ne.symm h']
  change (∑ i, P.dF i * (v i)^2 / P.κ i) = _
  simp [hh, sum_add_distrib]

include hF hk hkn hp hD hd in
theorem divided_difference (p q : Fin n) :
    dividedDifference S p q * (P.κ q - P.κ p) = P.dF p - P.dF q := by
  by_cases he : P.κ p = P.κ q
  · rw [dF_eq hk hkn hp hd he, he, sub_self, sub_self, mul_zero]
  exact edge_distinct S hF hp hD (fun hh => he (congrArg P.κ hh)) he

include hF hk hkn hp hD hd in
theorem divided_ineq (p q : Fin n) :
    0 ≤ dividedDifference S p q ∧ dividedDifference S p q ≤ P.dF p / P.κ q + P.dF q / P.κ p := by
  have hh (i j : Fin n) (h : P.κ i < P.κ j) :
      0 ≤ dividedDifference S i j ∧ dividedDifference S i j ≤
          P.dF i / P.κ j + P.dF j / P.κ i := by
    refine divided_bound (hp i) h ?_ ?_ (divided_difference S hF hk hkn hp hD hd i j)
    · rw [hd, hd]; exact curvature_derivative_anti hk hkn hp i j h.le
    rw [hd, hd]
    exact curvature_derivative_weighted hk hkn hp i j h.le
  rcases lt_trichotomy (P.κ p) (P.κ q) with h | h | h
  · exact hh _ _ h
  · by_cases he : p = q
    · subst q
      rw [dividedDifference_zero]
      have hp' : 0 ≤ P.dF p / P.κ p := by
        rw [hd]; exact (div_pos (curvature_elliptic hk hkn hp p) (hp p)).le
      exact ⟨le_rfl, add_nonneg hp' hp'⟩
    let v : Fin n → ℝ := Pi.single p 1 - Pi.single q 1
    have hc := curvature_concave hk hkn hp v
    have hi := curvature_inverse_concave hk hkn hp v
    simp_rw [← hd] at hi
    rw [pair_sum p q he, h] at hi
    rw [dividedDifference, edge_equal S hF hp hD he h, h]
    exact ⟨div_nonneg (neg_nonneg.mpr hc) (by norm_num), by unfold v at hi; linarith only [hi]⟩
  rw [dividedDifference_symm, add_comm]
  exact hh _ _ h

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : ℝ → X → Frame n} {t T : ℝ} {x : X} {f : E → ℝ} {z ν : X → E}

namespace Coordinates

variable (C : Coordinates k A t x f z ν)

include C in
theorem symmetric (p q m : Fin n) : (A t x).T p q m = (A t x).T q p m := by
  have hh := hasDerivAt_pi.mp (hasDerivAt_pi.mp (C.spatial m) p) q
  have hh' := hasDerivAt_pi.mp (hasDerivAt_pi.mp (C.spatial m) q) p
  apply hh.unique
  exact hh'.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun r =>
    ((C.D m).spectral r).symmetric p q

def spectralHessian (hk : 0 < k) (hkn : k ≤ n) (hp : ∀ i, 0 < (A t x).κ i) :
    SpectralHessian (A t x) := by
  have hd := speed_differential C.S C.diagonal hp
  have hpos (i) : 0 < (A t x).dF i := by rw [hd]; exact curvature_elliptic hk hkn hp _
  have hD : C.S.D ≠ 0 := by
    let i : Fin n := ⟨0, hk.trans_le hkn⟩
    intro he
    have hh := C.S.diagonal (diagonalMatrix (Pi.single i 1))
    simp [he, diagonalMatrix, Pi.single_apply, mul_ite, (hpos i).ne] at hh
  have hineq := divided_ineq C.S C.spectral hk hkn hp hD hd
  refine {
    D := diagonalHessian k (A t x).κ
    b := dividedDifference C.S
    positive := hpos
    diag := dividedDifference_zero C.S
    symm := dividedDifference_symm C.S
    nonneg := fun p q => (hineq p q).1
    upper := fun p q => (hineq p q).2
    diff := divided_difference C.S C.spectral hk hkn hp hD hd
    concave := curvature_concave hk hkn hp
    inverse := ?_
    expansion := ?_
    swap := C.symmetric
    codazzi := C.C.codazzi }
  · simp_rw [hd]
    exact curvature_inverse_concave hk hkn hp
  intro m
  have hh := hessian_expansion C.S C.spectral hp hD (M := fun p q => (A t x).T p q m)
    (fun p q => C.symmetric p q m)
  rw [C.S.components] at hh
  exact hh

end Coordinates

theorem andrews_inequality {z ν : ℝ → X → E} (hk : 0 < k) (hkn : k ≤ n)
    (hκ : ∀ t ∈ Set.Ioo 0 T, ∀ x j, 0 < (A t x).κ j)
    (hc : ∀ t ∈ Set.Ioo 0 T, ∀ x, Nonempty (Coordinates k A t x f (z t) (ν t))) :
    AndrewsInequality A T := by
  intro ε hε t ht x i hi hs δ hδ
  obtain ⟨C⟩ := hc t ht x
  obtain ⟨Γ, hΓ⟩ := (C.spectralHessian hk hkn (hκ t ht x)).gradient (hκ t ht x) hε hi hs
  exact ⟨Γ, (neg_lt_zero.mpr hδ).trans_le hΓ⟩

end ChristoffelMinkowski.Pinching
