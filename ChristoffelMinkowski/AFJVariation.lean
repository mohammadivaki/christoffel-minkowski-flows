module

public import ChristoffelMinkowski.MixedRadii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The integrated comparison for the smooth Christoffel–Minkowski problem

For each of two strictly convex supports the Newton tensor acts on the
other support. Integration by parts turns the pointwise supporting
inequality into equality and gives equality of the traces. We then apply
the Newton tensor of degree two to the two supports and the constant
function. This last step also handles the Christoffel problem of degree one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Matrix
open scoped RealInnerProductSpace
namespace ChristoffelMinkowski.Spherical

open NewtonInequality Homotopy
variable {n k : ℕ}

namespace AFJ

abbrev Test := ℝ × ℝ × ℝ
abbrev first : Test := (1, 0, 0)
abbrev second : Test := (0, 1, 0)
abbrev unit : Test := (0, 0, 1)

/-- The two support functions and the constant function are the only
test functions needed for the integration by parts. The Newton tensor
is evaluated at the first support. -/
structure Variation (B D : WeakLimit.Support (Ambient n) n) (k : ℕ) where
  S : Test →L[ℝ] C(Directions n, ℝ)
  L : Test →L[ℝ] C(Directions n, ℝ)
  N : NewtonTensor S L
  hess : N.SphericalHessian
  frame : N.PrincipalFrame B
  off : ∀ u i j, i ≠ j → N.p u i j = 0
  diag : ∀ u i, N.p u i i = fderiv ℝ (pk k) (B.radii u) (Pi.single i 1)
  left : ∀ u, S first u = B.s u.val
  right : ∀ u, S second u = D.s u.val
  constant : ∀ u, S unit u = 1
  symmetric : ∀ u a b, N.hessian unit u a b = N.hessian unit u b a

/-- Geometric data for a pair of support functions. -/
def NewtonData (n k : ℕ) : Prop :=
  ∀ B D : WeakLimit.Support (Ambient n) n, B.Strict → D.Strict → Nonempty (Variation B D k)

variable {B D : WeakLimit.Support (Ambient n) n}

namespace Variation
variable (A : Variation B D k) (G : Variation D B k)

theorem radial (u : Directions n) :
    A.L first u = k * pk k (B.radii u) :=
  A.N.radial_linearization (A.off u) (A.diag u) first (by
    simp only [A.left]
    exact A.N.support_diagonal A.hess B first A.left A.frame u)

/-- Evaluate the second quadratic form on the principal directions of
the first one. -/
theorem mixed (u : Directions n) :
    A.L second u = fderiv ℝ (pk k) (B.radii u)
      (transition (A.N.frame u) (G.N.frame u) *ᵥ D.radii u) := by
  rw [A.N.principal_linearization (A.off u) (A.diag u)]
  congr 1
  funext i
  let e := A.N.frame u
  let v : Directions n := ⟨e i, by rw [Metric.mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪u.val, v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  have h := A.hess second u v ho
  rw [funext A.right] at h
  have ht : WeakLimit.tangent u v ho = e i := rfl
  have hg := G.frame u v ho
  rw [ht] at hg
  rw [A.right]
  refine (radius_unique h hg).trans ?_
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def difference (u : Directions n) : ℝ := A.L second u - A.L first u

def excess (u : Directions n) : ℝ := A.S first u * A.difference u

theorem difference_cont : Continuous A.difference :=
  (A.L second).continuous.sub (A.L first).continuous

theorem excess_cont : Continuous A.excess := (A.S first).continuous.mul A.difference_cont

include G in
theorem lower (hk : 0 < k) (hkn : k ≤ n) (hB : B.Strict) (hD : D.Strict)
    (u : Directions n) (he : pk k (B.radii u) = pk k (D.radii u)) :
    NewtonInequality.gap 1 (B.radii u) (D.radii u) * pk k (B.radii u) ≤ A.difference u := by
  rw [difference, A.mixed G, A.radial]
  have h := matrix_supporting hk hkn (hB u) (hD u) he
    (transition_stochastic (A.N.frame u) (G.N.frame u))
  linarith

include G in
theorem excess_nonneg (hk : 0 < k) (hkn : k ≤ n) (hB : B.Strict) (hD : D.Strict)
    (he : ∀ u, pk k (B.radii u) = pk k (D.radii u)) (u : Directions n) :
    0 ≤ A.excess u := by
  rw [excess, A.left]
  apply mul_nonneg (B.positive u).le
  exact (mul_nonneg (gap_nonneg (hk.trans_le hkn) (hB u) (hD u)).1
    (pk_pos hkn (hB u)).le).trans (A.lower G hk hkn hB hD u (he u))

theorem integral_excess :
    (∫ u, A.excess u ∂area n) =
      k * pairing (area n) (fun u => D.s u.val) (fun u => pk k (B.radii u)) -
      k * pairing (area n) (fun u => B.s u.val) (fun u => pk k (B.radii u)) := by
  have h (z) : pairing (area n) (A.S first) (A.L z) =
      k * pairing (area n) (A.S z) (fun u => pk k (B.radii u)) :=
    A.N.first_variation A.off A.diag first z (by
      simp only [A.left]
      exact A.N.support_diagonal A.hess B first A.left A.frame)
  have hi (z) : Integrable (fun u => A.S first u * A.L z u) (area n) :=
    integrable_cont _ ((A.S first).continuous.mul (A.L z).continuous)
  simp only [excess, difference, mul_sub]
  rw [integral_sub (hi second) (hi first)]
  change pairing _ _ _ - pairing _ _ _ = _
  rw [h, h, funext A.left, funext A.right]

include A G in
/-- Equality of the order k area densities implies equality of the first
area densities. The supporting remainder vanishes because the two integrated
excesses are nonnegative and have opposite signs. -/
theorem trace_eq (hk : 0 < k) (hkn : k ≤ n) (hB : B.Strict) (hD : D.Strict)
    (he : ∀ u, pk k (B.radii u) = pk k (D.radii u)) (u : Directions n) :
    pk 1 (B.radii u) = pk 1 (D.radii u) := by
  have hpos := A.excess_nonneg G hk hkn hB hD he
  have hneg := G.excess_nonneg A hk hkn hD hB (fun v => (he v).symm)
  have hzero : (∫ u, A.excess u ∂area n) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hpos)
    have h : 0 ≤ ∫ u, G.excess u ∂area n := integral_nonneg hneg
    rw [G.integral_excess] at h
    rw [A.integral_excess]
    simp_rw [he]
    exact sub_nonpos.mpr (sub_nonneg.mp h)
  have hae := (integral_eq_zero_iff_of_nonneg hpos
    (integrable_cont _ A.excess_cont)).mp hzero
  have hz : A.excess u = 0 := congrFun
    ((A.excess_cont.ae_eq_iff_eq (area n) continuous_zero).mp hae) u
  rw [excess, A.left] at hz
  have hdiff := (mul_eq_zero.mp hz).resolve_left (B.positive u).ne'
  obtain ⟨hn, hr⟩ := gap_nonneg (hk.trans_le hkn) (hB u) (hD u)
  have hl := (A.lower G hk hkn hB hD u (he u)).trans_eq hdiff
  exact hr (le_antisymm (nonpos_of_mul_nonpos_left hl (pk_pos hkn (hB u))) hn)

theorem radial_derivative (u : Directions n) :
    A.L first u = fderiv ℝ (pk k) (B.radii u) (B.radii u) := by
  rw [A.N.principal_linearization (A.off u) (A.diag u)]
  congr 1
  funext i
  rw [A.left]
  exact A.N.support_diagonal A.hess B first A.left A.frame u i

section DegreeTwo
variable (U : Variation B D 2) (V : Variation D B 2)

/-- Test the order two linearization against the constant function. -/
theorem integral_two (z : Test) :
    (∫ u, U.L z u ∂area n) =
      ((n : ℝ) - 1) * pairing (area n) (U.S z) (fun u => pk 1 (B.radii u)) := by
  have he : ⇑(U.L unit) = fun u => ((n : ℝ) - (1 : ℕ)) * pk 1 (B.radii u) :=
    funext (U.N.constant_linearization (l := 1) U.off U.diag unit U.constant
      (fun u => U.N.constant_hessian U.hess unit U.constant u (U.symmetric u)))
  have h := U.N.symmetricVariation unit z
  rw [he, pairing_scale] at h
  simpa only [pairing, U.constant, one_mul, Nat.cast_one] using h

/-- With equal traces the sum of the two differences is a squared norm. -/
theorem sum_difference (u : Directions n) (he : pk 1 (B.radii u) = pk 1 (D.radii u)) :
    U.difference u + V.difference u =
      discrepancy (B.radii u) (D.radii u) (U.N.frame u) (V.N.frame u) := by
  rw [discrepancy_eq _ _ _ _ he, difference, difference, U.mixed V, V.mixed U,
    U.radial_derivative, V.radial_derivative]

/-- Integration yields equality of the two forms at every normal.
This argument uses equality of traces alone. -/
theorem equal_forms (he : ∀ u, pk 1 (B.radii u) = pk 1 (D.radii u))
    (u : Directions n) (w : Tangent u) :
    (∑ i, B.radii u i * ⟪U.N.frame u i, w⟫ ^ 2) =
      ∑ i, D.radii u i * ⟪V.N.frame u i, w⟫ ^ 2 := by
  have hi (A : Variation B D 2) (z : Test) := integrable_cont (area n) (A.L z).continuous
  have hj (z : Test) := integrable_cont (area n) (V.L z).continuous
  have hz : (∫ u, U.difference u + V.difference u ∂area n) = 0 := by
    rw [integral_add (integrable_cont _ U.difference_cont) (integrable_cont _ V.difference_cont)]
    unfold difference
    rw [integral_sub (hi U second) (hi U first), integral_sub (hj second) (hj first),
      U.integral_two, U.integral_two, V.integral_two, V.integral_two]
    simp_rw [funext U.left, funext U.right, funext V.left, funext V.right, he]
    ring
  have hc : Continuous (fun u => U.difference u + V.difference u) :=
    U.difference_cont.add V.difference_cont
  have hn : 0 ≤ fun u => U.difference u + V.difference u := fun u =>
    (discrepancy_nonneg _ _ _ _).trans_eq (U.sum_difference V u (he u)).symm
  have hae := (integral_eq_zero_iff_of_nonneg hn (integrable_cont _ hc)).mp hz
  have h := congrFun ((hc.ae_eq_iff_eq (area n) continuous_zero).mp hae) u
  exact forms_eq _ _ _ _ ((U.sum_difference V u (he u)).symm.trans h) w

include U V in
/-- The support difference has zero spherical Hessian plus the difference
times the metric in every unit tangent direction. -/
theorem difference_radius (he : ∀ u, pk 1 (B.radii u) = pk 1 (D.radii u))
    (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) :
    HasRadius u v ho (fun z => D.s z.val - B.s z.val) 0 := by
  have hB := U.frame u v ho
  have hD := V.frame u v ho
  rw [U.equal_forms V he] at hB
  obtain ⟨d, hd, hd'⟩ := hD
  obtain ⟨b, hb, hb'⟩ := hB
  refine ⟨fun t => d t - b t, ?_, (hd'.sub hb').congr_deriv (by ring)⟩
  filter_upwards [hd, hb] with t ht ht'
  exact ht.sub ht'

end DegreeTwo
end Variation
end AFJ
end ChristoffelMinkowski.Spherical
