module

public import ChristoffelMinkowski.GuanMaTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Differentiating the inverse of the support Hessian

We differentiate the identity A A⁻¹ = I twice along a curve of matrices.
Only A(0) has to be positive diagonal. The second derivative uses the
first derivatives of all entries but only the second derivative of the
diagonal entry under consideration.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace ChristoffelMinkowski.GuanMa.Inverse

variable {n : ℕ}

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {A : ℝ → Sq n} {r : Fin n → ℝ}

def SmoothAt (A : ℝ → Sq n) : Prop :=
  ∀ i p, ContDiffAt ℝ ∞ (fun t => A t i p) 0

def first (A : ℝ → Sq n) (i p : Fin n) : ℝ := deriv (fun t => A t i p) 0

def second (A : ℝ → Sq n) (i p : Fin n) : ℝ := twice (fun t => A t i p)

theorem det_smooth (h : SmoothAt A) : ContDiffAt ℝ ∞ (fun t => (A t).det) 0 := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h (σ i) i)

theorem inv_smooth (h : SmoothAt A) (hn : (A 0).det ≠ 0) : SmoothAt A⁻¹ := by
  intro i j
  simp only [Pi.inv_apply, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((det_smooth h).inv hn).mul (det_smooth ?_)
  intro p q
  simp only [Matrix.updateRow_apply]
  by_cases hp : p = j
  · simp only [hp,ite_true]; exact contDiffAt_const
  · simp only [ite_eq_right hp]; exact h p q

theorem det_ne (hr : ∀ i, 0 < r i) (h₀ : A 0 = diagonal r) : (A 0).det ≠ 0 := by
  rw [h₀, det_diagonal]
  exact (Finset.prod_pos fun i _ => hr i).ne'

theorem inv_zero (hr : ∀ i, 0 < r i) (h₀ : A 0 = diagonal r) :
    A⁻¹ 0 = diagonal r⁻¹ := by
  rw [Pi.inv_apply, h₀]
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  simpa only [Pi.inv_apply, mul_inv_cancel₀ (hr _).ne'] using
    (diagonal_one (n := Fin n) (α := ℝ))

private theorem first_near {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (deriv f t) t := by
  filter_upwards [(h.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with t ht
  exact (ht.differentiableAt one_ne_zero).hasDerivAt

private theorem next {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) :
    HasDerivAt (deriv f) (twice f) 0 :=
  ((h.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt

private theorem product {U : ℝ → Sq n} (hA : SmoothAt A) (hU : SmoothAt U)
    (hid : ∀ᶠ t in 𝓝 (0 : ℝ), A t * U t = 1) (i j : Fin n) :
    (∑ p, (first A i p * U 0 p j + A 0 i p * first U p j)) = 0 ∧
    (∑ p, (second A i p * U 0 p j + 2 * first A i p * first U p j +
      A 0 i p * second U p j)) = 0 := by
  let a := fun p (t : ℝ) => A t i p
  let b := fun p (t : ℝ) => U t p j
  let d := fun t => ∑ p, (deriv (a p) t * b p t + a p t * deriv (b p) t)
  have he : (fun t => ∑ p, a p t * b p t) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : Sq n) i j := by
    filter_upwards [hid] with t ht
    change (A t * U t) i j = _
    rw [ht]
  have hz : d =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    have h₁ := eventually_all.mpr fun p => first_near (hA i p)
    have h₂ := eventually_all.mpr fun p => first_near (hU p j)
    filter_upwards [h₁,h₂,he.eventuallyEq_nhds] with t ht hu h
    have hd : HasDerivAt (fun t => ∑ p, a p t * b p t) (d t) t :=
      HasDerivAt.fun_sum fun p _ => (ht p).mul (hu p)
    exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h)
  refine ⟨hz.self_of_nhds,?_⟩
  have hd (p) : HasDerivAt (fun t => deriv (a p) t * b p t + a p t * deriv (b p) t)
      (second A i p * U 0 p j + 2 * first A i p * first U p j + A 0 i p * second U p j) 0 := by
    have hx := (first_near (hA i p)).self_of_nhds
    have hy := (first_near (hU p j)).self_of_nhds
    refine (((next (hA i p)).mul hy).add (hx.mul (next (hU p j)))).congr_deriv ?_
    unfold first second
    ring
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun p _ => hd p).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hz)

theorem first_inv (hA : SmoothAt A) (hr : ∀ i, 0 < r i) (h₀ : A 0 = diagonal r)
    (i j : Fin n) : first A⁻¹ i j = -first A i j / (r i * r j) := by
  have h := det_ne hr h₀
  have hh := (product hA (inv_smooth hA h)
    (((det_smooth hA).continuousAt.eventually_ne h).mono
      fun t ht => mul_nonsing_inv (A t) (isUnit_iff_ne_zero.mpr ht)) i j).1
  rw [inv_zero hr h₀,h₀] at hh
  simp only [diagonal_apply,Pi.inv_apply,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
  have hi := hr i
  have hj := hr j
  field_simp at hh ⊢
  linarith

/-- The diagonal second derivative of A⁻¹ at a positive diagonal matrix.
Symmetry is required only of the first derivative. -/
theorem second_inv (hA : SmoothAt A) (hr : ∀ i, 0 < r i) (h₀ : A 0 = diagonal r)
    (hs : ∀ i j, first A i j = first A j i) (i : Fin n) :
    second A⁻¹ i i =
      (2 * ∑ p, (first A i p)^2 / r p - second A i i) / (r i)^2 := by
  have h := det_ne hr h₀
  have hh := (product hA (inv_smooth hA h)
    (((det_smooth hA).continuousAt.eventually_ne h).mono
      fun t ht => mul_nonsing_inv (A t) (isUnit_iff_ne_zero.mpr ht)) i i).2
  rw [inv_zero hr h₀,h₀] at hh
  simp only [diagonal_apply,Pi.inv_apply,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
  have hi := hr i
  have he : (∑ p, 2 * first A i p * first A⁻¹ p i) =
      -(2 * ∑ p, (first A i p)^2 / r p) / r i := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [first_inv hA hr h₀,hs p i]
    ring
  rw [he] at hh
  field_simp at hh ⊢
  linarith

end ChristoffelMinkowski.GuanMa.Inverse
