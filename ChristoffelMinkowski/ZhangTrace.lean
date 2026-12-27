module

public import ChristoffelMinkowski.ZhangSmooth
public import ChristoffelMinkowski.ZhangTracePower
public import ChristoffelMinkowski.ZhangTraceLimit
public import ChristoffelMinkowski.ZhangTraceSpan
import Mathlib.Tactic.Linarith

/-!
# Approximate solutions of the trace equation for even data

On even powers of linear functions the trace equation is triangular.
We start with the constant term, whose solution is a multiple of the
Euclidean norm. Induction on the degree solves the equation on the
polynomial averages of the datum. The right hand sides have a common
Hölder bound and converge pointwise to the prescribed function.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n : ℕ} {α B : ℝ} {p : Directions n → ℝ}

namespace Trace

/-- Smooth even solutions of the trace equation, homogeneous of degree one. -/
def Solvable (F : C(Directions n,ℝ)) : Prop :=
  ∃ g : Ambient n → ℝ, Regular g ∧ (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x) ∧
    ∀ u : Directions n, (hessianMatrix g u.val).trace = F u

theorem Solvable.add {F G : C(Directions n,ℝ)} (hF : Solvable F) (hG : Solvable G) :
    Solvable (F+G) := by
  obtain ⟨f,hf,hs,he⟩ := hF
  obtain ⟨g,hg,ht,hd⟩ := hG
  refine ⟨f+g,hf.add hg,fun x hx => (hs x hx).add (ht x hx),fun u => ?_⟩
  rw [hessian_add hf hg,Matrix.trace_add,he,hd]
  rfl

theorem Solvable.smul {F : C(Directions n,ℝ)} (hF : Solvable F) (a : ℝ) :
    Solvable (a • F) := by
  obtain ⟨f,hf,hs,he⟩ := hF
  refine ⟨a • f,hf.smul a,fun x hx => contDiffAt_const.smul (hs x hx),fun u => ?_⟩
  rw [hessian_smul hf,Matrix.trace_smul,he]
  rfl

/-- The excluded first harmonics are odd. Every diagonal coefficient in
the recursion on even degrees is nonzero for n > 0. -/
theorem solve_polynomial (hn : 0 < n) (i : ℕ) (y : Directions n) :
    Solvable (polynomial i y) := by
  induction i with
  | zero =>
    have hr : Regular (power 0 y.val) := power_regular 0 y.val
    refine ⟨(n : ℝ)⁻¹ • power 0 y.val,hr.smul _,fun x hx =>
      contDiffAt_const.smul (power_smooth _ _ hx),fun u => ?_⟩
    rw [hessian_smul hr,Matrix.trace_smul,trace_zero,smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
    exact (pow_zero _).symm
  | succ i ih =>
    obtain ⟨f,hf,hs,he⟩ := ih
    let m := 2*i
    let A := (1 - (m+2 : ℝ)) * (n + (m+2 : ℝ))
    let D := (m+2 : ℝ) * (m+1 : ℝ)
    have hA : A ≠ 0 := mul_ne_zero
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith) (by positivity)
    have hr : Regular (power (m+2) y.val) := by
      simpa only [Nat.mul_succ] using power_regular (i+1) y.val
    refine ⟨A⁻¹ • (power (m+2) y.val - D • f),(hr.sub (hf.smul D)).smul _,
      fun x hx => contDiffAt_const.smul ((power_smooth _ _ hx).sub
        (contDiffAt_const.smul (hs x hx))),fun u => ?_⟩
    rw [hessian_smul (hr.sub (hf.smul D)),hessian_sub hr (hf.smul D),hessian_smul hf,
      Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
      trace_power,he]
    change A⁻¹ * (A * ⟪u.val,y.val⟫ ^ (m+2) + D * ⟪u.val,y.val⟫ ^ m -
      D * ⟪u.val,y.val⟫ ^ m) = ⟪u.val,y.val⟫ ^ (2*(i+1))
    rw [add_sub_cancel_right,inv_mul_cancel_left₀ hA,Nat.mul_succ]

theorem solve_space (hn : 0 < n) {i : ℕ} {F : C(Directions n,ℝ)} (h : F ∈ space n i) :
    Solvable F := by
  unfold space at h
  induction h using Submodule.span_induction with
  | mem F h =>
    obtain ⟨y,rfl⟩ := h
    exact solve_polynomial hn i y
  | zero =>
    obtain ⟨y⟩ := directions_nonempty n
    simpa using (solve_polynomial hn i y).smul 0
  | add F G _ _ hF hG => exact hF.add hG
  | smul a F _ hF => exact hF.smul a

theorem solve_average (hn : 0 < n) (hp : Continuous p) (i : ℕ) :
    ∃ g : Ambient n → ℝ, Regular g ∧ (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x) ∧
      ∀ u : Directions n, (hessianMatrix g u.val).trace = average i p u := by
  obtain ⟨F,hF,he⟩ := average_mem hp i
  obtain ⟨g,hg,hs,ht⟩ := solve_space hn hF
  exact ⟨g,hg,hs,fun u => (ht u).trans (he u)⟩

end Trace

/-- Approximate solvability at the sphere in the even Hölder class.
The Hölder norm of the traces is bounded independently of i. -/
theorem approximate_trace (hα : 0 < α) (ha : α < 1) (hn : 0 < n)
    (he : Even p) (hB : 0 ≤ B) (hp : Control α B p) :
    ∃ M > 0, ∃ g : ℕ → Ambient n → ℝ, (∀ i, ∃ C, Bound α C (g i)) ∧
      (∀ i, Control α M (fun u : Directions n => (hessianMatrix (g i) u.val).trace)) ∧
      ∀ u : Directions n, Tendsto (fun i => (hessianMatrix (g i) u.val).trace)
        atTop (𝓝 (p u)) := by
  have hc := Trace.continuous_of_control hα hp
  choose g hg hs ht using Trace.solve_average hn hc
  refine ⟨max 1 (max B (B * (4 : ℝ) ^ α)), lt_max_of_lt_left zero_lt_one,g,
    fun i => bound_of_smooth (hg i) (hs i) hα ha,?_,?_⟩
  · intro i
    simp_rw [ht]
    exact Trace.average_control hα hB hp i
  · intro u
    simp_rw [ht]
    exact Trace.average_tendsto he hc hB hp.bound u

end ChristoffelMinkowski.Zhang
