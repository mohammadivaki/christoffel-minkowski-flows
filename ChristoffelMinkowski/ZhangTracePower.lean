module

public import ChristoffelMinkowski.ZhangBasic
import TauCeti.Analysis.Calculus.FDeriv.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The trace on powers of a linear function

We use the extension homogeneous of degree one. The Euclidean trace
of its Hessian on the sphere is the sum of a multiple of the original
power and a multiple of the power two degrees lower. The first
coefficient is nonzero for even powers in positive dimension.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang.Trace

open Spherical TauCeti.PDE

variable {n : ℕ} {x : Ambient n}

/-- The restriction of a linear functional to the unit sphere, extended
as a constant on each positive ray. -/
def q (y x : Ambient n) := ⟪x,y⟫ / ‖x‖

def power (m : ℕ) (y x : Ambient n) := ‖x‖ * q y x ^ m

theorem power_smooth (m : ℕ) (y : Ambient n) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (power m y) x := by
  have hn := contDiffAt_norm ℝ (n := ∞) hx
  have hq : ContDiffAt ℝ ∞ (q y) x :=
    (contDiffAt_id.inner ℝ contDiffAt_const).div hn (norm_ne_zero_iff.mpr hx)
  exact hn.mul (hq.pow m)

theorem power_regular (m : ℕ) (y : Ambient n) : Regular (power (2*m) y) := by
  refine ⟨fun x => ?_,fun a ha x => ?_,fun x hx => (power_smooth _ _ hx).of_le (by simp)⟩
  · simp [power,q,inner_neg_left,neg_div,pow_mul]
  · rcases ha.eq_or_lt with rfl | ha
    · simp [power]
    have h : q y (a • x) = q y x := by
      rw [q,q,norm_smul,Real.norm_of_nonneg ha.le,real_inner_smul_left,
        mul_div_mul_left _ _ ha.ne']
    rw [power,power,h,norm_smul,Real.norm_of_nonneg ha.le,mul_assoc]

private theorem norm_along (hx : x ≠ 0) (v : Ambient n) :
    HasDerivAt (fun t : ℝ => ‖x + t • v‖) (q v x) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  simpa only [zero_smul,add_zero,q] using h.norm (by simpa)

private theorem q_along (hx : x ≠ 0) (v y : Ambient n) :
    HasDerivAt (fun t : ℝ => q y (x + t • v))
      ((⟪v,y⟫ - q y x * q v x) / ‖x‖) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  refine (((h.inner ℝ (hasDerivAt_const _ y)).fun_div (norm_along hx v)
    (by simpa)).congr_deriv ?_)
  simp only [zero_smul,add_zero,inner_zero_right,zero_add,q]
  have h₀ := norm_ne_zero_iff.mpr hx
  field_simp

private theorem first (m : ℕ) (hx : x ≠ 0) (y v : Ambient n) :
    fderiv ℝ (power (m+1) y) x v =
      (1 - (m+1 : ℝ)) * q y x ^ (m+1) * q v x + (m+1 : ℝ) * q y x ^ m * ⟪v,y⟫ := by
  apply (Newton.along (power_smooth _ _ hx) v).unique
  refine ((norm_along hx v).mul ((q_along hx v y).fun_pow (m+1))).congr_deriv ?_
  simp only [zero_smul,add_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  have h₀ := norm_ne_zero_iff.mpr hx
  field_simp
  ring

private theorem second_along (m : ℕ) (hx : x ≠ 0) (y v : Ambient n) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (power m y) (x + t • v) v)
      (fderiv ℝ (fderiv ℝ (power m y)) x v v) 0 := by
  simpa only [map_zero,add_zero] using!
    (Newton.along ((power_smooth m y hx).fderiv_right (m := ∞) (by simp)) v).clm_apply
      (hasDerivAt_const (0 : ℝ) v)

private theorem second_zero (u : Directions n) (y v : Ambient n) :
    fderiv ℝ (fderiv ℝ (power 0 y)) u.val v v = ‖v‖ ^ 2 - ⟪v,u.val⟫ ^ 2 := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc : ContinuousAt (fun t : ℝ => u.val + t • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  apply (second_along 0 hu y v).unique
  refine ((q_along hu v v).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp [q,real_inner_comm u.val v,sq]
  filter_upwards [hc.eventually_ne (show u.val + (0 : ℝ) • v ≠ 0 by simpa)] with t ht
  apply (Newton.along (power_smooth _ _ ht) v).unique
  simpa only [power,pow_zero,mul_one] using norm_along ht v

private theorem second (m : ℕ) (u : Directions n) (y v : Ambient n) :
    fderiv ℝ (fderiv ℝ (power (m+2) y)) u.val v v =
      (1 - (m+2 : ℝ)) * ⟪u.val,y⟫ ^ (m+2) * (‖v‖ ^ 2 - ⟪v,u.val⟫ ^ 2) +
      (m+2 : ℝ) * (m+1 : ℝ) * ⟪u.val,y⟫ ^ m * ⟪v,y - ⟪u.val,y⟫ • u.val⟫ ^ 2 := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc : ContinuousAt (fun t : ℝ => u.val + t • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have ha := q_along hu v y
  have hb := q_along hu v v
  have hd := ((((ha.fun_pow (m+2)).const_mul (1 - (m+2 : ℝ))).mul hb).add
    (((ha.fun_pow (m+1)).const_mul (m+2 : ℝ)).mul_const ⟪v,y⟫))
  apply (second_along (m+2) hu y v).unique
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [zero_smul,add_zero,q,norm_eq_of_mem_sphere,div_one,
      real_inner_self_eq_norm_sq,real_inner_comm u.val v,inner_sub_right,real_inner_smul_right,
      Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_succ_sub_one,
      pow_succ]
    ring
  filter_upwards [hc.eventually_ne (show u.val + (0 : ℝ) • v ≠ 0 by simpa)] with t ht
  simpa only [Pi.add_apply,Pi.mul_apply,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using first (m+1) ht y v

private theorem trace_sum (f : Ambient n → ℝ) (x : Ambient n) :
    (hessianMatrix f x).trace =
      ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin (n+1)) ℝ i)
        (EuclideanSpace.basisFun (Fin (n+1)) ℝ i) := by
  simp only [Matrix.trace, Matrix.diag_apply,hessianMatrix_apply,EuclideanSpace.basisFun_apply]

theorem trace_zero (u : Directions n) (y : Ambient n) :
    (hessianMatrix (power 0 y) u.val).trace = n := by
  rw [trace_sum]
  simp only [second_zero,OrthonormalBasis.norm_eq_one,one_pow,Finset.sum_sub_distrib,
    OrthonormalBasis.sum_sq_inner_right,norm_eq_of_mem_sphere,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem trace_power (m : ℕ) (u y : Directions n) :
    (hessianMatrix (power (m+2) y.val) u.val).trace =
      (1 - (m+2 : ℝ)) * (n + (m+2 : ℝ)) * ⟪u.val,y.val⟫ ^ (m+2) +
      (m+2 : ℝ) * (m+1 : ℝ) * ⟪u.val,y.val⟫ ^ m := by
  rw [trace_sum]
  simp only [second,OrthonormalBasis.norm_eq_one,one_pow,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_sub_distrib,OrthonormalBasis.sum_sq_inner_right,
    norm_eq_of_mem_sphere,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm u.val y.val,norm_smul,
    Real.norm_eq_abs,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,mul_one,mul_one,sq_abs,pow_add]
  ring

end ChristoffelMinkowski.Zhang.Trace
