module

public import ChristoffelMinkowski.LabelFlowCircle
public import ChristoffelMinkowski.ShortPrincipal
public import ChristoffelMinkowski.ShortStateSolver
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Uniqueness for the linearized equation on the sphere

At a spatial maximum the great-circle second derivatives are
nonpositive. The zeroth-order coefficient is the trace of the
principal matrix. We absorb this trace by an exponential weight.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.LabelFlow
open Spherical Spherical.Newton Homotopy Short

variable {n k : ℕ} {u : Directions n} {s f : Ambient n → ℝ} {a : ℝ}
    {A : Directions n → Short.Array n} {α : ℝ≥0} {l M T : ℝ} {w : ℝ → Ambient n → ℝ}

theorem angular_max (h : Linearized k s A) (hf : ContDiffAt ℝ 2 f u.val)
    (hm : ∀ y : Directions n, a * f y.val ≤ a * f u.val) :
    a * angular (A u) f u.val ≤ Short.trace (A u) * (a * f u.val) := by
  obtain ⟨b,c,hb,hc,he⟩ := h.positive u
  rw [he,weighted_angular,weighted_trace,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hn : ⟪b i,b i⟫ = 1 := by rw [hb.orth,ite_eq_left rfl]
  have hu : b i ∈ sphere (0:Ambient n) 1 := by
    rw [mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq,hn,one_pow]
  rw [hn,mul_one,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (form_max hf ⟨_,hu⟩ (hb.normal i) hm) (hc i)

theorem trace_upper (hA : Symbol α l M A) (u : Directions n) :
    Short.trace (A u) < ((n:ℝ) + 1) * M + 1 := by
  have h : Short.trace (A u) ≤ ∑ _ : Fin (n+1), M :=
    Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hA.bound u i i)
  simpa using h.trans_lt (lt_add_one _)

theorem left_time_derivative {q : ℝ → ℝ} {d t : ℝ} (ht : t ∈ Ioc 0 T)
    (hd : HasDerivWithinAt q d (Icc 0 T) t) (hm : ∀ r ∈ Icc 0 T, q r ≤ q t) :
    0 ≤ d := by
  have hp : IsLocalMaxOn q (Icc 0 T) t := eventually_of_mem self_mem_nhdsWithin hm
  have hh := hp.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_openSegment_subset
      ((convex_Icc 0 T).openSegment_subset ⟨ht.1.le,ht.2⟩ ⟨le_rfl,ht.1.le.trans ht.2⟩))
  change (0 - t) * d ≤ 0 at hh
  by_contra! h
  exact hh.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr ht.1) h)

theorem signed_linear_bound (h : Linearized k s A) (hA : Symbol α l M A) (hT : 0 < T)
    (w0 : ∀ u : Directions n, w 0 u.val = 0)
    (spatial : ∀ t : Icc (0:ℝ) T, ∀ u : Directions n, ContDiffAt ℝ 2 (w t) u.val)
    (hw : Continuous (fun p : Directions n × Icc (0:ℝ) T => w p.2 p.1.val))
    (rate : ∀ u : Directions n, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (fun r => w r u.val)
      (angular (A u) (w t) u.val) (Icc 0 T) t)
    (a : ℝ) (t : Icc (0:ℝ) T) (u : Directions n) : a * w t u.val ≤ 0 := by
  let C := ((n:ℝ) + 1) * M + 1
  let H := fun p : Directions n × Icc (0:ℝ) T =>
    Real.exp (-C * p.2) * (a * w p.2 p.1.val)
  have hc : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtypeVal.comp continuous_snd))).mul (continuous_const.mul hw)
  obtain ⟨⟨y,r⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (Directions n × Icc (0:ℝ) T)).Nonempty from ⟨(u,⟨0,le_rfl,hT.le⟩),mem_univ _⟩)
    hc.continuousOn
  by_contra! hpos
  have hm' : 0 < H (y,r) :=
    (mul_pos (Real.exp_pos _) hpos).trans_le (hm (mem_univ (u,t)))
  have hr : 0 < (r:ℝ) := by
    rcases r.prop.1.eq_or_lt with he | he
    · simp [H,← he,w0] at hm'
    exact he
  have hw' : 0 < a * w r y.val := pos_of_mul_pos_right hm' (Real.exp_pos _).le
  have hmax (v : Directions n) : a * w r v.val ≤ a * w r y.val :=
    le_of_mul_le_mul_left (hm (mem_univ (v,r))) (Real.exp_pos _)
  have hb : a * angular (A y) (w r) y.val < C * (a * w r y.val) :=
    (angular_max h (spatial r y) hmax).trans_lt
      (mul_lt_mul_of_pos_right (trace_upper hA y) hw')
  have hd := ((hasDerivAt_id' (r:ℝ)).const_mul (-C)).exp
  rw [mul_one] at hd
  have hs := hd.hasDerivWithinAt.mul ((rate y r).const_mul a)
  have hn := left_time_derivative ⟨hr,r.prop.2⟩ hs
    (fun s hs => hm (mem_univ (y,⟨s,hs⟩)))
  linarith only [hn,mul_lt_mul_of_pos_left hb (Real.exp_pos (-C * r))]

/-- Uniqueness for the homogeneous linearized support equation with zero initial data. -/
theorem sphere_unique (h : Linearized k s A) (hA : Symbol α l M A) (hT : 0 < T)
    (w0 : ∀ u : Directions n, w 0 u.val = 0)
    (spatial : ∀ t : Icc (0:ℝ) T, ∀ u : Directions n, ContDiffAt ℝ 2 (w t) u.val)
    (hw : Continuous (fun p : Directions n × Icc (0:ℝ) T => w p.2 p.1.val))
    (rate : ∀ u : Directions n, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (fun r => w r u.val)
      (angular (A u) (w t) u.val) (Icc 0 T) t) :
    ∀ t : Icc (0:ℝ) T, ∀ u : Directions n, w t u.val = 0 := by
  intro t u
  have hh (a) := signed_linear_bound h hA hT w0 spatial hw rate a t u
  linarith [hh 1,hh (-1)]

end ChristoffelMinkowski.LabelFlow
