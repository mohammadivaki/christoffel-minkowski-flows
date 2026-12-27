module

public import ChristoffelMinkowski.GuanMaBarrier
public import ChristoffelMinkowski.MatrixSpeed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Variation of the test vector for the least principal radius

In the parallel frame use the vector eⱼ − rγ at parameter r.
We set γⱼ = 0. This restricts the variation to the orthogonal complement
of eⱼ. The component in the direction eⱼ enters through the first
derivative of the lower test.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open Finset hiding diag
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa.Parallel
open Spherical Newton Homotopy Pinching Evolution

variable {n : ℕ} (B : WeakLimit.Support (Ambient n) n) (u : Directions n) (j i p : Fin n)

def pathMatrix (t : ℝ) : Entries n := fun a b => entry B u i a b t

theorem path_initial : pathMatrix B u i 0 = diag (B.radii u) :=
  funext fun a => funext fun b => entry_zero B u i a b

theorem path_smooth : ContDiffAt ℝ ∞ (pathMatrix B u i) 0 :=
  contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => entry_smooth B u i a b

theorem path_differential : HasDerivAt (pathMatrix B u i) (covariant B u i) 0 :=
  hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => entry_deriv B u i a b

theorem spectral (t : ℝ) {P : Pinching.Frame n} (hp : P.κ = B.radii (point B u i t)) :
    Spectral P (pathMatrix B u i t) := by
  let _ : Nonempty (Fin n) := ⟨i⟩
  let w := point B u i t
  let e := basis B w
  let f := OrthonormalBasis.mk (orthonormal B u i t)
    ((orthonormal B u i t).linearIndependent.span_eq_top_of_card_eq_finrank
      (Module.finrank_eq_card_basis e.toBasis).symm).ge
  refine ⟨fun a b => ⟪e a,f b⟫,fun a b => ?_,fun a => ?_,fun a b => ?_⟩
  · have h := e.sum_inner_mul_inner (f a) (f b)
    rw [f.inner_eq_ite] at h
    simpa only [real_inner_comm _ (f a)] using h
  · simpa only [sq,e.norm_eq_one,one_mul] using f.sum_sq_inner_left (e a)
  · rw [hp]
    simpa only [e,f,OrthonormalBasis.coe_mk] using!
      bilinear B w (frame B u i t a) (frame B u i t b)

theorem principal (t : ℝ) : PrincipalMatrix (B.radii (point B u i t)) (pathMatrix B u i t) :=
  (spectral B u i t (P := principalFrame 1 (B.radii (point B u i t)) 0 0 0 0) rfl).principal

theorem symmetric (a b : Fin n) : covariant B u i a b = covariant B u i b a := by
  have he : entry B u i a b = entry B u i b a := by
    funext t
    exact (spectral B u i t (P := principalFrame 1 (B.radii (point B u i t)) 0 0 0 0)
      rfl).symmetric _ _
  rw [← (entry_deriv B u i a b).deriv,he,(entry_deriv B u i b a).deriv]

theorem swap (a b : Fin n) : covariant B u i a b = covariant B u b a i := by
  have h := (B.smooth u).fderiv_right (m := ∞) (by simp)
  simp only [covariant,third]
  rw [h.isSymmSndFDerivAt (by simp) (direction B u i) (direction B u b),
    real_inner_comm (direction B u i) (direction B u b),
    real_inner_comm (direction B u a) (direction B u i),
    real_inner_comm (direction B u a) (direction B u b)]
  ring

theorem interchange (a b : Fin n) : covariant B u i a b = covariant B u a i b := by
  rw [symmetric B u i a b, swap B u i b a, symmetric B u a b i]

theorem variation_nonneg {z : ℝ} {t : ℝ} (hz : ∀ a, z ≤ B.radii (point B u i t) a)
    (γ : Fin n → ℝ) :
    0 ≤ Pinching.test (fun a b => entry B u i a b t - if a = b then z else 0) j γ t := by
  let r := B.radii (point B u i t)
  let P := principalFrame 1 r 0 0 0 0
  obtain ⟨R,hR,_,he⟩ := spectral B u i t (P := P) rfl
  refine Pinching.test_nonneg (R := R) (v := fun a => r a - z) ?_
    (fun p => sub_nonneg.mpr (hz p)) j γ t
  intro a b
  change pathMatrix B u i t a b - _ = _
  rw [he]
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,hR,mul_ite,mul_one,mul_zero]
  rfl

theorem jet_of_smooth {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    Jet f (f 0) (deriv f 0) (twice f) := by
  refine ⟨rfl,deriv f,rfl,?_,((hf.derivWithin (m := ∞) (by simp)).differentiableAt
    (by simp)).hasDerivAt⟩
  have h : ContDiffAt ℝ 1 f 0 := hf.of_le (by simp)
  filter_upwards [h.eventually (by simp)] with r hr
  exact (hr.differentiableAt one_ne_zero).hasDerivAt

variable {f : ℝ → ℝ}

theorem difference_jet (hf : ContDiffAt ℝ ∞ f 0) (h₀ : f 0 = B.radii u j) (a b : Fin n) :
    Jet (fun r => entry B u i a b r - if a = b then f r else 0)
      (if a = b then B.radii u a - B.radii u j else 0)
      (covariant B u i a b - if a = b then deriv f 0 else 0)
      (twice (entry B u i a b) - if a = b then twice f else 0) := by
  have h := jet_of_smooth (entry_smooth B u i a b)
  rw [entry_zero,(entry_deriv B u i a b).deriv] at h
  by_cases hab : a = b
  · simpa only [diag,hab,ite_true,h₀] using h.sub (jet_of_smooth hf)
  · simpa only [diag,hab,ite_false,sub_zero] using h


theorem vary (hf : ContDiffAt ℝ ∞ f 0) (h₀ : f 0 = B.radii u j)
    (hm : ∀ t p, f t ≤ B.radii (point B u i t) p) (γ : Fin n → ℝ) :
    2 * (∑ p, (2 * γ p * (covariant B u i j p - if j = p then deriv f 0 else 0) -
      (γ p)^2 * (B.radii u p - B.radii u j))) ≤ second B u i j - twice f := by
  have hn (r : ℝ) := variation_nonneg B u j i (hm r) γ
  have h₁ := Jet.sum fun p => Jet.scale (γ p) (difference_jet B u j i hf h₀ j p)
  have h₂ := Jet.sum fun p => Jet.sum fun q =>
    Jet.scale (γ p * γ q) (difference_jet B u j i hf h₀ p q)
  have he := ((difference_jet B u j i hf h₀ j j).sub ((Jet.ident.scale 2).mul h₁)).add
    ((Jet.ident.mul Jet.ident).mul h₂)
  simp only [ite_true, sub_self, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add,
    mul_ite, sum_ite_eq, Finset.mem_univ] at he
  have hh := (he.minimum (by simpa only [Pinching.test,ite_true] using hn)).2
  change _ ≤ twice (entry B u i j j) - twice f
  rw [sum_sub_distrib]
  simp_rw [sq, mul_assoc, ← mul_sum] at hh ⊢
  linarith only [hh]

theorem variation (hs : ∀ p, 0 < B.radii u p) (hf : ContDiffAt ℝ ∞ f 0)
    (h₀ : f 0 = B.radii u j) (hm : ∀ t p, f t ≤ B.radii (point B u i t) p) :
    twice f ≤ second B u i j -
      2 * ∑ p ∈ Finset.univ.erase j, (covariant B u j i p)^2 / B.radii u p := by
  let γ := fun p => if j = p then 0 else covariant B u j i p / B.radii u p
  apply le_sub_comm.mp
  refine le_trans ?_ (vary B u j i hf h₀ hm γ)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [← sum_erase_add _ _ (mem_univ j)]
  simp only [show γ j = 0 by simp [γ], mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
    sub_zero, add_zero]
  refine sum_le_sum fun p hp => ?_
  have hn := (mem_erase.mp hp).1.symm
  have h := hs p
  rw [interchange B u i j p, ite_eq_right hn,sub_zero,
    show γ p = _ from ite_eq_right hn]
  have hl := mul_nonneg (sq_nonneg (covariant B u j i p)) (hs j).le
  field_simp
  nlinarith only [hl]

end ChristoffelMinkowski.GuanMa.Parallel
