module

public import ChristoffelMinkowski.ShortLinear
public import ChristoffelMinkowski.ShortShape
public import TauCeti.Analysis.Holder.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Solving for the support function and the matrix of radii

We compose the angular solution operator with pointwise projection onto
the tangent spaces. The resulting operator has the same uniformity in
the initial data and in the length of the time interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem static_holder (hα : 0 < α) (hα₁ : α ≤ 1) (T : ℝ) (f : Directions n → E)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, ‖f x‖ ≤ A) (hb : ∀ x y, dist (f x) (f y) ≤ B * dist x y) :
    ∃ F : Field n α T E, (∀ p, F p = f p.val.space) ∧ ‖F‖ ≤ A + (2 * A + B) := by
  apply holder_of_bounds hα (fun p : Cyl (Directions n) T => f p.val.space)
    hA (by positivity) (fun _ => ha _)
  intro p q
  refine power_bound hα₁ (by positivity) dist_nonneg ?_ ?_
  · exact (dist_le_norm_add_norm _ _).trans (by linarith [ha p.val.space,ha q.val.space])
  · exact (hb _ _).trans (mul_le_mul (le_add_of_nonneg_left (by positivity))
      (dist_space_le _ _) dist_nonneg (by positivity))

theorem smooth_sphere_bound {f : Ambient n → E}
    (hf : ∀ x : Directions n, ContDiffAt ℝ ∞ f x.val) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ (∀ x : Directions n, ‖f x.val‖ ≤ A) ∧
      ∀ x y : Directions n, dist (f x.val) (f y.val) ≤ B * dist x y := by
  have hc : IsCompact (sphere (0 : Ambient n) 1) := isCompact_sphere _ _
  have hs : ContinuousOn f (sphere (0 : Ambient n) 1) :=
    fun x hx => (hf ⟨x,hx⟩).continuousAt.continuousWithinAt
  have hl : LocallyLipschitzOn (sphere (0 : Ambient n) 1) f := by
    intro x hx
    obtain ⟨K,s,hm,hk⟩ := ((hf ⟨x,hx⟩).of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hm,hk⟩
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hs
  obtain ⟨B,hB⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hl
  refine ⟨max A 1,B+1,zero_lt_one.trans_le (le_max_right _ _),by positivity,
    fun x => (hA x x.property).trans (le_max_left _ _),fun x y => ?_⟩
  exact (hB.dist_le_mul _ x.property _ y.property).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

theorem static_smooth (hα : 0 < α) (hα₁ : α ≤ 1) {f : Ambient n → E}
    (hf : ∀ x : Directions n, ContDiffAt ℝ ∞ f x.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ F : Field n α T E,
      (∀ p, F p = f p.val.space.val) ∧ ‖F‖ ≤ C := by
  obtain ⟨A,B,hA,hB,ha,hb⟩ := smooth_sphere_bound hf
  exact ⟨A + (2 * A + B),by positivity,fun T =>
    static_holder hα hα₁ T (fun x => f x.val) hA.le hB.le ha hb⟩

abbrev States (n : ℕ) (α : ℝ≥0) (T : ℝ) := Field n α T (State n)
abbrev Response (n : ℕ) (α : ℝ≥0) (T : ℝ) := Round n α T →L[ℝ] States n α T

structure Solves (A : Directions n → Array n) (W : Response n α T) : Prop where
  solve : ∀ f, ∃ w : ℝ → Ambient n → ℝ,
    w 0 = 0 ∧ (∀ t, ContDiff ℝ 2 (w t)) ∧ ∀ (x : Directions n) (t : Icc (0:ℝ) T),
      W f (slabMk x t) = variation (w t) x.val ∧
      HasDerivWithinAt (fun s => w s x.val)
        (angular (A x) (w t) x.val + f (slabMk x t)) (Icc 0 T) t

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

attribute [local semireducible] TauCeti.ParabolicC2HolderSpace

set_option maxHeartbeats 600000 in
theorem state_solver (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) (hl : 0 < l) (hM : 0 ≤ M) :
    ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧ ∀ {T} (_ : 0 < T), T ≤ τ → ∀ A : Directions n → Array n,
      Symbol α l M A → ∃ W : Response n α T, ‖W‖ ≤ K ∧ Solves A W := by
  obtain ⟨τ,K,hτ,hK,hS⟩ := sphere_solver n hα hα₁ hl hM
  obtain ⟨B,hB,hJ⟩ := projected_jet n hα hα₁.le
  obtain ⟨C,hC,hE⟩ := static_smooth hα hα₁.le
    (f := embed (n := n)) fun _ => (embed_smooth n).contDiffAt
  refine ⟨τ,C * (B * K),hτ,by positivity,?_⟩
  intro T hT ht A ha
  obtain ⟨S,hs,h⟩ := hS hT ht A ha
  obtain ⟨J,hj,hj'⟩ := hJ hT
  obtain ⟨D,hd,hd'⟩ := hE T
  let L : Field n α T (Derivatives n) →L[ℝ] States n α T :=
    (ContinuousLinearMap.id ℝ (Derivatives n →L[ℝ] State n)).compHolder₂ D
  have hL : ‖L‖ ≤ C := L.opNorm_le_bound hC.le (fun f =>
    (ContinuousLinearMap.norm_id_compHolder₂_apply_le D f).trans
      (mul_le_mul_of_nonneg_right hd' (norm_nonneg _)))
  refine ⟨L.comp (J.comp S), (L.opNorm_comp_le _).trans (mul_le_mul hL
    ((J.opNorm_comp_le _).trans (mul_le_mul hj hs (norm_nonneg _) hB.le))
    (norm_nonneg _) hC.le), ⟨fun f => ?_⟩⟩
  refine ⟨solution (S f),solution_initial (h f).1,solution_spatial _,fun x t => ⟨?_,(h f).2 x t⟩⟩
  simp only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.id_apply,hd,space_slabMk,hj',variation]

end ChristoffelMinkowski.Short

