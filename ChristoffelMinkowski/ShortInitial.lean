module

public import ChristoffelMinkowski.ShortStateSolver
public import ChristoffelMinkowski.ShortPrincipal
public import ChristoffelMinkowski.LabelFlowInitial
public import ChristoffelMinkowski.FamilyEstimates

/-!
# Uniform Hölder bounds for the initial support function

We use the estimates on a fixed annulus to control the initial matrix
of radii and the variation in the direction of the initial local speed.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T c C : ℝ} {n k : ℕ} {s f : Ambient n → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def belt (n : ℕ) := {x : Ambient n | ‖x‖ ∈ Icc (1/2:ℝ) 2}

theorem in_belt (u : Directions n) : u.val ∈ belt n := by
  simp only [belt,mem_ofPred_eq,norm_eq_of_mem_sphere,mem_Icc]
  norm_num

theorem belt_lip {g : Ambient n → E} (hC : 0 ≤ C)
    (hs : ∀ x ∈ belt n, DifferentiableAt ℝ g x)
    (hb : ∀ x ∈ belt n, ‖g x‖ ≤ C) (hd : ∀ x ∈ belt n, ‖fderiv ℝ g x‖ ≤ C)
    (u v : Directions n) : dist (g u.val) (g v.val) ≤ 4 * C * dist u v := by
  rcases le_or_gt (1/2:ℝ) (dist u v) with h|h
  · have hh := dist_le_norm_add_norm (g u.val) (g v.val)
    linarith [hb u.val (in_belt u),hb v.val (in_belt v),mul_le_mul_of_nonneg_left h hC]
  have hsub : closedBall u.val (1/2) ⊆ belt n := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    have hh := (abs_norm_sub_norm_le x u.val).trans hx
    rw [norm_eq_of_mem_sphere,abs_le] at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have he : v.val ∈ closedBall u.val (1/2) := mem_closedBall.mpr ((dist_comm _ _).trans_le h.le)
  have hh := (convex_closedBall u.val (1/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => hs x (hsub hx)) (fun x hx => hd x (hsub hx)) he
    (mem_closedBall_self (by norm_num))
  rw [← dist_eq_norm,← dist_eq_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

structure ThreeBounds (C : ℝ) (s : Ambient n → ℝ) : Prop where
  smooth : ∀ x ∈ belt n, ContDiffAt ℝ ∞ s x
  bound : ∀ m : ℕ, m ≤ 3 → ∀ x ∈ belt n, ‖iteratedFDeriv ℝ m s x‖ ≤ C

theorem ThreeBounds.sphere (h : ThreeBounds C s) : Newton.Smooth s :=
  fun x => h.smooth _ (in_belt x)

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

theorem ThreeBounds.rates (h : ThreeBounds C s) (x : Ambient n) (hx : x ∈ belt n) :
    ‖s x‖ ≤ C ∧ ‖fderiv ℝ s x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ s) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ s)) x‖ ≤ C := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using h.bound 0 (by decide) x hx
  · simpa only [norm_iteratedFDeriv_one] using h.bound 1 (by decide) x hx
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h.bound 2 (by decide) x hx
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact h.bound 3 (by decide) x hx

theorem ThreeBounds.jet_holder (h : ThreeBounds C s) (hC : 0 ≤ C) (hα : 0 < α)
    (hα₁ : α ≤ 1) (T : ℝ) :
    ∃ V : Field n α T (Derivatives n), (∀ p, V p = jet s p.val.space.val) ∧
      ‖V‖ ≤ C + (2 * C + 4 * C) := by
  apply static_holder hα hα₁ T (fun x => jet s x.val) hC (by positivity)
  · intro x
    obtain ⟨h₀,h₁,h₂,_⟩ := h.rates _ (in_belt x)
    rw [jet,Prod.norm_def,Prod.norm_def]
    exact max_le h₀ (max_le h₁ h₂)
  · intro u v
    rw [jet,jet,Prod.dist_eq,Prod.dist_eq]
    have hd (x) (hx : x ∈ belt n) := (h.smooth x hx).fderiv_right (m := ∞) (by simp)
    exact max_le (belt_lip hC (fun x hx => (h.smooth x hx).differentiableAt (by simp))
      (fun x hx => (h.rates x hx).1) (fun x hx => (h.rates x hx).2.1) u v)
      (max_le (belt_lip hC (fun x hx => (hd x hx).differentiableAt (by simp))
        (fun x hx => (h.rates x hx).2.1) (fun x hx => (h.rates x hx).2.2.1) u v)
      (belt_lip hC (fun x hx => ((hd x hx).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)) (fun x hx => (h.rates x hx).2.2.1) (fun x hx => (h.rates x hx).2.2.2) u v))


theorem variation_bounds (n : ℕ) (hC : 0 < C) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, ∀ s : Ambient n → ℝ, ThreeBounds C s →
      ∃ V : States n α T, (∀ p, V p = variation s p.val.space.val) ∧ ‖V‖ ≤ B := by
  obtain ⟨K,hK,he⟩ := static_smooth hα hα₁ (f := embed (n := n))
    fun _ => (embed_smooth n).contDiffAt
  refine ⟨K * (C + (2 * C + 4 * C)),by positivity,?_⟩
  intro T s hs
  obtain ⟨U,hu,hU⟩ := he T
  obtain ⟨J,hj,hJ⟩ := hs.jet_holder hC.le hα hα₁ T
  refine ⟨(ContinuousLinearMap.id ℝ (Derivatives n →L[ℝ] State n)).compHolder₂ U J,
    fun p => ?_,(ContinuousLinearMap.norm_id_compHolder₂_apply_le U J).trans
      (mul_le_mul hU hJ (norm_nonneg _) hK.le)⟩
  simp only [ContinuousLinearMap.compHolder₂_apply,ContinuousLinearMap.id_apply,hu,hj,variation]

theorem state_bounds (n : ℕ) (hC : 0 < C) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ T : ℝ, ∀ s : Ambient n → ℝ, ThreeBounds C s →
      ∃ Z : States n α T, (∀ p, Z p = state s p.val.space.val) ∧ ‖Z‖ ≤ M := by
  obtain ⟨B,hB,h⟩ := variation_bounds n hC hα hα₁
  obtain ⟨K,hK,he⟩ := static_smooth hα hα₁ (f := fun x : Ambient n =>
    ((x,0,0) : State n)) fun _ => contDiffAt_id.prodMk contDiffAt_const
  refine ⟨K + B,add_pos hK hB,?_⟩
  intro T s hs
  obtain ⟨V,hv,hV⟩ := h T s hs
  obtain ⟨X,hx,hX⟩ := he T
  refine ⟨X + V,fun p => ?_,sum_bound hX hV⟩
  rw [HolderSpace.add_apply,hx,hv,state_eq]

theorem jet_smooth (h : Newton.Smooth s) (x : Directions n) :
    ContDiffAt ℝ ∞ (jet s) x.val := by
  have hd := (h x).fderiv_right (m := ∞) (by simp)
  exact (h x).prodMk (hd.prodMk (hd.fderiv_right (m := ∞) (by simp)))

theorem variation_smooth (h : Newton.Smooth s) (x : Directions n) :
    ContDiffAt ℝ ∞ (variation s) x.val :=
  (embed_smooth n).contDiffAt.clm_apply (jet_smooth h x)

theorem state_smooth (h : Newton.Smooth s) (x : Directions n) :
    ContDiffAt ℝ ∞ (state s) x.val := by
  simp_rw [show state s = fun y => (y,0,0) + variation s y from funext (state_eq _)]
  exact (contDiffAt_id.prodMk contDiffAt_const).add (variation_smooth h x)

structure Data (k : ℕ) (c C : ℝ) (s f : Ambient n → ℝ) : Prop where
  positive : ∀ u : Directions n, c ≤ s u.val
  strict : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → c ≤ Newton.form s u.val v.val v.val
  speed : ∀ u : Directions n, f u.val = localSpeed k (state s u.val)
  smooth : ThreeBounds C s
  localBounds : ThreeBounds C f
  radii : ∀ u, ∃ r, PrincipalRadii (fun x => s x.val) u r

open Continuation LabelFlow

theorem data_of_initial {Z : Slice n} {z : Ambient n} {δ D : ℝ} {K : Set (Fin n → ℝ)}
    {B : ℕ → ℝ} (hi : Initial k Z δ D K B) (hd : InitialData k Z c C z s f) :
    Data k c C s f := by
  refine ⟨hd.positive,hd.strict,fun x => ?_,⟨hd.smooth,fun m hm =>
    hd.bound m (hm.trans (by decide))⟩,⟨hd.speed_smooth,hd.speed_bound⟩,fun u => ?_⟩
  · rw [localSpeed,polynomial_state,hd.speed]
  · obtain ⟨r,hr,_⟩ := hi.density u
    exact ⟨r,by simp_rw [hd.value]; exact hr.translate z⟩

end ChristoffelMinkowski.Short

