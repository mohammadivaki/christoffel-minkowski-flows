module

public import ChristoffelMinkowski.FrozenEquation
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep

/-!
# Hölder bounds for the differentiated equation

The multiplier occurs among the arguments of the smooth coefficients.
Its Hölder bound is included in the bound on the two-jet.
-/

@[expose] public section
noncomputable section

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal BoundedContinuousFunction
open PaperLib.Analysis.PDE.EvansKrylov

namespace ChristoffelMinkowski.SpatialSchauder

variable {n : ℕ}

variable {Ω K : Set (Jets n)} {k j : ℕ} {u : Scalar n} {z : Space n × ℝ} {c : ℝ}
    {G : Jets n → ℝ} {R : Expression n}

variable {β D C C' τ l₀ L₀ s a T : ℝ} {μ : ℝ → ℝ} {S : Region n} {U W W' : Set (Space n)}

structure JetControl (K : Set (Jets n)) (β D : ℝ) (S : Region n)
    (u : Scalar n) (μ : ℝ → ℝ) : Prop where
  range : ∀ z ∈ S, variableJet μ u z ∈ K
  holder : ∀ z ∈ S, ∀ w ∈ S, ‖variableJet μ u z - variableJet μ u w‖ ≤ D * parabolicDist z w ^ β

theorem JetControl.mono {S' : Region n} (h : JetControl K β D S u μ) (hs : S' ⊆ S) :
    JetControl K β D S' u μ :=
  ⟨fun z hz => h.range z (hs hz),fun z hz w hw => h.holder z (hs hz) w (hs hw)⟩

def Bounds (k : ℕ) (β C : ℝ) (S : Region n) (u : Scalar n) : Prop :=
  ∀ l : List (Fin n), l.length ≤ k → HasParHolder β C S (partials l u)

theorem Bounds.mono {S' : Region n} (h : Bounds k β C S u) (hs : S' ⊆ S) (hc : C ≤ C') :
    Bounds k β C' S' u := fun l hl => ((h l hl).mono_set hs).mono_const hc

theorem comp_bound (ho : IsOpen Ω) (hK : IsCompact K) (hi : K ⊆ Ω)
    (hG : ContDiffOn ℝ ∞ G Ω) (β D : ℝ) :
    ∃ B ≥ 0, ∀ {S u μ}, JetControl K β D S u μ →
      HasParHolder β B S (fun z => G (variableJet μ u z)) := by
  obtain ⟨M,L,hM,hL,hm,hl⟩ := PaperLib.Analysis.PDE.EvansKrylov.exists_bound_and_lipschitz_on_compact
    hK fun q hq => (hG.contDiffAt (ho.mem_nhds (hi hq))).of_le (by simp)
  refine ⟨max M (L * D),hM.trans (le_max_left _ _),?_⟩
  intro S u μ h
  refine ⟨fun z hz => (hm _ (h.range _ hz)).trans (le_max_left _ _),fun z hz w hw => ?_⟩
  apply (hl _ (h.range _ hz) _ (h.range _ hw)).trans
  refine (mul_le_mul_of_nonneg_left (h.holder _ hz _ hw) hL).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (parabolicDist_nonneg z w) _)

theorem Expr.bound (h : Expr Ω k R) (ho : IsOpen Ω) (hK : IsCompact K) (hi : K ⊆ Ω)
    (β D : ℝ) (hC : 0 ≤ C) :
    ∃ B ≥ 0, ∀ {S u μ}, JetControl K β D S u μ → Bounds k β C S u →
      HasParHolder β B S (fun z => R (μ z.2) u z) := by
  induction h with
  | comp G hG _ =>
    obtain ⟨B,hB,h⟩ := comp_bound ho hK hi hG β D
    exact ⟨B,hB,fun {_ _ _} hj _ => h hj⟩
  | deriv l hl => exact ⟨C,hC,fun {_ _ _} _ h => h l hl⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨B₁,hb₁,h₁⟩ := h₁
    obtain ⟨B₂,hb₂,h₂⟩ := h₂
    exact ⟨_,add_nonneg hb₁ hb₂,fun {_ _ _} hj h => (h₁ hj h).add (h₂ hj h)⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨B₁,hb₁,h₁⟩ := h₁
    obtain ⟨B₂,hb₂,h₂⟩ := h₂
    exact ⟨2 * B₁ * B₂,by positivity,fun {_ _ _} hj h => (h₁ hj h).mul hb₁ hb₂ (h₂ hj h)⟩

theorem lin_bound (ho : IsOpen Ω) (hK : IsCompact K) (hi : K ⊆ Ω)
    (hG : ContDiffOn ℝ ∞ G Ω) (β D : ℝ) :
    ∃ B ≥ 0, ∀ {S u μ}, JetControl K β D S u μ →
      ∀ i j, HasParHolder β B S (fun z => lin G (variableJet μ u z) i j) := by
  choose B hb h using fun i j => comp_bound ho hK hi (lin_smooth ho hG i j) β D
  refine ⟨∑ i, ∑ j, B i j,Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hb i j,?_⟩
  intro S u μ hj i j
  apply (h i j hj).mono_const
  exact (Finset.single_le_sum (fun j _ => hb i j) (Finset.mem_univ _)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hb i j) (Finset.mem_univ _))

end ChristoffelMinkowski.SpatialSchauder
