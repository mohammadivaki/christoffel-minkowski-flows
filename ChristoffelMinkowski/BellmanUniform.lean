module

public import ChristoffelMinkowski.BellmanFactor

/-!
# Uniform geometric inputs for Lemma 6.2(ii)

All constants are fixed before the choice of the time interval and
the centre of the radial graph. They depend on the prescribed data,
the geometric bounds, and the bound on derivatives up to order two.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

open RadialSlice

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {u y : Directions n} {v w : Ambient n} {P : Continuation.Bounds} {e : Basis n}


structure Uniform (k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds)
    (W : ℝ → Slice n) (z : Ambient n) (t M K S R : ℝ) : Prop where
  geometry : Geometry k φ P W z t
  factors : Factors k φ W z t M K
  shape_nonneg : 0 ≤ S
  remainder_nonneg : 0 ≤ R
  center : ∀ {y : Directions n} {e : Basis n}, Newton.Frame y.val (e y) → Fin n →
    ‖chartShape W z t e y 0 (chartHessian W z t e y 0)‖ ≤ S
  shift : ∀ {y : Directions n} {e : Basis n} {τ : ℝ}, Newton.Frame y.val (e y) → ∀ i : Fin n,
    |τ| ≤ 1/4 → let x := τ • Continuation.direction i
                ‖chartShape W z t e y x (chartHessian W z t e y x)‖ ≤ S
  remainder_bound : ∀ {y : Directions n} {e : Basis n} {τ : ℝ}, Newton.Frame y.val (e y) →
    ∀ i : Fin n, 0 < |τ| → |τ| ≤ 1/4 → ‖remainder W z t e y i τ‖ ≤ R

theorem exists_uniform (hd : WeakLimit.StrictData (area n) k φ) (P : Continuation.Bounds) (C : ℝ) :
    ∃ M K S R, ∀ {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ} (h : ∀ t ∈ I, Regular W z t),
      (∀ t ∈ I, Geometry k φ P W z t) → UniformJets (graph h) I 2 C →
      ∀ t ∈ I, Uniform k φ P W z t M K S R := by
  obtain ⟨L,hL,hsp⟩ := FirstOrder.spatial_lipschitz n C
  obtain ⟨M,K,hf⟩ := exists_factors hd P C hL
  obtain ⟨D,S,hs⟩ := exists_evaluation n P C
  refine ⟨M,K,S,D * max 1 (L * 2),?_⟩
  intro W z I h hg hc t ht
  have g := hg t ht
  have hr : (graph h).radiiBound P.δ P.D := fun s hv => (hg s hv).radii
  have hj (u) : dataAt (radius W z t) u ∈ Shape.jetSet n P C := dataAt_mem h ht hr hc u
  have hh : coordsBound W z t L := hsp _ g.regular.spatial (fun j hj => hc j hj t ht)
  refine ⟨g,hf g hj hh,hs.bound_nonneg,mul_nonneg hs.nonneg (zero_le_one.trans (le_max_left _ _)),
    ?_,?_,fun he i h₁ h₂ => hs.remainder_bound g he hj hL hh i h₁ h₂⟩
  · intro y e he i
    have H := chartHessian_bound g.regular he hj 0
    simpa only [evaluate_chartInput g] using hs.bound _ (chartInput_zero he hj i H)
  · intro y e τ he i hτ
    have H := chartHessian_bound g.regular he hj (τ • Continuation.direction i)
    simpa only [evaluate_chartInput g] using hs.bound _ (chartInput_mem he hj i hτ H)

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
