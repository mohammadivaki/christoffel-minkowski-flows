module

public import ChristoffelMinkowski.LabelFlowGeometry

/-!
# Uniform estimates for the initial support function and local speed
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}

/-- Uniform estimates on the closed annulus containing the unit sphere. -/
structure InitialData (k : ℕ) (Z : Slice n) (c C : ℝ) (z : Ambient n)
    (s f : Ambient n → ℝ) : Prop where
  value : ∀ u : Directions n, s u.val = Embedding.support Z.X u - ⟪z,u.val⟫
  positive : ∀ u : Directions n, c ≤ s u.val
  strict : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → c ≤ Newton.form s u.val v.val v.val
  speed : ∀ u : Directions n, f u.val = -(Newton.density k s u ^ (-(1:ℝ) / k))
  smooth : ∀ x, ‖x‖ ∈ Icc (1/2:ℝ) 2 → ContDiffAt ℝ ∞ s x
  speed_smooth : ∀ x, ‖x‖ ∈ Icc (1/2:ℝ) 2 → ContDiffAt ℝ ∞ f x
  bound : ∀ m : ℕ, m ≤ 5 → ∀ x, ‖x‖ ∈ Icc (1/2:ℝ) 2 → ‖iteratedFDeriv ℝ m s x‖ ≤ C
  speed_bound : ∀ m : ℕ, m ≤ 3 → ∀ x, ‖x‖ ∈ Icc (1/2:ℝ) 2 → ‖iteratedFDeriv ℝ m f x‖ ≤ C

def InitialBounds (n k : ℕ) : Prop :=
  ∀ δ D : ℝ, 0 < δ → 0 < D → ∀ K : Set (Fin n → ℝ), IsCompact K →
    (∀ v ∈ K, ∀ i, 0 < v i) → ∀ B : ℕ → ℝ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Z : Slice n, Initial k Z δ D K B → ∃ z s f, InitialData k Z c C z s f

end ChristoffelMinkowski.LabelFlow
