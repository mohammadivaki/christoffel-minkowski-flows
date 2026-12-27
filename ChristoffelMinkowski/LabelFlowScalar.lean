module

public import ChristoffelMinkowski.Continuation
public import ChristoffelMinkowski.NewtonDensity

/-!
# The scalar equation for short-time existence

The center z is fixed in time. The restriction of s to the unit sphere is the
support function relative to z. Smoothness across time zero concerns the
extension of s, whereas the equation holds on the forward interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}

/-- The support function equation in Gauss coordinates. -/
structure ScalarSolution (k : ℕ) (φ : Ambient n → ℝ) (Z : Slice n) (T : ℝ)
    (z : Ambient n) (s : ℝ → Ambient n → ℝ) : Prop where
  initial : ∀ u : Directions n, s 0 u.val = Embedding.support Z.X u - ⟪z,u.val⟫
  smooth : ∀ t ∈ Ico 0 T, ∀ u : Directions n, ContDiffAt ℝ ∞ s.uncurry (t,u.val)
  positive : ∀ t ∈ Ico 0 T, ∀ u : Directions n, 0 < s t u.val
  strict : ∀ t ∈ Ico 0 T, ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 →
    0 < Newton.form (s t) u.val v.val v.val
  equation : ∀ t ∈ Ico 0 T, ∀ u : Directions n, HasDerivAt (fun r => s r u.val)
    (multiplier (area n) k (Newton.density k (s t)) (fun v => φ v.val) *
      φ u.val ^ (-(1:ℝ) / k) - Newton.density k (s t) u ^ (-(1:ℝ) / k)) t

/-- Uniform short-time existence for the scalar equation in the class of initial
data used in the continuation argument of Proposition 6.3. -/
def ScalarShortTime (k : ℕ) (φ : Ambient n → ℝ) : Prop :=
  ∀ δ D : ℝ, 0 < δ → 0 < D → ∀ K : Set (Fin n → ℝ), IsCompact K →
    (∀ v ∈ K, ∀ i, 0 < v i) → ∀ B : ℕ → ℝ, ∃ T > 0, ∀ Z : Slice n,
      Initial k Z δ D K B → ∃ z s, ScalarSolution k φ Z T z s

end ChristoffelMinkowski.LabelFlow
