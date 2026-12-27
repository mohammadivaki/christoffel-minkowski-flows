module

public import ChristoffelMinkowski.PaperSphere
public import ChristoffelMinkowski.FixedLabels

/-!
# Christoffel–Minkowski flows

In these statements the datum φ is a function on the sphere and X
is the initial parametrization. The radius in a unit tangent direction
is evaluated on the corresponding great circle. The normalization of
the centered limit is (6.6).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy

variable {n k : ℕ} {φ : Directions n → ℝ} {X : C(Directions n, Ambient n)}

/-- Theorem 1.1. The time derivative in (1.4) and the convergence as
t tends to infinity use the same labels y throughout. -/
theorem theorem_1_1 (hk : 0 < k) (hkn : k ≤ n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 < radius (root k φ) u v ho)
    (hx : InitialHypersurface X) :
    ∃ W : ℝ → Slice n, (W 0).X = X ∧
      (∀ t, 0 ≤ t → SolvesAt k (radial φ) W t) ∧
      (∀ t, 0 ≤ t → IsClosedEmbedding (W t).X ∧ Immersed (W t).X ∧
        (∀ y, HasDerivAt (fun r => (W r).X y)
          ((multiplier (area n) k (W t).p φ * φ ((W t).ν y) ^ (-(1:ℝ)/k) -
            (W t).p ((W t).ν y) ^ (-(1:ℝ)/k)) • ((W t).ν y).val) t) ∧
        IsCompact (body (W t)) ∧ StrictConvex ℝ (body (W t)) ∧ (interior (body (W t))).Nonempty ∧
        range (W t).X = frontier (body (W t))) ∧
      (∀ V : ℝ → Slice n, (V 0).X = X → (∀ t, 0 ≤ t → SolvesAt k (radial φ) V t) →
        EqOn W V (Ici 0)) ∧
      ∃ (Y : C(Directions n, Ambient n)) (γ : ℝ), 0 < γ ∧ InitialHypersurface Y ∧
        IsClosedEmbedding Y ∧ centroid (Approximation.body (Embedding.support Y)) = 0 ∧
        γ = (∫ u, Embedding.support X u * (W 0).p u ∂area n) /
          (∫ u, Embedding.support Y u * φ u ∂area n) ∧
        Prescribed k (Embedding.support Y) (fun u => γ * φ u) ∧
        ∀ m : ℕ, TendstoUniformlyOn
          (fun t => iteratedFDeriv ℝ m (fun x =>
            (W t).X (directionOf x) - centroid (body (W t))))
          (iteratedFDeriv ℝ m (fun x => Y (directionOf x))) atTop (sphere (0 : Ambient n) 1) := by
  obtain ⟨W,h₀,hw,hg,hu,_,γ,hγ,D,hD,hz,hq,ν,_,_,hY,he,_,_,hr,ht⟩ :=
    Spherical.theorem_1_1_fixed_labels hk hkn (strict_data k hs hp hm hc) hx.strictInitial
  have hh : ⇑(Embedding.support (labeled D ν)) = fun u => D.s u.val := by
    have hl (y) : labeled D ν y = 0 + D.embedding (ν y) := (zero_add _).symm
    have h := (LabelFlow.translated_support hD.positive ν.bijective hl).2
    exact funext fun u => by rw [h,inner_zero_left,add_zero]
  refine ⟨W,h₀,hw,?_,hu,labeled D ν,γ,hγ,hY.initialHypersurface,he,?_,?_,?_,ht⟩
  · intro t h
    simpa only [speed,radial_val] using hg t h
  · rw [hh]
    exact hz
  · rw [hh]
    simpa only [pairing,h₀,radial_val] using hq
  · simpa only [radial_val] using hr

end ChristoffelMinkowski.Paper
