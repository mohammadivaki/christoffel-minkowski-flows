module

public import ChristoffelMinkowski.NormalLimit
public import ChristoffelMinkowski.LimitEmbedding

/-!
# Theorem 1.1 at fixed labels

Here the argument of the embeddings is the original parameter, independent
of t. The proof of Section 6 establishes convergence in inverse Gauss
coordinates. To pass to the fixed labels we also use the decay estimate
of StabilitySpeed and the convergence of the Gauss maps in NormalLimit.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n}
    {X : C(Directions n, Ambient n)} {D : WeakLimit.Support (Ambient n) n}
    {ν : Directions n ≃ₜ Directions n}

/-- The convergence of the embeddings in Theorem 1.1 with the normalization (6.6). -/
theorem theorem_1_1_fixed_labels (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial X) :
    ∃ W : ℝ → Slice n, (W 0).X = X ∧
      (∀ t, 0 ≤ t → SolvesAt k φ W t) ∧
      (∀ t, 0 ≤ t → IsClosedEmbedding (W t).X ∧ Immersed (W t).X ∧
        (∀ y, HasDerivAt (fun r => (W r).X y)
          (speed (area n) k (W t).p (fun u => φ u.val) ((W t).ν y) • ((W t).ν y).val) t) ∧
        IsCompact (body (W t)) ∧ StrictConvex ℝ (body (W t)) ∧ (interior (body (W t))).Nonempty ∧
        range (W t).X = frontier (body (W t))) ∧
      (∀ V : ℝ → Slice n, (V 0).X = X → (∀ t, 0 ≤ t → SolvesAt k φ V t) →
        EqOn W V (Ici 0)) ∧ Converges k φ W ∧
      ∃ γ : ℝ, 0 < γ ∧ ∃ D : WeakLimit.Support (Ambient n) n,
        SmoothSolution k (fun w => γ * φ w) D ∧
        centroid (Approximation.body (fun u : Directions n => D.s u.val)) = 0 ∧
        γ = pairing (area n) (Embedding.support (W 0).X) (W 0).p /
          pairing (area n) (fun u => D.s u.val) (fun u => φ u.val) ∧
        ∃ ν : Directions n ≃ₜ Directions n, SmoothOnSphere ν ∧ SmoothOnSphere ν.symm ∧
          StrictInitial (labeled D ν) ∧ IsClosedEmbedding (labeled D ν) ∧
          Embedding.Outward (labeled D ν) ν ∧
          range (labeled D ν) = frontier (Approximation.body (fun u => D.s u.val)) ∧
          Prescribed k (Embedding.support (labeled D ν)) (fun u => γ * φ u.val) ∧
          ∀ m : ℕ, TendstoUniformlyOn
            (fun t => iteratedFDeriv ℝ m (fun x =>
              (W t).X (directionOf x) - centroid (body (W t))))
            (iteratedFDeriv ℝ m (fun x => labeled D ν (directionOf x))) atTop
            (sphere (0 : Ambient n) 1) := by
  obtain ⟨W,h₀,hw,hg,hu,hl,γ,hγ,D,B,hD,hz,hq,hb,ht⟩ :=
    theorem_1_1 hk hkn hd hx
  obtain ⟨ν,hν,hi,hn⟩ := normal_limit hk hkn hd (h₀.symm ▸ hx) hw hl
  obtain ⟨hI,he,ho,hr,hp⟩ := hD.labeled_embedding hν hi
  exact ⟨W,h₀,hw,hg,hu,hl,γ,hγ,D,hD,hz,hq,ν,hν,hi,hI,he,ho,hr,hp,
    label_composition hw hν hD.positive hb ht hn⟩

/-- The same initial labels and the single dilation after (6.6). -/
theorem theorem_1_1_fixed_labels_rescaled (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial X) :
    ∃ W : ℝ → Slice n, (W 0).X = X ∧
      (∀ t, 0 ≤ t → SolvesAt k φ W t) ∧
      (∀ t, 0 ≤ t → IsClosedEmbedding (W t).X ∧ Immersed (W t).X ∧
        (∀ y, HasDerivAt (fun r => (W r).X y)
          (speed (area n) k (W t).p (fun u => φ u.val) ((W t).ν y) • ((W t).ν y).val) t) ∧
        IsCompact (body (W t)) ∧ StrictConvex ℝ (body (W t)) ∧ (interior (body (W t))).Nonempty ∧
        range (W t).X = frontier (body (W t))) ∧
      (∀ V : ℝ → Slice n, (V 0).X = X → (∀ t, 0 ≤ t → SolvesAt k φ V t) →
        EqOn W V (Ici 0)) ∧ Converges k φ W ∧
      ∃ γ : ℝ, 0 < γ ∧ ∃ D : WeakLimit.Support (Ambient n) n,
        SmoothSolution k φ D ∧ LimitScale k φ W γ D ∧
        ∃ ν : Directions n ≃ₜ Directions n, SmoothOnSphere ν ∧ SmoothOnSphere ν.symm ∧
          StrictInitial (labeled D ν) ∧ IsClosedEmbedding (labeled D ν) ∧
          Embedding.Outward (labeled D ν) ν ∧
          range (labeled D ν) = frontier (Approximation.body (fun u => D.s u.val)) ∧
          Prescribed k (Embedding.support (labeled D ν)) (fun u => φ u.val) ∧
          ∀ m : ℕ, TendstoUniformlyOn
            (fun t => iteratedFDeriv ℝ m (fun x =>
              γ ^ (-(1 : ℝ) / k) • ((W t).X (directionOf x) - centroid (body (W t)))))
            (iteratedFDeriv ℝ m (fun x => labeled D ν (directionOf x))) atTop
            (sphere (0 : Ambient n) 1) := by
  obtain ⟨W,h₀,hw,hg,hu,hl,γ,hγ,D,B,hD,hscale,hb,ht⟩ :=
    theorem_1_1_rescaled hk hkn hd hx
  obtain ⟨ν,hν,hi,hn⟩ := normal_limit hk hkn hd (h₀.symm ▸ hx) hw hl
  obtain ⟨hI,he,ho,hr,hp⟩ := hD.labeled_embedding hν hi
  exact ⟨W,h₀,hw,hg,hu,hl,γ,hγ,D,hD,hscale,ν,hν,hi,hI,he,ho,hr,hp,
    label_composition_scaled (a := γ ^ (-(1 : ℝ) / k)) hν hb ht hn⟩

end ChristoffelMinkowski.Spherical
