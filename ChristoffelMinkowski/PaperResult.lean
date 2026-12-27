module

public import ChristoffelMinkowski.PaperDilation
public import ChristoffelMinkowski.PaperConvexity

/-!
# Theorem 1.1 with the normalization in (6.6)

The flow preserves Wₙ₋ₖ. The initial parametrization fixes the
labels throughout. Its centered limit solves the equation with
right hand side γ φ. One dilation recovers (1.1).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy

open ConvexBody

variable {n k : ℕ} {Y : C(Directions n, Ambient n)} {φ : Directions n → ℝ}

/-- The motion, uniqueness, (4.1), (6.6) and the dilation for (1.1). -/
theorem theorem_1_1_normalized (hk : 0 < k) (hkn : k ≤ n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 < radius (root k φ) u v ho)
    (hy : InitialHypersurface Y) :
    ∃ (X : Motion n) (h : Flow k φ X), X (time 0) = Y ∧
      (∀ X' : Motion n, X' (time 0) = Y → SmoothMotion X' →
        (∀ t, InitialHypersurface (X' t) → EquationAt k φ X' t) → X' = X) ∧
      (∀ t, quermassintegralMixed (n-k) (bodyOf (h.convex t)) =
        quermassintegralMixed (n-k) (bodyOf hy)) ∧
      ∃ (L : C(Directions n, Ambient n)) (hl : InitialHypersurface L) (γ : ℝ),
        0 < γ ∧ centroid (enclosed L) = 0 ∧
        quermassintegralMixed (n-k) (bodyOf hl) = quermassintegralMixed (n-k) (bodyOf hy) ∧
        γ = (∫ u, Embedding.support Y u * density k Y u ∂area n) /
          (∫ u, Embedding.support L u * φ u ∂area n) ∧
        CenteredLimit X L 1 ∧ Prescribed k (Embedding.support L) (fun u => γ * φ u) ∧
        (Prescribed k (Embedding.support L) φ ↔ γ = 1) ∧
        let a := γ ^ (-(1:ℝ)/k)
        InitialHypersurface (a • L) ∧ CenteredLimit X (a • L) a ∧
          Prescribed k (Embedding.support (a • L)) φ := by
  obtain ⟨X,h₀,h,hu,L,γ,hγ,hl,hz,hq,he,ht⟩ :=
    theorem_1_1_embeddings hk hkn hs hp hm hc hy
  have ha := Real.rpow_pos_of_pos hγ (-(1:ℝ)/k)
  have hc' : CenteredLimit X L 1 := by simpa only [CenteredLimit,one_smul] using ht
  have hd : (∫ u, Embedding.support L u * φ u ∂area n) ≠ 0 := by
    intro hd
    rw [hd,div_zero] at hq
    exact hγ.ne' hq
  have hv := (factor_6_6 hkn hy hl he).mp ((eq_div_iff hd).mp hq)
  have hu' : (∀ X' : Motion n, X' (time 0) = Y → SmoothMotion X' →
        (∀ t, InitialHypersurface (X' t) → EquationAt k φ X' t) → X' = X) := by
    intro V hV hv he'
    apply hu V hV
    exact flow_of_equation hk hkn (strict_data k hs hp hm hc) (by rwa [hV]) hv he'
  refine ⟨X,h,h₀,hu',?_,L,hl,γ,hγ,hz,hv,hq,hc',he,original_density_iff hp he,
    scale_hypersurface ha hl,scale_limit ha h.convex hl hc',scaled_density hk hγ he⟩
  have hf : Positive φ := by
    have hφ : Newton.Smooth (radial φ) := smooth_iff.mp hs
    exact ⟨by simpa only [radial_val] using Newton.Smooth.cont hφ,hp⟩
  intro t
  have hb : bodyOf (h.convex (time 0)) = bodyOf hy := by
    apply SetLike.coe_injective
    change enclosed (X (time 0)) = enclosed Y
    rw [h₀]
  exact (h.quermass_constant hk hkn hf t).trans (congrArg _ hb)

/-- Uniqueness with the equation imposed only at strictly convex slices. -/
theorem existsUnique_equation (hk : 0 < k) (hkn : k ≤ n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 < radius (root k φ) u v ho)
    (hy : InitialHypersurface Y) :
    ∃! X : Motion n, X (time 0) = Y ∧ SmoothMotion X ∧
      ∀ t, InitialHypersurface (X t) → EquationAt k φ X t := by
  obtain ⟨X,h,hX,hu,_⟩ := theorem_1_1_normalized hk hkn hs hp hm hc hy
  exact ⟨X,⟨hX,h.smooth,fun t _ => h.equation t⟩,fun V hV => hu V hV.1 hV.2.1 hV.2.2⟩

end ChristoffelMinkowski.Paper
