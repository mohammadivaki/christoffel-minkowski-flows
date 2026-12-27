module

public import ChristoffelMinkowski.PaperLift

/-!
# Theorem 1.1 on the half-line

The family X has domain [0,∞) and initial value Y. The position is
the only unknown. In particular, uniqueness is among all flows
with this initial embedding and is independent of convergence.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy

variable {n k : ℕ} {φ : Directions n → ℝ} {Y : C(Directions n, Ambient n)}
  {X : Motion n}

/-- The compact convex body enclosed by an embedding. -/
def enclosed (Y : C(Directions n, Ambient n)) :=
  Approximation.body (Embedding.support Y)

theorem initial_motion (W : ℝ → Slice n) : motion W (time 0) = (W 0).X := by
  rw [motion,time_of_nonneg le_rfl]

theorem time_tendsto : Tendsto (fun t : Time => t.val) atTop atTop :=
  (tendsto_comp_val_Ici_atTop (a := (0:ℝ)) (f := id)).mpr tendsto_id

/-- Theorem 1.1 with the normalization (6.6). The derivatives of every
order of the centered embeddings converge with the original labels fixed. -/
theorem theorem_1_1_embeddings (hk : 0 < k) (hkn : k ≤ n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 < radius (root k φ) u v ho)
    (hy : InitialHypersurface Y) :
    ∃ X : Motion n, X (time 0) = Y ∧ Flow k φ X ∧
      (∀ X' : Motion n, X' (time 0) = Y → Flow k φ X' → X' = X) ∧
      ∃ (L : C(Directions n, Ambient n)) (γ : ℝ), 0 < γ ∧ InitialHypersurface L ∧
        centroid (enclosed L) = 0 ∧
        γ = (∫ u, Embedding.support Y u * density k Y u ∂area n) /
          (∫ u, Embedding.support L u * φ u ∂area n) ∧
        Prescribed k (Embedding.support L) (fun u => γ * φ u) ∧
        ∀ m : ℕ, TendstoUniformlyOn
          (fun t : Time => iteratedFDeriv ℝ m (fun x =>
            X t (directionOf x) - centroid (enclosed (X t))))
          (iteratedFDeriv ℝ m (fun x => L (directionOf x))) atTop (sphere (0 : Ambient n) 1) := by
  obtain ⟨W,h₀,hw,_,hu,L,γ,hγ,hL,_,hz,hq,hp',ht⟩ :=
    theorem_1_1 hk hkn hs hp hm hc hy
  refine ⟨motion W,(initial_motion W).trans h₀,motion_flow hkn hw,?_,
    L,γ,hγ,hL,hz,?_,hp',?_⟩
  · intro X' hX h
    obtain ⟨V,rfl,hv⟩ := h.lift hkn
    rw [initial_motion] at hX
    exact funext fun t => congrArg Slice.X (hu V hX hv t.prop).symm
  · have h := hw 0 le_rfl
    have he : density k Y = (W 0).p := by
      rw [← h₀]
      exact density_eq h.injective h.smooth h.density
    rw [he]
    exact hq
  · intro m U hU
    exact time_tendsto.eventually (ht m U hU)

/-- The initial value problem (1.4) alone has a unique smooth solution. -/
theorem existsUnique_flow (hk : 0 < k) (hkn : k ≤ n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 < radius (root k φ) u v ho)
    (hy : InitialHypersurface Y) :
    ∃! X : Motion n, X (time 0) = Y ∧ Flow k φ X := by
  obtain ⟨X,hX,h,hu,_⟩ := theorem_1_1_embeddings hk hkn hs hp hm hc hy
  exact ⟨X,⟨hX,h⟩,fun V hV => hu V hV.1 hV.2⟩

end ChristoffelMinkowski.Paper
