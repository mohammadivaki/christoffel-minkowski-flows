module

public import ChristoffelMinkowski.ConvexOpen
public import ChristoffelMinkowski.MotionAgreement

/-!
# Preservation of strict convexity and uniqueness for smooth motions
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy


variable {n k : ℕ} {φ : Directions n → ℝ} {Y : C(Directions n, Ambient n)}
  {X V : Motion n} {T : Time}

/-- Proposition 3.1, Lemma 5.3 and Remark 3.3 exclude a first loss of
strict convexity. We require (1.4) only at the earlier strictly convex
slices. -/
theorem SmoothMotion.preservation (hx : SmoothMotion X) (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k (radial φ))
    (hi : InitialHypersurface (X (time 0)))
    (he : ∀ s < T, InitialHypersurface (X s) → EquationAt k φ X s) :
    InitialHypersurface (X T) :=
  hx.convexity_at hk hkn hd hi hx.isOpen_initial he

theorem flow_of_equation (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k (radial φ))
    (hi : InitialHypersurface (X (time 0))) (hx : SmoothMotion X)
    (he : ∀ s, InitialHypersurface (X s) → EquationAt k φ X s) :
    Flow k φ X := by
  have hc : ∀ T, InitialHypersurface (X T) :=
    fun _ => hx.preservation hk hkn hd hi (fun s _ => he s)
  exact ⟨hx,hc,fun t => he t (hc t)⟩

/-- On every finite interval a smooth competitor with the same initial
map agrees up to the endpoint. There is no assumption of convexity,
immersion or injectivity at any positive time. -/
theorem Flow.unique_on (h : Flow k φ X) (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k (radial φ))
    (h₀ : V (time 0) = X (time 0)) (hv : SmoothMotion V)
    (he : ∀ s < T, InitialHypersurface (V s) → EquationAt k φ V s) :
    ∀ s ≤ T, V s = X s := by
  have hi : InitialHypersurface (V (time 0)) := h₀.symm ▸ h.convex (time 0)
  have hc : ∀ s < T, InitialHypersurface (V s) :=
    fun _ ht => hv.preservation hk hkn hd hi (fun s hs => he s (hs.trans ht))
  exact agree_on hk hkn hd h₀ h.smooth hv (fun s _ => h.convex s) hc
    (fun s _ => h.equation s) (fun s hs => he s hs (hc s hs))

end ChristoffelMinkowski.Paper

