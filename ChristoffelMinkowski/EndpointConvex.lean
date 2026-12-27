module

public import ChristoffelMinkowski.EndpointConvexEmbedding
public import ChristoffelMinkowski.EndpointConvexChord

/-!
# Remark 3.3. Strict convexity at a finite endpoint

Suppose the flow is smooth and strictly convex before a finite time T.
The bounds of Proposition 3.1 and Lemma 5.3 imply an enclosing tangent
ball of fixed radius at each point. Passing this comparison to a smooth
limit of the positions proves strict convexity at T. No convergence of
the principal curvatures is needed.

The chord estimate also prevents loss of injectivity and rank. Thus a
smooth extension of the positions suffices, even without assumptions on
the differential of the extension at time T.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {T : ℝ}
    {Y : C(Directions n, Ambient n)}

/-- Remark 3.3 for pointwise convergence to a smooth injective immersion.
Every supporting height at the limit has strictly negative second
derivative along each unit speed great circle through the contact. -/
theorem strict_limit_at_endpoint (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hT : 0 < T)
    (hw : SolvesOn k φ W 0 T)
    (hy : ∀ y, Tendsto (fun t => (W t).X y) (𝓝[<] T) (𝓝 (Y y)))
    (hi : Function.Injective Y) (hm : Immersed Y) :
    InitialHypersurface Y := by
  obtain ⟨P,m,U,B,_,_,hB,h⟩ := Endpoint.estimates hk hkn hd hT hw
  obtain ⟨R,hR,hb⟩ := h.enclosing_balls hk hkn hT hB hw
  exact Endpoint.initial_of_balls (hk.trans_le hkn) hR hi hm (Endpoint.limiting_balls hT hb hy)

/-- If the limiting position is smooth on the sphere, injectivity
and immersion follow from the finite time estimates as well. -/
theorem strict_of_smooth_limit (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hT : 0 < T)
    (hw : SolvesOn k φ W 0 T)
    (hy : ∀ y, Tendsto (fun t => (W t).X y) (𝓝[<] T) (𝓝 (Y y)))
    {Z : Ambient n → Ambient n}
    (hz : ∀ y : Directions n, Z y.val = Y y ∧ ContDiffAt ℝ ∞ Z y.val) :
    InitialHypersurface Y := by
  obtain ⟨P,m,U,B,hm,hU,_,h⟩ := Endpoint.estimates hk hkn hd hT hw
  obtain ⟨C,_,hc⟩ := h.limit_chord_bound hkn hd hT hm hU hw hy
  have h₀ := hw 0 ⟨le_rfl,hT⟩
  exact strict_limit_at_endpoint hk hkn hd hT hw hy
    (Endpoint.injective_of_chords h₀.injective hc)
    (Endpoint.immersed_of_chords h₀.smooth hc hz)

/-- At a proposed first time of loss of strict convexity, a smooth
extension of the positions still parametrizes a strictly convex
hypersurface with positive definite second fundamental form. The
equation and convexity are assumed only on [0,T). -/
theorem remark_3_3 (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hT : 0 < T)
    (hw : SolvesOn k φ W 0 T) (hs : SmoothMotionAt W T) :
    InitialHypersurface (W T).X := by
  refine strict_of_smooth_limit (Z := position W T) hk hkn hd hT hw ?_ ?_
  · intro y
    have hc : ContinuousAt (fun t => position W t y.val) T :=
      (hs.position y).continuousAt.comp (f := fun t => (t,y.val))
        (continuousAt_id.prodMk continuousAt_const)
    simp only [position_label] at hc
    exact hc.continuousWithinAt
  · intro y
    exact ⟨position_label W T y,(hs.position y).comp (f := fun x => (T,x)) y.val
      (contDiffAt_const.prodMk contDiffAt_id)⟩

end ChristoffelMinkowski.Spherical
