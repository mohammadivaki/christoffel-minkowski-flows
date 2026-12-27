module

public import ChristoffelMinkowski.Comparison
public import ChristoffelMinkowski.Uniqueness

/-!
# Uniqueness for the support function equation on the sphere

The two paths may have different principal frames. We obtain a positive
lower bound on the radii on a compact time interval and apply the maximum
principle to their difference in both orders.
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski.Spherical

open MeasureTheory Set Topology Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} {S : E →L[ℝ] C(Directions n, ℝ)} {P : E → C(Directions n, ℝ)}
    {x y : ℝ → E} {T : ℝ} {φ : Directions n → ℝ}

/-- The principal radii vary continuously in time and direction.
The supports may have either sign. -/
structure RegularPath (k : ℕ) (φ : Directions n → ℝ) (S : E →L[ℝ] C(Directions n, ℝ))
    (P : E → C(Directions n, ℝ)) (x : ℝ → E) (T : ℝ) where
  motion : ∀ t ∈ Icc 0 T, FlowAt (area n) k φ S P x t
  r : ℝ → Directions n → Fin n → ℝ
  continuous : ContinuousOn (fun p : ℝ × Directions n => r p.1 p.2) (Icc 0 T ×ˢ univ)
  principal : ∀ t ∈ Icc 0 T, ∀ u, PrincipalRadii (S (x t)) u (r t u)
  density : ∀ t ∈ Icc 0 T, ∀ u, P (x t) u = pk k (r t u)

namespace RegularPath
variable (A : RegularPath k φ S P x T) (B : RegularPath k φ S P y T)

theorem lower : ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ u i, ρ ≤ A.r t u i := by
  let K : Set ((ℝ × Directions n) × Fin n) := (Icc 0 T ×ˢ univ) ×ˢ univ
  have hc : IsCompact K := (isCompact_Icc.prod isCompact_univ).prod isCompact_univ
  have hs : ContinuousOn (fun q : (ℝ × Directions n) × Fin n => A.r q.1.1 q.1.2 q.2) K := by
    have h := A.continuous.comp continuous_fst.continuousOn (show MapsTo Prod.fst K
      (Icc 0 T ×ˢ univ) from fun _ h => h.1)
    intro q hq
    have H := ((continuous_apply q.2).comp_continuousOn h) q hq
    have he : ∀ᶠ w : (ℝ × Directions n) × Fin n in 𝓝[K] q, w.2 = q.2 :=
      continuous_snd.continuousWithinAt.preimage_mem_nhdsWithin
        ((isOpen_discrete ({q.2} : Set (Fin n))).mem_nhds (mem_singleton _))
    exact H.congr_of_eventuallyEq (he.mono fun w hw => congrArg (A.r w.1.1 w.1.2) hw) rfl
  obtain ⟨ρ, hρ, h⟩ := hc.exists_forall_le' hs
    (fun q hq => (A.principal q.1.1 hq.1.1 q.1.2).1 q.2)
  exact ⟨ρ, hρ, fun t ht u i => h ((t, u), i) ⟨⟨ht, mem_univ _⟩, mem_univ _⟩⟩

theorem comparison {ρ : ℝ}
    (ha : ∀ t ∈ Icc (0 : ℝ) T, ∀ u i, ρ ≤ A.r t u i)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ u i, ρ ≤ B.r t u i) :
    RadiusComparison n k ρ (fun t => S (x t)) (fun t => S (y t))
      (fun t => P (x t)) (fun t => P (y t)) T := by
  intro t ht u hm _
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  let σ := Tuple.sort (A.r t u)
  let τ := Tuple.sort (B.r t u)
  refine ⟨A.r t u ∘ σ, B.r t u ∘ τ, (A.density t ht' u).trans (pk_perm k _ σ).symm,
    (B.density t ht' u).trans (pk_perm k _ τ).symm, fun i => ha t ht' u (σ i),
    fun i => hb t ht' u (τ i), ?_⟩
  exact (A.principal t ht' u).compare (B.principal t ht' u) (fun w => hm (mem_univ w))

include A B in
theorem unique_of_bounds (hk : 0 < k) (hkn : k ≤ n) (hφ : Positive φ)
    {δ N C D : ℝ} (hδ : 0 < δ)
    (hseg : ∀ t ∈ Ioc 0 T, ∀ r ∈ Icc (0 : ℝ) 1,
      MultiplierBound (area n) k φ S P (x t + r • (y t - x t)) δ N C D)
    (h₀ : S (x 0) = S (y 0)) : ∀ t ∈ Icc 0 T, S (x t) = S (y t) := by
  obtain ⟨a, ha, hA⟩ := A.lower
  obtain ⟨b, hb, hB⟩ := B.lower
  have h₁ (t) (ht : t ∈ Icc 0 T) (u i) := (min_le_left a b).trans (hA t ht u i)
  have h₂ (t) (ht : t ∈ Icc 0 T) (u i) := (min_le_right a b).trans (hB t ht u i)
  exact scalar_unique_of_segment hk hkn hφ (lt_min ha hb) hδ A.motion B.motion hseg
    (A.comparison B h₁ h₂) (B.comparison A h₂ h₁) h₀

/-- The union of the segments joining the two supports at equal times. -/
def segments (x y : ℝ → E) (T : ℝ) : Set E :=
  (fun p : ℝ × ℝ => x p.1 + p.2 • (y p.1 - x p.1)) '' (Icc 0 T ×ˢ Icc 0 1)

include A B in
theorem compact_segments : IsCompact (segments x y T) := by
  have hx : ContinuousOn x (Icc 0 T) := by
    intro t ht
    obtain ⟨_, hv, _⟩ := (A.motion t ht).motion
    exact hv.continuousAt.continuousWithinAt
  have hy : ContinuousOn y (Icc 0 T) := by
    intro t ht
    obtain ⟨_, hv, _⟩ := (B.motion t ht).motion
    exact hv.continuousAt.continuousWithinAt
  have h : MapsTo Prod.fst (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) (Icc 0 T) :=
    fun _ hp => hp.1
  have hx' := hx.comp continuous_fst.continuousOn h
  have hy' := hy.comp continuous_fst.continuousOn h
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (hx'.add (continuous_snd.continuousOn.smul (hy'.sub hx')))

include A B in
/-- Uniqueness on the common time interval. The linearization hypotheses
are required on the segments between the two paths. -/
theorem unique (hk : 0 < k) (hkn : k ≤ n) (hφ : Positive φ)
    (H : MultiplierFamily (area n) k φ S P (segments x y T))
    (h₀ : S (x 0) = S (y 0)) : ∀ t ∈ Icc 0 T, S (x t) = S (y t) := by
  have : Nonempty (Directions n) := directions_nonempty _
  obtain ⟨δ, N, C, D, hδ, _, _, _, h⟩ := H.bounds (A.compact_segments B) hφ
  exact A.unique_of_bounds B hk hkn hφ hδ
    (fun t ht r hr => h _ ⟨(t, r), ⟨⟨ht.1.le, ht.2⟩, hr⟩, rfl⟩) h₀

end RegularPath
end ChristoffelMinkowski.Spherical
