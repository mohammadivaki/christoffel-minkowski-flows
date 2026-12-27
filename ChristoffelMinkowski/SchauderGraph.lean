module

public import ChristoffelMinkowski.SchauderJetControl
public import ChristoffelMinkowski.Cabre
public import ChristoffelMinkowski.SmoothSymbol

/-!
# Interior regularity for the radial graph in Section 6

At any nonzero vector the radius agrees with the canonical radius
from inversion of the projection. Thus the spatial derivatives on
the sphere agree for every extension constant on positive rays.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Function InnerProductSpace TauCeti.PDE
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.Expansion

open Spherical SpatialSchauder

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {z : Ambient n}
    {I : Set ℝ} {G : Graph W z I} {x y : Ambient n} {t r α B C L M : ℝ}

variable {P : Continuation.Bounds} {K : Set (Fin n → ℝ)}
    {J : Set ℝ} {a s T U ε : ℝ}

theorem canonical_radius (G : Graph W z I) (ht : t ∈ I) (h : Regular W z t) (v : Directions n) :
    G.ρ t v.val = radius W z t v.val := by
  have he : G.label t v = label W z t v := by
    refine h.bijective.1 ?_
    dsimp only
    rw [h.project,G.radial t ht,add_sub_cancel_left,directionOf_pos_smul (G.positive t ht v)]
  rw [radius,direction_unit,← he,G.radial t ht,add_sub_cancel_left,norm_smul,
    norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,abs_of_pos (G.positive t ht v)]

theorem canonical_jet (hg : G.RadiallyConstant) (ht : t ∈ I) (h : Regular W z t)
    (j : ℕ) (v : Directions n) : G.jet j t v = iteratedFDeriv ℝ j (radius W z t) v.val := by
  have he : G.ρ t =ᶠ[𝓝 v.val] radius W z t := by
    filter_upwards [eventually_ne_nhds (tube_ne (tube_sphere n v.prop))] with x hx
    have hp := norm_pos_iff.mpr hx
    have e₁ := hg t ht (directionOf x).val _ hp
    have e₂ := radius_scale W z t (directionOf x).val hp
    rw [norm_smul_directionOf] at e₁ e₂
    exact e₁.trans ((canonical_radius G ht h _).trans e₂.symm)
  exact (he.iteratedFDeriv ℝ j).eq_of_nhds

theorem canonical_control (hi : J ⊆ I) (h : ∀ t ∈ J, Regular W z t)
    (hg : G.RadiallyConstant) (hc : UniformJets G J 2 C)
    (hs : Spatial I α B (G.jet 2)) (h₁ : Temporal I ((1+α)/2) B (G.jet 1))
    (h₂ : Temporal I (α/2) B (G.jet 2))
    (hr : Temporal I (α/2) B (fun t (v : Directions n) => G.ρ t v.val))
    (hm : Temporal I (α/2) M (fun t (_ : Directions n) => mu k φ W t)) :
    Control (graph h) α B C M (mu k φ W) := by
  have he (t) (ht : t ∈ J) j v : (graph h).jet j t v = G.jet j t v :=
    (canonical_jet hg (hi ht) (h t ht) j v).symm
  have he' (t) (ht : t ∈ J) (v : Directions n) : (graph h).ρ t v.val = G.ρ t v.val :=
    (canonical_radius G (hi ht) (h t ht) v).symm
  refine ⟨radiallyConstant h,?_,?_,?_,?_,?_,fun t ht r hr => hm t (hi ht) r (hi hr)⟩
  · intro j hj t ht v
    rw [he t ht]; exact hc j hj t ht v
  · intro t ht u v
    rw [he t ht,he t ht]; exact hs t (hi ht) u v
  · intro t ht r hr v
    rw [he t ht,he r hr]; exact h₂ t (hi ht) r (hi hr) v
  · intro t ht r hr v
    rw [he t ht,he r hr]; exact h₁ t (hi ht) r (hi hr) v
  · intro t ht r ht' v
    dsimp only
    rw [he' t ht,he' r ht']; exact hr t (hi ht) r (hi ht') v

theorem smooth_extension (h : Regular W z t) (hx : x ∈ tube n) :
    ContDiffAt ℝ ∞ (uncurry fun y r => radius W z r y) (x,t) := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr (tube_ne hx))
  let v : Directions n := ⟨unit x,unit_mem (tube_ne hx)⟩
  have hh := (h.smooth_radius v).1.comp (f := fun p : Ambient n × ℝ => (p.2,‖x‖⁻¹ • p.1)) (x,t)
    (contDiffAt_snd.prodMk (ContDiffAt.const_smul _ contDiffAt_fst))
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun p => (radius_scale W z p.2 p.1 hp).symm)

/-- Estimates between an arbitrary starting time and a later
slice. The constant is independent of the two times and of the
choice of center. -/
theorem interior (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (P : Continuation.Bounds) (hc : IsCompact K) (hp : ∀ κ ∈ K, ∀ i, 0 < κ i)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (C M : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ D : ℝ, ∀ {W : ℝ → Slice n} {J I : Set ℝ} {U : ℝ} {z : Ambient n}
      {s t : ℝ}, Data k φ P W J U → I ⊆ J →
      (∀ r ∈ I, closedBall z (2 * P.δ) ⊆ body (W r)) →
      (∀ r ∈ I, ∀ y, (W r).κ y ∈ K) →
      ∀ h : ∀ r ∈ I, Regular W z r, Control (graph h) α B C M (mu k φ W) →
      Ioc s t ⊆ I → s+ε ≤ t → ∀ u, ‖(graph h).jet m t u‖ ≤ D := by
  obtain ⟨F,E,l,L,hs,he⟩ := SmoothSymbol.exists_setting hk hkn hd P C hc hp
  have H := hs α hα
  obtain ⟨D,hD⟩ := control H.compact hα hB C M
  obtain ⟨R,_,hR⟩ := H.estimates D (isCompact_sphere _ _) (tube_sphere n) hε m
  refine ⟨R,?_⟩
  intro W J I U z s t d hi hz hκ h hj hw ht u
  have h₀ := evolves h (fun r hr => d.solves _ (hi hr))
  have hh (r) (hr : r ∈ Ioc s t) := he h (hw hr)
    (BellmanChart.geometry_of_data d (hi (hw hr)) (hz r (hw hr)) (h r (hw hr))) h₀
    (hκ r (hw hr)) (fun j h' => hj.uniform j h' r (hw hr))
  have hu : Solves (tube n) E F s t (fun y r => radius W z r y) (mu k φ W) :=
    ⟨fun p p' => smooth_extension (h _ (hw p'.2)) p'.1,
      fun p p' => (hh _ p'.2 _ p'.1).1,fun p p' => (hh _ p'.2 _ p'.1).2⟩
  exact hR ht hu (hD hj hw hu.range) u.val u.prop

end ChristoffelMinkowski.Continuation.Radial.Expansion
