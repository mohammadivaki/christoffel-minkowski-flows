module

public import ChristoffelMinkowski.LocalTheory
public import ChristoffelMinkowski.RadialInverse
public import ChristoffelMinkowski.CurvatureContinuity

/-!
# Initial data for the short-time existence theorem

For a fixed smooth strictly convex embedding we choose a point in the
interior and use radial projection about this point. Compactness of the
sphere bounds the radial function away from zero and bounds each of its
derivatives. The principal curvatures lie in a compact subset of the
positive cone.
-/

public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n : ℕ} {X : C(Directions n, Ambient n)} {ν : Directions n → Directions n}

private theorem radius_bounds {ρ : Ambient n → ℝ}
    (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ ρ u.val)
    (hp : ∀ u : Directions n, 0 < ρ u.val) :
    ∃ δ D : ℝ, ∃ B : ℕ → ℝ, 0 < δ ∧ 0 < D ∧ ∀ u : Directions n,
      ρ u.val ∈ Icc (2 * δ) D ∧ ∀ m : ℕ, ‖iteratedFDeriv ℝ m ρ u.val‖ ≤ B m := by
  have hc : Continuous (fun u : Directions n => ρ u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hs u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  obtain ⟨a, ha, hl⟩ := isCompact_univ.exists_forall_le' hc.continuousOn (fun u _ => hp u)
  have bound (m : ℕ) : ∃ C : ℝ, ∀ u : Directions n, ‖iteratedFDeriv ℝ m ρ u.val‖ ≤ C := by
    have hd : ContinuousOn (iteratedFDeriv ℝ m ρ) (sphere (0 : Ambient n) 1) :=
      fun x hx => ((hs ⟨x,hx⟩).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hd
    exact ⟨C, fun u => hC _ u.prop⟩
  choose B hB using bound
  have hu (u : Directions n) : ρ u.val ≤ B 0 := by
    have h := hB 0 u
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hp u)] at h
  obtain ⟨v⟩ := directions_nonempty n
  refine ⟨a / 2, B 0, B, half_pos ha, (hp v).trans_le (hu v), fun u =>
    ⟨⟨?_, hu u⟩, fun m => hB m u⟩⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact hl _ trivial

/-- Every smooth embedding with outward normal and positive principal radii
satisfies the initial hypotheses of the continuation argument. -/
theorem initial_of_embedding (k : ℕ) (hi : Function.Injective X) (hm : Immersed X)
    (ho : Embedding.Outward X ν)
    (hr : ∀ u, ∃ r, PrincipalRadii (Embedding.support X) u r) :
    InitialEmbedding k X := by
  choose r h using hr
  let p := fun u => pk k (r u)
  have hp : Prescribed k (Embedding.support X) p := fun u => ⟨r u, h u, rfl⟩
  have hs := smooth_support hp hi hm
  obtain ⟨x, hx⟩ := Space.lift _ hs
  have hd : Prescribed k (Embedding.support X) (Space.P n k x) := by
    rw [Space.prescribed x p (by rw [hx]; exact hp)]
    exact hp
  let κ := fun y i => (r (ν y) i)⁻¹
  have hκ (y) : PrincipalRadii (Embedding.support X) (ν y) (fun i => (κ y i)⁻¹) := by
    simpa only [κ, inv_inv] using h (ν y)
  obtain ⟨K, hK, hpos, hmem⟩ := compact_curvatures hs hκ (fun u => ⟨_, h u⟩)
  let Y : Slice n := ⟨X, fun _ => 0, ν, κ, Space.P n k x⟩
  let W : ℝ → Slice n := fun _ => Y
  obtain ⟨z, hz⟩ := embedding_interior ho hp
  have hw : SmoothMotionAt W 0 := by
    obtain ⟨Z, hZ⟩ := hm
    exact ⟨fun _ => Z, Eventually.of_forall (fun _ y => (hZ y).1),
      fun y => (hZ y).2.1.comp (f := Prod.snd) (0, y.val) contDiffAt_snd⟩
  have hg : Radial.Regular W z 0 :=
    ⟨hw, hm, ho, hz, radial_bijective ho hi hp hz⟩
  obtain ⟨δ, D, B, hδ, hD, hb⟩ := radius_bounds hg.spatial hg.positive
  refine ⟨Y, δ, D, K, B, rfl, hδ, hD, hK, hpos, ho, hi, hm, hκ, hd, hmem, z,
    Radial.radius W z 0, ?_, fun u => ⟨(hb u).1, hg.spatial u, (hb u).2⟩⟩
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := hg.onto y
    exact ⟨u, (hg.radial u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨Radial.label W z 0 u, hg.radial u⟩

end ChristoffelMinkowski.Spherical
