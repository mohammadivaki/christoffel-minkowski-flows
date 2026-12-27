module

public import ChristoffelMinkowski.RadialEvolution
public import ChristoffelMinkowski.LabelUniqueness

/-!
# Chord and angle estimates in radial coordinates

Pinching and the upper bound for the speed bound the principal radii
from below. We use the interior ball to control the width and hence
obtain a uniform interior tangent ball. The same interior ball bounds
the cosine of the angle between a ray and the outward normal from below.
-/

public section
noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {I : Set ℝ}
    {δ D ε U : ℝ} {z : Ambient n} {t : ℝ}

theorem uniform_chord (hk : 0 < k) (hkn : k ≤ n) (hδ : 0 < δ) (hε : 0 < ε)
    (hw : ∀ t ∈ I, SolvesAt k φ W t) (hz : ∀ t ∈ I, ∃ z, closedBall z (2 * δ) ⊆ body (W t))
    (hpin : ∀ t ∈ I, ∀ y i, ε * (∑ j, (W t).κ y j) ≤ (W t).κ y i)
    (hu : ∀ t ∈ I, ∀ y, speedF k W t y ≤ U) :
    ∃ ρ > 0, ∀ t ∈ I, ∀ y x,
      0 ≤ ⟪(W t).X y - (W t).X x, ((W t).ν y).val⟫ ∧
      2 * ρ * ⟪(W t).X y - (W t).X x, ((W t).ν y).val⟫ ≤ ‖(W t).X y - (W t).X x‖ ^ 2 := by
  let A := (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹
  have hA : 0 < A := inv_pos.mpr (mul_pos hε
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.choose_pos hkn) _))
  let C := max 1 (A * U)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let ρ := min δ C⁻¹
  have hρ : 0 < ρ := lt_min hδ (inv_pos.mpr hC)
  refine ⟨ρ, hρ, fun t ht y x => ?_⟩
  have : Nonempty (Directions n) := ⟨y⟩
  have h := hw t ht
  obtain ⟨z,hball⟩ := hz t ht
  have hr (u) : ∃ r, PrincipalRadii (Embedding.support (W t).X) u r ∧ ∀ i, ρ ≤ r i := by
    obtain ⟨a, ha⟩ := (Embedding.support_max (W t).X u).1
    have hc : Embedding.Contact (W t).X u a := fun b =>
      ((Embedding.support_max _ u).2 (mem_range_self b)).trans_eq ha.symm
    rw [← h.outward.unique u a hc]
    refine ⟨_, h.radii a, fun i => ?_⟩
    have hκ (j) : 0 < (W t).κ a j := inv_pos.mp ((h.radii a).1 j)
    have hle : (W t).κ a i ≤ A * speedF k W t a :=
      (curvatureSpeed_comparison hk hkn hκ hε (hpin t ht a) i).2
    exact (min_le_right _ _).trans (inv_anti₀ (hκ i)
      (hle.trans ((mul_le_mul_of_nonneg_left (hu t ht a) hA.le).trans (le_max_right _ _))))
  have hwidth (u) : 2 * ρ ≤ Embedding.support (W t).X u + Embedding.support (W t).X (-u) := by
    have hb := (Curvature.closedBall_iff (s := Embedding.support (W t).X)
      (show 0 ≤ 2 * δ by positivity) (fun _ => Iff.rfl)).mp hball
    have hm := hb (-u)
    rw [coe_neg_sphere, inner_neg_right] at hm
    have hd : ρ ≤ δ := min_le_left _ _
    linarith only [hδ, hd, hb u, hm]
  have hs (a) (u : Directions n) : ⟪(W t).X a, u.val⟫ ≤ Embedding.support (W t).X u :=
    (Embedding.support_max _ _).2 (mem_range_self a)
  exact Label.normal_chord hρ hr (hwidth _) (hs y)
    (Embedding.contact_value (h.outward.supporting y)).symm (hs x)
    (Embedding.contact_value (h.outward.supporting x)).symm

theorem cosine_lower (h : Regular W z t) (hw : SolvesAt k φ W t) (hδ : 0 < δ)
    (hD : 0 < D) (hz : closedBall z (2 * δ) ⊆ body (W t))
    (hd : ∀ y, ‖(W t).X y - z‖ ≤ D) (u : Directions n) :
    2 * δ / D ≤ ⟪u.val, ((W t).ν (label W z t u)).val⟫ := by
  have hh := height_lower hw (show 0 ≤ 2 * δ by positivity) hz (label W z t u)
  rw [height, h.radial, add_sub_cancel_left, real_inner_smul_left] at hh
  have hr : radius W z t u.val ≤ D := by
    rw [radius, direction_unit]
    exact hd _
  rw [div_le_iff₀ hD, mul_comm _ D]
  exact hh.trans (mul_le_mul_of_nonneg_right hr (h.angle u).le)

end ChristoffelMinkowski.Continuation.Radial
