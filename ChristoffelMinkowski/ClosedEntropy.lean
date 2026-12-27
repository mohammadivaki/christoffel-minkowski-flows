module

public import ChristoffelMinkowski.ClosedEntropyMinimum
public import ChristoffelMinkowski.PaperSphere
public import ChristoffelMinkowski.FullHomotopy

/-!
# Lemma 7.1 with the minimum over the whole body Lτ

We keep the entropy points from the proof of Lemma 7.1. At each parameter
they minimize the unscaled entropy on the closed body, including every
boundary point at which the integral is finite. We also include the
endpoint τ = 1 in the minimization, as in the proof of Corollary 1.2.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Homotopy Spherical Approximation

variable {n k : ℕ} {φ : Directions n → ℝ}

private theorem cont_root (k : ℕ) (hs : Smooth φ) (hp : ∀ u, 0 < φ u) :
    Continuous (root k φ) := by
  have hc : Continuous (fun u : Directions n => radial φ u.val) :=
    continuous_iff_continuousAt.mpr fun u => ((smooth_iff.mp hs) u).continuousAt.comp
      (f := Subtype.val) continuous_subtypeVal.continuousAt
  simp only [radial_val] at hc
  exact hc.rpow_const (fun u => Or.inl (hp u).ne')

private theorem root_radial (k : ℕ) (φ : Directions n → ℝ) :
    Approximation.root k (radial φ) = root k φ := by
  funext u
  rw [Approximation.root, radial_val, root]

private theorem weak_root (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 ≤ radius (root k φ) u v ho) :
    ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (Approximation.root k (radial φ)) r := by
  rw [root_radial]
  exact fun u v ho => ⟨_, hc u v ho, root_radius k hs hp _ _ _⟩

/-- Existence and uniqueness in the minimization on p. 2391. The unique
minimizer over the entire body is in its interior. -/
theorem closed_entropy_minimizers (hk : 0 < k)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 ≤ radius (root k φ) u v ho)
    {τ : ℝ} (ht : τ ∈ Icc (0 : ℝ) 1) :
    let s := interpolate (root k φ) τ
    (∃! v, v ∈ body s ∧ IsMinOn (closedEnergy (area n) k s) (body s) v) ∧
      ∀ v, ClosedEntropyPoint (area n) k s v ↔ EntropyPoint (area n) k s v := by
  have hR : ChristoffelMinkowski.Support.IsSupport (body (root k φ)) (root k φ) := by
    have H := isSupport_interpolate_root (smooth_iff.mp hs)
      (by simpa only [radial_val] using hp) (weak_root hs hp hc) (right_mem_Icc.mpr zero_le_one)
    rw [interpolate_one,root_radial] at H
    exact H
  have he : density k (root k φ) 0 = φ := by
    funext u
    rw [density,gap,inner_zero_left,sub_zero,root]
    exact density_root hk (hp u)
  exact closedMinimizers hk (cont_root k hs hp) (fun u => Real.rpow_pos_of_pos (hp u) _)
    hR (by rw [moment,he]; exact hm) ht

/-- Lemma 7.1. The minimizer over the closed body depends continuously
on τ and equals the origin at both endpoints. For τ < 1 the translated
density ψ satisfies the strict support Hessian inequality for ψ^(−1/k). -/
theorem lemma_7_1_closed (hk : 0 < k)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 ≤ radius (root k φ) u v ho) :
    ∃ z : ℝ → Ambient n, ContinuousOn z (Icc (0 : ℝ) 1) ∧ z 0 = 0 ∧ z 1 = 0 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, let s := interpolate (root k φ) τ
        z τ ∈ interior (body s) ∧ moment (area n) k s (z τ) = 0 ∧
        ∀ v, v ∈ body s ∧ IsMinOn (closedEnergy (area n) k s) (body s) v ↔ v = z τ) ∧
      ∀ τ ∈ Ico (0 : ℝ) 1, let ψ := density k (interpolate (root k φ) τ) (z τ)
        ‖z τ‖ ≤ 1 + sSup (range (root k φ)) ∧ Smooth ψ ∧ (∀ u, 0 < ψ u) ∧
        (∫ u : Directions n, ψ u • u.val ∂area n) = 0 ∧
        ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 < radius (root k ψ) u v ho := by
  obtain ⟨z,he,hd,h₁,_,_⟩ := Spherical.lemma_7_1 hk (smooth_iff.mp hs)
    (by simpa only [radial_val] using hp) (by simpa only [radial_val] using hm) (weak_root hs hp hc)
  rw [root_radial] at he hd
  have h₀ : z 0 = 0 := by
    apply Spherical.initial_entropy_point hk
    have h : interpolate (root k φ) 0 = fun _ => 1 := by funext u; simp [interpolate]
    rw [← h]
    exact he 0 (left_mem_Icc.mpr zero_le_one)
  have hz : ContinuousOn z (Icc (0 : ℝ) 1) := by
    refine continuousOn_entropy (area n) hk (cont_root k hs hp) he
      ⟨max 0 (1 + sSup (range (root k φ))), ?_⟩
    intro τ hτ
    rcases hτ.2.eq_or_lt with rfl | hl
    · rw [h₁,norm_zero]
      exact le_max_left _ _
    exact (hd τ ⟨hτ.1,hl⟩).1.trans (le_max_right _ _)
  refine ⟨z,hz,h₀,h₁,?_,?_⟩
  · intro τ hτ
    have hi := interpolate_continuous (cont_root k hs hp) τ
    exact ⟨(he τ hτ).1, EntropyPoint.moment_eq_zero (area n) hk hi (he τ hτ),
      EntropyPoint.closed_iff (area n) hk hi (he τ hτ)⟩
  · intro τ hτ
    obtain ⟨hb,hD⟩ := hd τ hτ
    let ψ := extension k (radial φ) (τ,z τ)
    have hψ : density k (interpolate (root k φ) τ) (z τ) = fun v => ψ v.val := by
      rw [← root_radial]
      rfl
    dsimp only
    rw [hψ]
    refine ⟨hb, fun u => ⟨ψ,hD.smooth u,Eventually.of_forall fun _ => rfl⟩,
      hD.positive,hD.moment,fun u v ho => ?_⟩
    obtain ⟨r, hr, hR⟩ := hD.strict u v ho
    exact (Paper.radius_eq hR).symm ▸ hr

end ChristoffelMinkowski.Paper
