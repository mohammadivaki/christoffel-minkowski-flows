module

public import ChristoffelMinkowski.AFJVariation
public import ChristoffelMinkowski.Orbit
public import ChristoffelMinkowski.SupportCriterion
import Mathlib.Tactic.Linarith

/-!
# Uniqueness up to translation after (6.6)

For smooth supports with positive principal radii we prove the uniqueness
statement of Alexandrov, Fenchel and Jessen used in Section 6, given the
Newton tensor data for integration by parts. Degree two suffices for
equality of the forms when their traces agree. Along each great circle
the support difference then solves g″ + g = 0.
-/

@[expose] public section
noncomputable section

open Set Metric InnerProductSpace Real
open scoped RealInnerProductSpace
namespace ChristoffelMinkowski.Spherical

namespace AFJ

open Homotopy
variable {n k : ℕ} {f : Ambient n → ℝ} {u : Directions n}
    {L : Ambient n →L[ℝ] ℝ}

private theorem circle_lower (hd : HasFDerivAt f L u.val)
    (hr : ∀ (a b : Directions n) (ho : ⟪a.val, b.val⟫ = 0),
      HasRadius a b ho (fun z => f z.val) 0)
    (v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (T : ℝ) (hT : T ∈ Icc 0 π) :
    f u.val * cos T + L v.val * sin T ≤ f (circle u v ho T).val := by
  let c (t) := (circle u v ho t).val
  have h₀ : c 0 = u.val := by simp [c, circle]
  have hc : HasDerivAt c v.val 0 := by
    simpa [c, circle] using!
      (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
  have hd' : HasFDerivAt f L (c 0) := by rw [h₀]; exact hd
  have h := Approximation.comparison (g := f ∘ c) hT
    (Approximation.radius_along_circle (h := fun z => f z.val)
      (fun a b h => ⟨0, le_rfl, hr a b h⟩) u v ho)
  rw [(hd'.comp_hasDerivAt 0 hc).deriv, Function.comp_apply, h₀] at h
  exact h

/-- A function with vanishing support Hessian is the restriction of
a linear functional. The initial data on all circles through u are
the value and the tangential derivative there. -/
theorem linear_of_radius_zero (hd : HasFDerivAt f L u.val)
    (hr : ∀ (a b : Directions n) (ho : ⟪a.val, b.val⟫ = 0),
      HasRadius a b ho (fun z => f z.val) 0)
    (v₀ : Directions n) (ho₀ : ⟪u.val, v₀.val⟫ = 0) :
    ∃ c : Ambient n, ∀ w : Directions n, f w.val = ⟪c, w.val⟫ := by
  let c := (f u.val - L u.val) • u.val + (toDual ℝ (Ambient n)).symm L
  have hu : ⟪c, u.val⟫ = f u.val := by
    simp [c, inner_add_left, real_inner_smul_left, toDual_symm_apply]
  have hr' (a b : Directions n) (ho : ⟪a.val, b.val⟫ = 0) :
      HasRadius a b ho (fun z => -f z.val) 0 := by
    simpa only [neg_one_mul, neg_zero] using radius_scale (-1) (hr a b ho)
  have he (v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (T : ℝ) (hT : T ∈ Icc 0 π) :
      f (circle u v ho T).val = ⟪c, (circle u v ho T).val⟫ := by
    have hv : ⟪c, v.val⟫ = L v.val := by
      simp [c, inner_add_left, real_inner_smul_left, toDual_symm_apply, ho]
    have hlo := circle_lower hd hr v ho T hT
    have hhi := circle_lower hd.neg hr' v ho T hT
    change -f u.val * cos T + (-L v.val) * sin T ≤ -f (circle u v ho T).val at hhi
    change f (circle u v ho T).val = ⟪c, cos T • u.val + sin T • v.val⟫
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, hv]
    linarith
  refine ⟨c, fun w => ?_⟩
  rcases Approximation.circle_or_parallel u w with rfl | rfl | ⟨v, ho, T, hT, rfl⟩
  · exact hu.symm
  · simpa [circle] using he v₀ ho₀ π ⟨Real.pi_pos.le, le_rfl⟩
  · exact he v ho T hT

/-- The order two calculation settles the Christoffel problem. -/
theorem degree_one (hn : 0 < n) (h₂ : NewtonData n 2) : AFJ n 1 := by
  intro B D hB hD he
  obtain ⟨U⟩ := h₂ B D hB hD
  obtain ⟨V⟩ := h₂ D B hD hB
  obtain ⟨u⟩ := directions_nonempty n
  let i : Fin n := ⟨0, hn⟩
  let e := U.N.frame u
  let v : Directions n := ⟨e i, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪u.val, v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  have hd : DifferentiableAt ℝ (fun x => D.s x - B.s x) u.val :=
    ((D.smooth u).differentiableAt (by simp)).sub ((B.smooth u).differentiableAt (by simp))
  obtain ⟨c, hc⟩ := linear_of_radius_zero hd.hasFDerivAt (U.difference_radius V he) v ho
  exact ⟨c, fun w => by linarith [hc w]⟩

/-- For higher degrees the ordered radii can belong to distinct principal
frames. The integrated comparison gives equality of the traces. -/
theorem of_newton (hk : 0 < k) (hkn : k ≤ n) (h₂ : NewtonData n 2)
    (hN : 1 < k → NewtonData n k) : AFJ n k := by
  have h₁ := degree_one (hk.trans_le hkn) h₂
  rcases (show 1 ≤ k from hk).eq_or_lt with he | ht
  · exact he ▸ h₁
  intro B D hB hD he
  obtain ⟨A⟩ := hN ht B D hB hD
  obtain ⟨G⟩ := hN ht D B hD hB
  exact h₁ B D hB hD (A.trace_eq G hk hkn hB hD he)

end AFJ

end ChristoffelMinkowski.Spherical
