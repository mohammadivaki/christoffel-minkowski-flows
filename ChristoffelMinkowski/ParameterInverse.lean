module

public import ChristoffelMinkowski.LocalFlow
public import ChristoffelMinkowski.ImmersionInverse

/-!
# Smooth coordinates on an immersed hypersurface

A tangent vector to the parametrization is orthogonal to the supporting
normal. Extending the parametrization in the normal direction gives a
smooth local inverse in the ambient space.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation Homotopy
variable {n : ℕ}

/-- A great circle through u with the prescribed initial velocity w. -/
theorem InitialSphere.tangent (u : Directions n) (w : Ambient n) (hw : ⟪u.val, w⟫ = 0) :
    ∃ c : ℝ → Directions n, c 0 = u ∧ HasDerivAt (fun r => (c r).val) w 0 := by
  by_cases h : w = 0
  · subst w
    exact ⟨fun _ => u, rfl, hasDerivAt_const _ _⟩
  let v : Directions n := ⟨‖w‖⁻¹ • w, by simp [norm_smul, h]⟩
  have ho : ⟪u.val, v.val⟫ = 0 := by simp [v, real_inner_smul_right, hw]
  let f := fun r : ℝ => r * ‖w‖
  refine ⟨fun r => circle u v ho (f r), Subtype.ext (by simp [circle, f]), ?_⟩
  have hd : HasDerivAt (fun r => (circle u v ho r).val) v.val (f 0) := by
    simpa [f, circle] using!
      (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
  have hf : HasDerivAt f ‖w‖ 0 := by simpa [f] using (hasDerivAt_id' (0 : ℝ)).mul_const ‖w‖
  exact (hd.scomp 0 hf).congr_deriv (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) w)

theorem immersed_inverse {X : C(Directions n, Ambient n)} {ν : Directions n → Directions n}
    (hi : Immersed X) (ho : Embedding.Outward X ν) (y : Directions n) :
    ∃ f : Ambient n → Ambient n, ContDiffAt ℝ ∞ f (X y) ∧
      ∀ᶠ z : Directions n in 𝓝 y, f (X z) = z.val := by
  obtain ⟨Z, hz⟩ := hi
  have ht (w : Ambient n) (hw : w ∈ Tangent y) :
      ⟪(ν y).val, fderiv ℝ Z y.val w⟫ = 0 := by
    obtain ⟨c, hc, hp⟩ := InitialSphere.tangent y w
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)
    have hZ : HasFDerivAt Z (fderiv ℝ Z y.val) (c 0).val := by
      rw [hc]
      exact ((hz y).2.1.differentiableAt (by simp)).hasFDerivAt
    have hh := (hZ.comp_hasDerivAt (f := fun r => (c r).val) 0 hp).inner ℝ
      (hasDerivAt_const (0 : ℝ) (ν y).val)
    have hm : IsLocalMax (fun r => ⟪Z (c r).val, (ν y).val⟫) 0 := by
      refine Eventually.of_forall fun r => ?_
      dsimp only
      rw [hc, (hz y).1, (hz (c r)).1]
      exact ho.supporting y (c r)
    rw [real_inner_comm]
    simpa using hm.hasDerivAt_eq_zero hh
  obtain ⟨f, hf, he⟩ := smooth_left_inverse y (hz y).2.1 (hz y).2.2 (ν y) ht
  rw [(hz y).1] at hf
  refine ⟨f, hf, ?_⟩
  filter_upwards [he] with z h
  rwa [← (hz z).1]

end ChristoffelMinkowski.Spherical
