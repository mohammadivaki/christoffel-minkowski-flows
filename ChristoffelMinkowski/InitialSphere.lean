module

public import ChristoffelMinkowski.LocalTheory
public import ChristoffelMinkowski.ParameterInverse

/-!
# The initial unit sphere in Section 7

The unit sphere has radial function one, all principal curvatures one
and density pₖ(1,…,1). The same compact curvature set and the same bounds
on the derivatives of the radial function work for every k.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation Homotopy

def unitSphere (n : ℕ) : C(Directions n, Ambient n) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

namespace InitialSphere

variable {n : ℕ}

theorem contact (u : Directions n) : Embedding.Contact (unitSphere n) u u := by
  intro v
  change ⟪v.val, u.val⟫ ≤ ⟪u.val, u.val⟫
  simpa using real_inner_le_norm v.val u.val

theorem support (u : Directions n) : Embedding.support (unitSphere n) u = 1 := by
  have : Nonempty (Directions n) := directions_nonempty _
  rw [Embedding.contact_value (contact u)]
  change ⟪u.val, u.val⟫ = 1
  simp

theorem outward (n : ℕ) : Embedding.Outward (unitSphere n) id where
  supporting := contact
  width u := by rw [support, support]; norm_num
  tangent := tangent

theorem principal (y : Directions n) :
    PrincipalRadii (Embedding.support (unitSphere n)) (id y) (fun _ : Fin n => (1 : ℝ)⁻¹) := by
  rw [funext (@support n)]
  change PrincipalRadii (fun _ => 1) y (fun _ => (1 : ℝ)⁻¹)
  simpa only [inv_one] using principal_constant y zero_lt_one

def slice (n k : ℕ) : Slice n where
  X := unitSphere n
  D _ := 0
  ν := id
  κ _ _ := 1
  p := ⟨fun _ => pk k (fun _ : Fin n => 1), continuous_const⟩

theorem initial (n k : ℕ) :
    Initial k (slice n k) (1/2) 1 {fun _ => 1} (fun _ => 1) := by
  refine ⟨outward n, Subtype.val_injective, ⟨id, fun _ => ⟨rfl, contDiffAt_id, by simp only [fderiv_id]; exact fun _ _ _ _ h => h⟩⟩,
    principal, ?_, fun _ => rfl, 0, fun _ => 1, ?_, ?_⟩
  · intro u
    refine ⟨fun _ => 1, ?_, rfl⟩
    change PrincipalRadii (Embedding.support (unitSphere n)) u _
    rw [funext (@support n)]
    exact principal_constant u zero_lt_one
  · simp only [one_smul, zero_add]
    rfl
  · intro y
    refine ⟨by norm_num, contDiffAt_const, fun m => ?_⟩
    cases m with
    | zero => rw [norm_iteratedFDeriv_zero, norm_one]
    | succ m => simp [iteratedFDeriv_succ_const]

end InitialSphere

/-- The inclusion of the unit sphere is admissible initial data for (1.8). -/
theorem initial_sphere (n k : ℕ) : InitialEmbedding k (unitSphere n) := by
  refine ⟨InitialSphere.slice n k, 1/2, 1, {fun _ => 1}, fun _ => 1, rfl,
    by norm_num, zero_lt_one, isCompact_singleton, ?_, InitialSphere.initial n k⟩
  rintro v hv i
  rw [mem_singleton_iff.mp hv]
  exact zero_lt_one

end ChristoffelMinkowski.Spherical
