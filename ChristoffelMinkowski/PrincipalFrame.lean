module

public import ChristoffelMinkowski.NewtonCodazzi
public import ChristoffelMinkowski.Orbit
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Principal radii from a lower bound on the support Hessian

The support Hessian defines a symmetric endomorphism of each tangent space.
We diagonalize it at a single normal. Testing the lower bound on the unit
eigenvectors then bounds every principal radius.
-/

public section
noncomputable section

open InnerProductSpace Metric
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

variable {n : ℕ}

/-- The diagonalization is valid without a sign assumption on the form. -/
theorem diagonalize_radius {g : Ambient n → ℝ} (hg : Newton.Smooth g) (u : Directions n) :
    ∃ (r : Fin n → ℝ) (e : OrthonormalBasis (Fin n) ℝ (Tangent u)),
      ∀ v : Tangent u, ‖v‖ = 1 →
        WeakLimit.radius g u v.val = ∑ i, r i * ⟪e i,v⟫ ^ 2 := by
  let Q := Newton.hess g u + g u.val • Newton.metric u
  let T : Tangent u →ₗ[ℝ] Tangent u :=
    ((toDual ℝ (Tangent u)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Q).toLinearMap
  have hT (v w : Tangent u) : ⟪T v,w⟫ = Newton.hess g u v w + g u.val * ⟪v,w⟫ := by
    change ⟪(toDual ℝ (Tangent u)).symm (Q v),w⟫ = _
    rw [toDual_symm_apply]
    rfl
  have hsym : T.IsSymmetric := by
    intro v w
    rw [real_inner_comm (T w) v, hT, hT, Newton.hess_symm hg v w, real_inner_comm v w]
  have hn : Module.finrank ℝ (Tangent u) = n := by
    let : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨by simp [Ambient]⟩
    exact Submodule.finrank_orthogonal_span_singleton (n := n) (norm_ne_zero_iff.mp (by simp))
  let e := hsym.eigenvectorBasis hn
  let r := hsym.eigenvalues hn
  have he (i : Fin n) : T (e i) = r i • e i := hsym.apply_eigenvectorBasis hn i
  refine ⟨r, e, fun v hv => ?_⟩
  have hr : WeakLimit.radius g u v.val = ⟪T v,v⟫ := by
    rw [hT, Newton.hess_apply, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, mul_one]
    rfl
  rw [hr, ← e.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsym v (e i), he, real_inner_smul_right, real_inner_comm v (e i), sq, mul_assoc]

/-- A positive lower bound in every unit tangent direction is a lower
bound for all principal radii in the sense of the support equation. -/
theorem principalRadii_of_lower_bound (s : C(Directions n, ℝ))
    (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ (extend s) u.val)
    (u : Directions n) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∀ v : Directions n, ⟪v.val,u.val⟫ = 0 →
      ρ ≤ WeakLimit.radius (extend s) u v.val) :
    ∃ r, PrincipalRadii s u r ∧ ∀ i, ρ ≤ r i := by
  obtain ⟨r, e, he⟩ := diagonalize_radius (g := extend s) hs u
  have hr (i : Fin n) : ρ ≤ r i := by
    let v : Directions n := ⟨e i, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
    have ho : ⟪u.val,v.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
    have hi := (h v (by rw [real_inner_comm, ho])).trans_eq (he (e i) (e.norm_eq_one i))
    simpa only [e.inner_eq_ite, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hi
  refine ⟨r, ⟨fun i => hρ.trans_le (hr i), e, fun v ho => ?_⟩, hr⟩
  have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
  rw [← he (tangentVector u v ho) hn]
  simpa only [extend_dir] using! WeakLimit.hasRadius_ambient u v ho (hs u)

end ChristoffelMinkowski.Spherical
