module

public import ChristoffelMinkowski.MovingFrame
public import ChristoffelMinkowski.SignedGeometry
import Mathlib.Tactic.Ring

/-!
# Changes of orthonormal basis for the shape operator

At a fixed point of the hypersurface choose an orthonormal principal basis.
Along a geodesic its parallel transport remains orthonormal. We compare
the transported frame with a principal frame at the new point.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Evolution Pinching UnitGradient

variable {n : ℕ} {u x : Ambient n} {a e : Fin n → Ambient n} {N : Ambient n → Ambient n}
    {κ : Fin n → ℝ}

structure TangentFrame (u : Ambient n) (a : Fin n → Ambient n) : Prop where
  unit : ⟪u,u⟫ = 1
  tangent : ∀ i, ⟪u,a i⟫ = 0
  orthogonal : ∀ i j, ⟪a i,a j⟫ = if i = j then 1 else 0

namespace TangentFrame

theorem expansion (h : TangentFrame u a) (v : Ambient n) (hv : ⟪u,v⟫ = 0) :
    (∑ i, ⟪v,a i⟫ • a i) = v := by
  let f : Fin (n+1) → Ambient n := Fin.cons u a
  have ha : Orthonormal ℝ f := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    have hz (i) : ⟪a i,u⟫ = 0 := by rw [real_inner_comm, h.tangent]
    have hn (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [f, Fin.cons_zero, Fin.cons_succ, h.unit, h.tangent, h.orthogonal, hz,
        Fin.succ_inj, ite_eq_right (Fin.succ_ne_zero _), ite_eq_right (hn _), ite_true]
  have hc : Fintype.card (Fin (n+1)) = Module.finrank ℝ (Ambient n) := by simp [Ambient]
  have he := (OrthonormalBasis.mk ha
    (ha.linearIndependent.span_eq_top_of_card_eq_finrank' hc).ge).sum_repr' v
  simpa only [OrthonormalBasis.coe_mk, Fin.sum_univ_succ, f, Fin.cons_zero, Fin.cons_succ,
    hv, zero_smul, zero_add, real_inner_comm v (a _)] using he

theorem inner (h : TangentFrame u a) (v w : Ambient n) (hv : ⟪u,v⟫ = 0) :
    ⟪v,w⟫ = ∑ i, ⟪v,a i⟫ * ⟪w,a i⟫ := by
  conv_lhs => rw [← h.expansion v hv]
  rw [sum_inner]
  exact sum_congr rfl fun _ _ => by rw [real_inner_smul_left, real_inner_comm _ w]

end TangentFrame

structure PrincipalBasis (N : Ambient n → Ambient n) (x : Ambient n)
    (κ : Fin n → ℝ) (a : Fin n → Ambient n) : Prop extends TangentFrame (N x) a where
  eigen : ∀ i, fderiv ℝ N x (a i) = κ i • a i

namespace PrincipalBasis

variable (ha : PrincipalBasis N x κ a)

include ha in
theorem weingarten (v : Ambient n) (hv : ⟪N x,v⟫ = 0) :
    fderiv ℝ N x v = ∑ i, (⟪v,a i⟫ * κ i) • a i := by
  conv_lhs => rw [← ha.expansion v hv]
  simp only [map_sum, map_smul, ha.eigen, smul_smul]

include ha in
theorem tangent_derivative (v : Ambient n) (hv : ⟪N x,v⟫ = 0) :
    ⟪N x,fderiv ℝ N x v⟫ = 0 := by
  simp only [ha.weingarten v hv, inner_sum, real_inner_smul_right, ha.tangent, mul_zero,
    sum_const_zero]

include ha in
theorem spectral {P : Pinching.Frame n} (hp : P.κ = κ) (he : TangentFrame (N x) e) :
    Spectral P (fun i j => form N x (e i) (e j)) := by
  refine ⟨fun j i => ⟪e i,a j⟫, fun i j =>
    (ha.inner _ _ (he.tangent i)).symm.trans (he.orthogonal i j), ?_, ?_⟩
  · intro j
    have hh := he.inner (a j) (a j) (ha.tangent j)
    simpa only [ha.orthogonal, ite_true, real_inner_comm (a j)] using hh.symm
  · intro i j
    change form N x (e i) (e j) = _
    rw [form, ha.weingarten _ (he.tangent i), sum_inner, hp]
    exact sum_congr rfl fun _ _ => by
      rw [real_inner_smul_left, real_inner_comm (e j), mul_comm _ (κ _)]

include ha in
theorem derivative_expansion (he : TangentFrame (N x) e) (i : Fin n) :
    fderiv ℝ N x (e i) = ∑ j, form N x (e i) (e j) • e j :=
  (he.expansion _ (ha.tangent_derivative _ (he.tangent i))).symm

end PrincipalBasis
end ChristoffelMinkowski.Spherical
