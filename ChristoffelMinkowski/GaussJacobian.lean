module

public import ChristoffelMinkowski.SphereChange
public import ChristoffelMinkowski.GaussEmbedding
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Jacobian of the inverse angular map

In a principal frame at the normal v the differential of the inverse
Gauss map acts by the principal radii. Radial projection divides these
vectors by the distance to the origin and adds a multiple of the unit
ray u. The radial vector v is mapped to u by the homogeneous extension.
Subtracting the multiples of u leaves a triangular determinant.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical RadialSlice

variable {n : ℕ} {u v : Directions n}

private theorem ambient_basis (v : Directions n)
    (e : OrthonormalBasis (Fin n) ℝ (Tangent v)) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℝ (Ambient n),
      b 0 = v.val ∧ ∀ i : Fin n, b i.succ = (e i).val := by
  let a : Fin (n+1) → Ambient n := Fin.cons v.val (fun i => (e i).val)
  have he (i) : ⟪v.val, (e i).val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  have ha : Orthonormal ℝ a := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [a]
    · simp [a, he, Ne.symm (Fin.succ_ne_zero _)]
    · simp [a]
      rw [real_inner_comm, he]
    · simp only [a, Fin.cons_succ, Fin.succ_inj]
      exact e.inner_eq_ite _ _
  have hs := ha.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Ambient])
  exact ⟨OrthonormalBasis.mk ha hs.ge, by simp [a], fun i => by simp [a]⟩

private theorem angular_det (L : Ambient n →L[ℝ] Ambient n)
    (e : OrthonormalBasis (Fin n) ℝ (Tangent v)) (r : Fin n → ℝ)
    (hr : L v.val = u.val)
    (he : ∀ i, ∃ d : ℝ, L (e i).val = r i • (e i).val + d • u.val) :
    L.det = ⟪v.val,u.val⟫ * ∏ i, r i := by
  obtain ⟨b,hb,hb'⟩ := ambient_basis v e
  choose d hd using he
  let M := (LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap)ᵀ
  let a : Fin (n+1) → Ambient n := Fin.cons u.val (fun i => r i • (e i).val)
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of (fun i j => ⟪b j, a i⟫)
  have hM (i j) : M i j = ⟪b j, L (b i)⟫ := by
    simp only [M, Matrix.transpose_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  have hm : M.det = A.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons (α := fun _ => ℝ) 0 d) 0
      (Fin.cons_zero _ _)
    intro i j
    rw [hM]
    cases i using Fin.cases
    · simp [A, a, hb, hr]
    · simp [A, a, hb', hd, inner_add_right, real_inner_smul_right]
  have hA (i : Fin n) (j : Fin (n+1)) :
      A i.succ j = r i * if j = i.succ then 1 else 0 := by
    simp only [A, Matrix.of_apply, a, Fin.cons_succ, real_inner_smul_right, ← hb',
      b.inner_eq_ite]
  have ht : A.IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    cases i using Fin.cases
    · exact (Fin.not_lt_zero _ hj).elim
    · rw [hA, ite_eq_right hj.ne, mul_zero]
  have heq : L.det = M.det := by rw [show M = _ from rfl, Matrix.det_transpose,
    LinearMap.det_toMatrix]
  rw [heq, hm, Matrix.det_of_isUpperTriangular ht, Fin.prod_univ_succ]
  simp only [hA, ite_true, mul_one]
  simp [A, a, hb]

variable (B : WeakLimit.Support (Ambient n) n)

/-- Radial projection of the inverse Gauss map, extended with degree one. -/
def inverseCone (x : Ambient n) : Ambient n := ‖x‖ • unit (B.gauss (unit x))

private theorem gauss_nonzero (w : Directions n) : B.gauss w.val ≠ 0 := by
  intro he
  have h := B.positive w
  rw [← B.gauss_normal w, he, inner_zero_left] at h
  exact lt_irrefl _ h

theorem inverseCone_smooth (w : Directions n) : ContDiffAt ℝ ∞ (inverseCone B) w.val := by
  have hn := tube_ne (tube_sphere n w.prop)
  have hg : ContDiffAt ℝ ∞ B.gauss (unit w.val) := by simpa [unit] using B.gauss_smooth w
  have hh : B.gauss (unit w.val) ≠ 0 := by simpa [unit] using gauss_nonzero B w
  exact (contDiffAt_norm ℝ hn).smul ((unit_smooth hh).comp (f := B.gauss ∘ unit) w.val
    (hg.comp _ (unit_smooth hn)))

private theorem inverseCone_dir (w : Directions n) :
    inverseCone B w.val = unit (B.gauss w.val) := by simp [inverseCone, unit]

private theorem inverseCone_tangent {ρ : ℝ} (hρ : 0 < ρ) (h : B.gauss v.val = ρ • u.val)
    (i : Fin n) : ∃ d : ℝ, fderiv ℝ (inverseCone B) v.val (Newton.basis B v i).val =
      (B.radii v i / ρ) • (Newton.basis B v i).val + d • u.val := by
  let w := (Newton.basis B v i).val
  have hw : ⟪v.val,w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (Newton.basis B v i).prop
  have hd : HasDerivAt (fun t => unit (ray v w t)) w 0 := by
    have hc := curve_deriv v w
    rw [tangent, hw, zero_smul, sub_zero] at hc
    apply hc.congr_of_eventuallyEq
    have hm : ray v w 0 ∈ tube n := by rw [ray_zero]; exact tube_sphere n v.prop
    filter_upwards [(ray_deriv v w).continuousAt.eventually ((tube_open n).mem_nhds hm)] with t ht
    exact (directionOf_val ht).symm
  let X := fun t => B.gauss (unit (ray v w t))
  have hg : HasDerivAt X (B.radii v i • w) 0 := by
    have hs : HasFDerivAt B.gauss (fderiv ℝ B.gauss v.val) (unit (ray v w 0)) := by
      simpa [unit] using ((B.gauss_smooth v).differentiableAt (by simp)).hasFDerivAt
    apply (hs.comp_hasDerivAt 0 hd).congr_deriv
    exact congrArg Subtype.val (B.dGauss_eigen v i)
  have he : X 0 = ρ • u.val := by simp [X, unit, h]
  have hn : ‖X 0‖ = ρ := by
    rw [he, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  have hx : X 0 ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hρ)
  let c := fun t => ‖ray v w t‖ * ‖X t‖⁻¹
  have hc : DifferentiableAt ℝ c 0 :=
    (norm_ray_deriv v w).differentiableAt.mul
      ((hg.differentiableAt.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx))
  have hL : HasFDerivAt (inverseCone B) (fderiv ℝ (inverseCone B) v.val) (ray v w 0) := by
    rw [ray_zero]
    exact ((inverseCone_smooth B v).differentiableAt (by simp)).hasFDerivAt
  have hp := hc.hasDerivAt.smul hg
  have hfun : (inverseCone B) ∘ ray v w = fun t => c t • X t := by
    funext t
    simp only [Function.comp_apply, c, mul_smul, inverseCone, unit, X]
  have heq := (hL.comp_hasDerivAt 0 (ray_deriv v w)).unique
    (hp.congr_of_eventuallyEq (EventuallyEq.of_eq hfun))
  refine ⟨deriv c 0 * ρ, ?_⟩
  have hc0 : c 0 = ρ⁻¹ := by simp [c, hn]
  rw [hc0, he, smul_smul, smul_smul, inv_mul_eq_div] at heq
  exact heq

private theorem inverseCone_normal {ρ : ℝ} (hρ : 0 < ρ) (h : B.gauss v.val = ρ • u.val) :
    fderiv ℝ (inverseCone B) v.val v.val = u.val := by
  have hd := ((inverseCone_smooth B v).differentiableAt (by simp)).hasFDerivAt
  have hx := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ)) (by
    filter_upwards [lt_mem_nhds zero_lt_one] with a ha
    have he : unit (a • v.val) = v.val := by
      rw [unit, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos ha,
        inv_smul_smul₀ ha.ne']
    rw [inverseCone, he, inverseCone_dir, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, abs_of_pos ha])
  rw [one_smul, inverseCone_dir, h, unit, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_eq_abs, abs_of_pos hρ, inv_smul_smul₀ hρ.ne'] at hx
  exact hx

/-- Jacobian in terms of the principal radii and the angle between the
ray u and the normal v. -/
theorem inverseCone_det {ρ : ℝ} (hρ : 0 < ρ) (h : B.gauss v.val = ρ • u.val) :
    (fderiv ℝ (inverseCone B) v.val).det =
      ⟪u.val,v.val⟫ * (pk n (B.radii v) / ρ ^ n) := by
  rw [angular_det _ (Newton.basis B v) (fun i => B.radii v i / ρ)
    (inverseCone_normal B hρ h) (inverseCone_tangent B hρ h),
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pk_top, real_inner_comm]

end ChristoffelMinkowski.Continuation.Radial
