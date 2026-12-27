module

public import ChristoffelMinkowski.MovingFrame
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A differentiable matrix of the Weingarten map in moving coordinates

Project the two moving frames onto the tangent plane at time t.
This projection remains invertible near t. It permits differentiation
of the matrix without differentiating a frame of eigenvectors.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Pinching Evolution

variable {n : ℕ} {t : ℝ}
namespace TemporalBasis

theorem expand {u : Ambient n} {a : Fin n → Ambient n} (hu : ⟪u,u⟫ = 1)
    (ht : ∀ i, ⟪u,a i⟫ = 0)
    (ho : ∀ i j, ⟪a i,a j⟫ = if i = j then 1 else 0)
    {v : Ambient n} (hv : ⟪u,v⟫ = 0) : v = ∑ j, ⟪v,a j⟫ • a j := by
  let b : Fin (n+1) → Ambient n := Fin.cons u a
  have ha : Orthonormal ℝ b := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    have hz (i) : ⟪a i,u⟫ = 0 := by rw [real_inner_comm, ht]
    have hn (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [b, Fin.cons_zero, Fin.cons_succ, hu, ht, ho, hz,
        Fin.succ_inj, ite_eq_right (Fin.succ_ne_zero _), ite_eq_right (hn _), ite_true]
  have hc : Fintype.card (Fin (n+1)) = Module.finrank ℝ (Ambient n) := by
    simp [Ambient]
  have h := (OrthonormalBasis.mk ha
    (ha.linearIndependent.span_eq_top_of_card_eq_finrank' hc).ge).sum_repr' v
  rw [real_inner_comm] at hv
  simpa only [OrthonormalBasis.coe_mk, Fin.sum_univ_succ, b, Fin.cons_zero, Fin.cons_succ,
    real_inner_comm v,hv,zero_smul,zero_add] using h.symm

def pairing (e a : Fin n → Ambient n) : Square n := Matrix.of fun i j => ⟪e i,a j⟫

theorem det {A : ℝ → Square n}
    (hd : ∀ i j, DifferentiableAt ℝ (fun s => A s i j) t) :
    DifferentiableAt ℝ (fun s => (A s).det) t := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul
    (DifferentiableAt.fun_finsetProd fun i _ => hd (σ i) i)

theorem inv {A : ℝ → Square n}
    (hd : ∀ i j, DifferentiableAt ℝ (fun s => A s i j) t) (hn : (A t).det ≠ 0)
    (i j) : DifferentiableAt ℝ (fun s => (A s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((det hd).inv hn).mul (det ?_)
  intro p q
  simp only [Matrix.updateRow_apply]
  by_cases h : p = j
  · simp only [h,ite_true]; exact differentiableAt_const _
  · simp only [ite_eq_right h]; exact hd p q

theorem representation {e v a b : Fin n → Ambient n} {u : Ambient n}
    {L : Ambient n →L[ℝ] Ambient n} {κ : Fin n → ℝ}
    (hu : ⟪u,u⟫ = 1) (ht : ∀ i, ⟪u,e i⟫ = 0) (hv : ∀ i, v i = L (e i))
    (ha : ∀ i, ⟪u,a i⟫ = 0) (ho : ∀ i j, ⟪a i,a j⟫ = if i = j then 1 else 0)
    (hl : ∀ i, L (a i) = κ i • a i) (hd : (pairing e b).det ≠ 0) :
    let H := pairing v b * (pairing e b)⁻¹
    MovingBasis κ H e ∧ ∀ i, v i = ∑ j, H i j • e j := by
  intro H
  let R := pairing e a
  let P := pairing a b
  let D := Matrix.diagonal κ
  let U := P * (pairing e b)⁻¹
  have hR (i) : e i = ∑ p, R i p • a p := expand hu ha ho (ht i)
  have hD (i) : v i = ∑ p, (R * D) i p • a p := by
    rw [hv,hR,map_sum]
    simp only [map_smul,hl,smul_smul,D,Matrix.mul_diagonal]
  have hr : R * P = pairing e b := by
    ext i j
    change _ = ⟪e i,b j⟫
    rw [hR]
    simp only [sum_inner, real_inner_smul_left,Matrix.mul_apply]
    rfl
  have hu' : R * U = 1 := by
    rw [show U = _ from rfl, ← mul_assoc, hr, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
  have he : R * D * P = pairing v b := by
    ext i j
    change _ = ⟪v i,b j⟫
    rw [hD]
    simp only [sum_inner, real_inner_smul_left,Matrix.mul_apply]
    rfl
  have hh : H * R = R * D := by
    unfold H
    rw [← he,mul_assoc (R * D), mul_assoc,show P * _ = U from rfl,
      mul_eq_one_comm.mp hu',mul_one]
  refine ⟨⟨R,U,hu',hh, fun i j => ?_⟩, fun i => ?_⟩
  · rw [hR i]
    rw [real_inner_comm]
    simp only [inner_sum,real_inner_smul_right]
    rfl
  · rw [hD,← hh]
    simp only [Matrix.mul_apply, sum_smul,mul_smul]
    conv_rhs => arg 2; ext j; rw [hR j,smul_sum]
    exact sum_comm

end TemporalBasis


open TemporalBasis in
theorem temporal_basis {e v : ℝ → Fin n → Ambient n} {κ : ℝ → Fin n → ℝ}
    {u : ℝ → Ambient n} {L : ℝ → (Ambient n →L[ℝ] Ambient n)}
    (he : ∀ i, DifferentiableAt ℝ (fun s => e s i) t)
    (hv : ∀ i, DifferentiableAt ℝ (fun s => v s i) t)
    (ho : ∀ i j, ⟪e t i,e t j⟫ = if i = j then 1 else 0)
    (h₀ : ∀ i, v t i = κ t i • e t i)
    (hs : ∀ᶠ s in 𝓝 t, ⟪u s,u s⟫ = 1 ∧ (∀ i, ⟪u s,e s i⟫ = 0) ∧
      (∀ i, v s i = L s (e s i)) ∧ ∃ a : Fin n → Ambient n,
      (∀ i, ⟪u s,a i⟫ = 0) ∧ (∀ i j, ⟪a i,a j⟫ = if i = j then 1 else 0) ∧
      ∀ i, L s (a i) = κ s i • a i) :
    ∃ H : ℝ → Entries n, H t = diagonalMatrix (κ t) ∧
      (∀ i j, DifferentiableAt ℝ (fun s => H s i j) t) ∧
      ∀ᶠ s in 𝓝 t, MovingBasis (κ s) (H s) (e s) ∧ ∀ i, v s i = ∑ j, H s i j • e s j := by
  let A := fun s => TemporalBasis.pairing (e s) (e t)
  let B := fun s => TemporalBasis.pairing (v s) (e t)
  have he' (i j) : DifferentiableAt ℝ (fun s => A s i j) t :=
    (he i).inner ℝ (differentiableAt_const _)
  have hv' (i j) : DifferentiableAt ℝ (fun s => B s i j) t :=
    (hv i).inner ℝ (differentiableAt_const _)
  have he₀ : A t = 1 := by ext i j; exact ho i j
  have hn : (A t).det ≠ 0 := by rw [he₀, Matrix.det_one]; exact one_ne_zero
  refine ⟨fun s => B s * (A s)⁻¹, ?_, ?_, ?_⟩
  · have hh := Matrix.nonsing_inv_mul (A t) (isUnit_iff_ne_zero.mpr hn)
    rw [he₀, mul_one] at hh
    change B t * (A t)⁻¹ = Matrix.of (diagonalMatrix (κ t))
    rw [he₀, hh, mul_one]
    funext i j
    change ⟪v t i,e t j⟫ = _
    simp only [h₀,real_inner_smul_left,ho,Matrix.of_apply,diagonalMatrix,mul_ite,mul_one,mul_zero]
  · intro i j
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun p _ => (hv' i p).mul (TemporalBasis.inv he' hn p j)
  · filter_upwards [hs,(det he').continuousAt.eventually_ne hn] with s h hd
    obtain ⟨hu,ht,hl,a,ha,ha',hl'⟩ := h
    exact representation (b := e t) hu ht hl ha ha' hl' hd

end ChristoffelMinkowski.Spherical
