module

public import ChristoffelMinkowski.BellmanNormal

/-!
# Orthonormal frames for the radial graph

The frame at the outer normal is obtained by parallel transport
from the chart centre along the shorter great circle arc.
At the centre the principal part of the Hessian is conjugated by
the projection between the two tangent spaces.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

open RadialSlice

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {u y : Directions n} {v w : Ambient n} {P : Continuation.Bounds} {e : Basis n}


theorem exists_basis (n : ℕ) :
    ∃ e : Basis n, ∀ y, Newton.Frame y.val (e y) := by
  have hh (y : Directions n) : ∃ a : Fin n → Ambient n, Newton.Frame y.val a := by
    obtain ⟨a,ha,_⟩ := Radial.diagonalize y 0 0
    exact ⟨a,ha⟩
  exact Classical.axiomOfChoice hh

variable {a b : Fin n → Ambient n} {Y N : Ambient n}

def transport (Y N : Ambient n) (a : Fin n → Ambient n) (i : Fin n) :=
  a i - (⟪N,a i⟫ / (1 + ⟪Y,N⟫)) • (Y+N)

theorem transport_frame (ha : Newton.Frame Y a) (hn : ‖N‖ = 1) (hd : 1 + ⟪Y,N⟫ ≠ 0) :
    Newton.Frame N (transport Y N a) := by
  have he : ⟪Y,Y⟫ = 1 := by rw [real_inner_self_eq_norm_sq,ha.unit,one_pow]
  have hh : ⟪N,N⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  apply TangentFrame.toNewton
  refine ⟨hh,fun i => ?_,fun i j => ?_⟩
  · rw [transport,inner_sub_right,real_inner_smul_right,inner_add_right,hh,real_inner_comm Y N,
      add_comm _ (1:ℝ),div_mul_cancel₀ _ hd,sub_self]
  · have hs : ⟪Y+N,Y+N⟫ = 2 * (1 + ⟪Y,N⟫) := by
      rw [inner_add_left,inner_add_right,inner_add_right,he,hh,real_inner_comm Y N]
      ring
    have hg (i) : ⟪Y+N,a i⟫ = ⟪N,a i⟫ := by rw [inner_add_left,ha.normal,zero_add]
    rw [transport,transport,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (Y+N) (a i),hg,hg,hs,← ha.orth]
    field_simp
    ring

theorem basis_inner (ha : Newton.Frame Y a) (q : Fin n → ℝ) (i : Fin n) :
    ⟪a i,basis a q⟫ = q i := by
  simp [basis_apply,inner_sum,real_inner_smul_right,ha.orth]

theorem basis_norm (ha : Newton.Frame Y a) (q : Fin n → ℝ) :
    ‖basis a q‖ ^ 2 = ∑ i, q i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [basis_apply]
  simp only [sum_inner,real_inner_smul_left,basis_inner ha,sq]

theorem norm_projection (hb : Newton.Frame N b) (v : Ambient n) :
    (∑ i, ⟪b i,v⟫ ^ 2) = ‖v‖ ^ 2 - ⟪N,v⟫ ^ 2 := by
  have h := congrArg (fun w => ⟪w,v⟫) (hb.expansion v)
  simpa only [sum_inner,real_inner_smul_left,Newton.project,inner_sub_left,
    real_inner_self_eq_norm_sq,sq] using h

theorem bounds_projection (ha : Newton.Frame Y a) (hb : Newton.Frame N b) (q : Fin n → ℝ) :
    (∑ i, ⟪b i,basis a q⟫ ^ 2) ∈ Icc (⟪Y,N⟫ ^ 2 * ∑ i, q i ^ 2) (∑ i, q i ^ 2) := by
  rw [norm_projection hb,basis_norm ha]
  refine ⟨?_,sub_le_self _ (sq_nonneg _)⟩
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ⟪N,a i⟫) q
  rw [projection_norm ha hb.unit,real_inner_comm Y N] at hh
  have hs : ⟪N,basis a q⟫ = ∑ i, ⟪N,a i⟫ * q i := by
    simp [basis_apply,inner_sum,real_inner_smul_right,mul_comm]
  rw [hs]
  linarith only [hh]


def horizontal (Y u : Ambient n) (d : ℝ) (v : Ambient n) :=
  v - ⟪Y,v⟫ • (d • u)

def transition (Y u : Ambient n) (d : ℝ) (a b : Fin n → Ambient n) : Square n :=
  Matrix.of (fun i j => ⟪a j,horizontal Y u d (b i)⟫)

theorem transition_center (ha : Newton.Frame Y a) (b : Fin n → Ambient n)
    (q : Fin n → ℝ) (i : Fin n) : (transition Y Y 1 a b *ᵥ q) i = ⟪b i,basis a q⟫ := by
  have hh (j) : ⟪a j,Y⟫ = 0 := by rw [real_inner_comm,ha.normal]
  simp [transition,horizontal,Matrix.mulVec,dotProduct,basis_apply,inner_sub_right,
    real_inner_smul_right,hh,inner_sum,real_inner_comm (b i) (a _),mul_comm]

theorem transition_bounds (ha : Newton.Frame Y a) (hb : Newton.Frame N b) (q : Fin n → ℝ) :
    (∑ i, (transition Y Y 1 a b *ᵥ q) i ^ 2) ∈
      Icc (⟪Y,N⟫ ^ 2 * ∑ i, q i ^ 2) (∑ i, q i ^ 2) := by
  simp only [transition_center ha]
  exact bounds_projection ha hb q

theorem transition_expansion (ha : Newton.Frame Y a) (b : Fin n → Ambient n)
    {d : ℝ} (hd : ⟪Y,d • v⟫ = 1) (i : Fin n) :
    basis a (transition Y v d a b i) = horizontal Y v d (b i) := by
  have hh : ⟪Y,horizontal Y v d (b i)⟫ = 0 := by
    rw [horizontal,inner_sub_right,real_inner_smul_right,hd,mul_one,sub_self]
  change (∑ j, ⟪a j,horizontal Y v d (b i)⟫ • a j) = _
  rw [ha.expansion,Newton.project,hh,zero_smul,sub_zero]

theorem transition_form (ha : Newton.Frame Y a) (b : Fin n → Ambient n)
    {d : ℝ} (hd : ⟪Y,d • v⟫ = 1) (H : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
    (i j : Fin n) :
    congruence (transition Y v d a b) (fun l m => H (a l) (a m)) i j =
      H (horizontal Y v d (b i)) (horizontal Y v d (b j)) := by
  rw [← transition_expansion ha b hd i,← transition_expansion ha b hd j,congruence_apply]
  simp only [basis_apply,map_sum,map_smul,smul_eq_mul,sum_apply,smul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
