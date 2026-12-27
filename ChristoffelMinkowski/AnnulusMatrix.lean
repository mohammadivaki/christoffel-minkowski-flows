module

public import ChristoffelMinkowski.RoundEquation
public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.MatrixCone
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

/-!
# The equation on an annulus

Extend the speed constantly on positive rays. The angular coefficients
scale quadratically in the second order term and linearly in the first
order term. Adding the radial second derivative with coefficient one
preserves the equation and yields an elliptic matrix in Euclidean space.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Parabolic

open Spherical TauCeti.PDE

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev M (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

variable {m n : ℕ}

def contract (A B : M m) := ∑ i, ∑ j, A i j * B i j

def operator (A : M m) (b : E m) (w : E m → ℝ → ℝ) (x : E m) (t : ℝ) :=
  deriv (w x) t - contract A (hessianMatrix (fun y => w y t) x) -
    ⟪b,gradient (fun y => w y t) x⟫

structure Coefficients (l L B : ℝ) (A : M m) (b : E m) : Prop where
  symmetric : A.IsSymm
  bounds : ∀ ξ, quadForm A ξ ∈ Icc (l * ‖ξ‖^2) (L * ‖ξ‖^2)
  drift : ‖b‖ ≤ B

theorem single_sum (v : E m) :
    (∑ i, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
  simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,map_one,one_mul]
    using (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr' v

theorem hessian_quad (f : E m → ℝ) (x v : E m) :
    quadForm (hessianMatrix f x) v = fderiv ℝ (fderiv ℝ f) x v v := by
  conv_rhs => rw [← single_sum v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,
    quadForm_eq,hessianMatrix_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def lift (u : E m) (a : Fin n → E m) (c : Fin n → ℝ) : M m :=
  Matrix.of fun i j => u i * u j + ∑ k, c k * (a k i * a k j)

theorem lift_symm (u : E m) (a : Fin n → E m) (c : Fin n → ℝ) :
    (lift u a c).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply,lift,Matrix.of_apply]
  rw [mul_comm (u j)]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [mul_comm (a k j)])

theorem lift_contract (u : E m) (a : Fin n → E m) (c : Fin n → ℝ) (B : M m) :
    contract (lift u a c) B = quadForm B u + ∑ k, c k * quadForm B (a k) := by
  simp only [contract,lift,Matrix.of_apply,add_mul,Finset.sum_mul,Finset.sum_add_distrib,
    quadForm_eq,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

theorem lift_quad (u : E m) (a : Fin n → E m) (c : Fin n → ℝ) (v : E m) :
    quadForm (lift u a c) v = ⟪v,u⟫ ^ 2 + ∑ i, c i * ⟪v,a i⟫ ^ 2 := by
  have he (w : E m) : quadForm (rankOne v) w = ⟪v,w⟫ ^ 2 := by
    rw [quadForm_rankOne,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  rw [show quadForm _ _ = contract (lift u a c) (rankOne v) from
    (by simp only [contract,quadForm_eq,rankOne_apply,mul_assoc] : quadForm (lift u a c) v = _)]
  simp only [lift_contract,he]

theorem lift_bounds {u : Ambient n} {a : Fin n → Ambient n} {c : Fin n → ℝ}
    (ha : Newton.Frame u a) {l L : ℝ} (hl : l ≤ 1) (hL : 1 ≤ L)
    (hc : ∀ i, c i ∈ Icc l L) (v : Ambient n) :
    quadForm (lift u a c) v ∈ Icc (l * ‖v‖^2) (L * ‖v‖^2) := by
  have he : ‖v‖ ^ 2 = ⟪v,u⟫ ^ 2 + ∑ i, ⟪v,a i⟫ ^ 2 := by
    have hh := congrArg (fun w => ⟪v,w⟫) (ha.expansion v)
    simp only [inner_sum,real_inner_smul_right,Newton.project,inner_sub_right,
      real_inner_self_eq_norm_sq,real_inner_comm v (a _),real_inner_comm v u,← sq] at hh
    linarith
  rw [lift_quad,he,mem_Icc,mul_add,mul_add,Finset.mul_sum,Finset.mul_sum]
  exact ⟨add_le_add (mul_le_of_le_one_left (sq_nonneg _) hl)
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i).1 (sq_nonneg _)),
    add_le_add (le_mul_of_one_le_left (sq_nonneg _) hL)
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i).2 (sq_nonneg _))⟩

end ChristoffelMinkowski.Parabolic
