module

public import ChristoffelMinkowski.ZhangKernelSpectrum
public import ChristoffelMinkowski.ZhangSchauderHom

/-!
# The radius form of the unit ball

The Hessian of the Euclidean norm at $u$ is the orthogonal projection
onto the tangent space. This projection fixes the range of the Hessian
of every degree-one extension.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}

open ConvexBody

theorem ball_regular (n : ℕ) : Regular (fun x : Ambient n => ‖x‖) where
  even := norm_neg
  hom a ha x := by rw [norm_smul, Real.norm_of_nonneg ha]
  c2 _ hx := contDiffAt_norm ℝ hx

private theorem ball_tangent (u : Directions n) (v w : Ambient n) (hv : ⟪u.val,v⟫ = 0) :
    fderiv ℝ (fderiv ℝ (fun x : Ambient n => ‖x‖)) u.val v w = ⟪v,w⟫ := by
  let V : Tangent u := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv⟩
  have he := coe_tangentialHessian_eq (ball_regular n).c2_on (ball_regular n).homogeneous
    (dir_ne u) V
  rw [tangentialHessian_norm_eq_id (by simp)] at he
  rw [← (ball_regular n).gradient_derivative]
  exact congrArg (fun x => ⟪x,w⟫) he.symm

theorem ball_positive (n : ℕ) : Positive (fun x : Ambient n => ‖x‖) where
  value u := by simp
  tangent u v h := by rw [ball_tangent u _ _ h, real_inner_self_eq_norm_sq]; simp

theorem ball_second (u : Directions n) (v w : Ambient n) :
    fderiv ℝ (fderiv ℝ (fun x : Ambient n => ‖x‖)) u.val v w =
      ⟪v,w⟫ - ⟪u.val,v⟫ * ⟪u.val,w⟫ := by
  have he := ball_tangent u (v - ⟪u.val,v⟫ • u.val) w (by
    simp [inner_sub_right, real_inner_smul_right])
  rwa [map_sub, map_smul, (ball_regular n).radial_zero (dir_ne u), smul_zero, sub_zero,
    inner_sub_left, real_inner_smul_left] at he

theorem ball_hessian (u : Directions n) :
    hessianMatrix (fun x : Ambient n => ‖x‖) u.val = 1 - Matrix.vecMulVec u.val.ofLp u.val.ofLp := by
  ext i j
  have hab := (EuclideanSpace.basisFun (Fin (n+1)) ℝ).inner_eq_ite i j
  simp only [EuclideanSpace.basisFun_apply] at hab
  rw [hessianMatrix_apply, ball_second, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, hab]
  simp [EuclideanSpace.inner_single_right]

theorem P_ball (hkn : k ≤ n) (u : Directions n) :
    P k (fun x : Ambient n => ‖x‖) u = (n.choose k : ℝ) := by
  have hn : Module.finrank ℝ (Tangent u) = n := finrank_orth_span_sphere (Nat.succ_pos n) u
  let e := (stdOrthonormalBasis ℝ (Tangent u)).reindex (finCongr hn)
  rw [P_eq_pk hkn (ball_regular n) u e (fun _ => 1) (fun i => by
    rw [tangentialHessian_norm_eq_id (by simp), LinearMap.id_apply, one_smul]),
    pk_const, one_pow, mul_one]

theorem Regular.radial_vecMul (hg : Regular g) (u : Directions n) :
    Matrix.vecMul u.val.ofLp (hessianMatrix g u.val) = 0 := by
  funext j
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have he := congrArg (fun v => fderiv ℝ (fderiv ℝ g) u.val v (b j)) (b.sum_repr' u.val)
  simp only [map_sum, map_smul, hg.radial_zero (dir_ne u)] at he
  simpa [b, Matrix.vecMul, dotProduct, hessianMatrix_apply, EuclideanSpace.inner_single_left] using he

theorem Regular.ball_mul (hg : Regular g) (u : Directions n) :
    hessianMatrix (fun x : Ambient n => ‖x‖) u.val * hessianMatrix g u.val =
      hessianMatrix g u.val := by
  rw [ball_hessian, sub_mul, Matrix.one_mul, Matrix.vecMulVec_mul, hg.radial_vecMul,
    Matrix.vecMulVec_zero, sub_zero]

end ChristoffelMinkowski.Zhang
