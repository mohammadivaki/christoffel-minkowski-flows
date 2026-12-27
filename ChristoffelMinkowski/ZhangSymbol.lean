module

public import ChristoffelMinkowski.ZhangSymbolCoeff
public import ChristoffelMinkowski.ZhangSymbolBall

/-!
# Linearization at the ball

On the tangent space the Newton tensor of order $k-1$ of the projection
is multiplication by $\binom{n-1}{k-1}$. The radial part makes no
contribution to the contraction against a homogeneous Hessian.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}

theorem newton_ball_mul (hn : 0 < n) (hg : Regular g) (u : Directions n) {m : ℕ} (hm : m ≤ n) :
    kwNewtonTensor m (hessianMatrix (fun x : Ambient n => ‖x‖) u.val) * hessianMatrix g u.val =
      (((n-1).choose m : ℕ) : ℝ) • hessianMatrix g u.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (n.choose (m+1) : ℝ) = ((n-1).choose m : ℝ) + ((n-1).choose (m+1) : ℝ) := by
      exact_mod_cast (show n.choose (m+1) = (n-1).choose m + (n-1).choose (m+1) by
        simpa [Nat.sub_add_cancel hn] using Nat.choose_succ_succ (n-1) m)
    have hP := P_ball hm u
    unfold P at hP
    rw [kwNewtonTensor_succ, sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
      hg.ball_mul, ih (by omega), hP, he, add_smul, add_sub_cancel_left]

theorem D_ball (hk : 0 < k) (hkn : k ≤ n) (hg : Regular g) (u : Directions n) :
    D k (fun x => ‖x‖) g u =
      (↑((n-1).choose (k-1)) : ℝ) * (hessianMatrix g u.val).trace := by
  rw [D, derivative_trace hk, newton_ball_mul (hk.trans_le hkn) hg u (by omega),
    Matrix.trace_smul, smul_eq_mul]

end ChristoffelMinkowski.Zhang
