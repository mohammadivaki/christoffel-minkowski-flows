module

public import ChristoffelMinkowski.ShortDensity
public import ChristoffelMinkowski.ShortSymbol

/-!
# The principal matrix of the support equation

In a principal frame the coefficients are the partial derivatives of the
speed with respect to the radii. To estimate their Hölder norms we use
the Newton tensor in ambient coordinates.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton

variable {n k : ℕ} {x : Directions n} {a : Fin n → Ambient n} {r : Fin n → ℝ}
    {s : Ambient n → ℝ}

def coefficients (j : ℕ) (r : Fin n → ℝ) (i : Fin n) :=
  factor (j+1) (pk (j+1) r) * coeff j r i

def matrix (j : ℕ) (z : State n) : Array n :=
  fun i l => factor (j+1) (polynomial (j+1) z) *
    ⟪axes n i,newton z j (axes n l)⟫

def weighted (a : Fin n → Ambient n) (c : Fin n → ℝ) : Array n :=
  fun i l => ∑ m, c m * (a m i * a m l)

theorem matrix_smooth (j : ℕ) {z : State n} (hp : 0 < polynomial (j+1) z) :
    ContDiffAt ℝ ∞ (matrix j) z := by
  have hf : ContDiffAt ℝ ∞ (fun w : State n => factor (j+1) (polynomial (j+1) w)) z :=
    (contDiffAt_const.mul ((polynomial_smooth _).contDiffAt.rpow_const_of_ne hp.ne')).neg
  exact contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
    hf.mul (contDiffAt_const.inner ℝ (newton_smooth _ contDiff_const).contDiffAt)

theorem matrix_representation (j : ℕ) (ha : Frame x.val a)
    (hA : (fun i l => form s x.val (a i) (a l)) = diag r) :
    matrix j (state s x.val) = weighted a (coefficients j r) := by
  have hc := ha.newton s j
  rw [hA,tensor_diag] at hc
  have hh (v : Ambient n) : ambientTensor s j x.val v =
      ∑ m, (coeff j r m * ⟪a m,v⟫) • a m := by
    have hg (m) : ⟪a m,ambientTensor s j x.val v⟫ = coeff j r m * ⟪a m,v⟫ := by
      rw [hc.coord]
      simp [diag,ite_mul]
    simp only [← hg,ha.expansion,Newton.project,hc.normal,zero_smul,sub_zero]
  funext i l
  simp only [matrix,polynomial_diag j ha hA,newton_state,hh,inner_sum,real_inner_smul_right,
    weighted,coefficients,Finset.mul_sum]
  have haxis (v : Ambient n) (m) : ⟪axes n m,v⟫ = v m := by
    simp only [axes,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,map_one,one_mul]
  exact Finset.sum_congr rfl fun m _ => by rw [real_inner_comm (axes n l) (a m),haxis,haxis]; ring

theorem weighted_trace (a : Fin n → Ambient n) (c : Fin n → ℝ) :
    trace (weighted a c) = ∑ m, c m * ⟪a m,a m⟫ := by
  rw [trace]
  simp only [weighted]
  rw [Finset.sum_comm]
  simp only [real_inner_self_eq_norm_sq,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  simp only [sq]

theorem weighted_contraction (a : Fin n → Ambient n) (c : Fin n → ℝ) (H : Bilinear n) :
    contraction (weighted a c) H = ∑ m, c m * H (a m) (a m) := by
  have hh (x : Ambient n) : H x x = ∑ i, ∑ j, x i * x j *
      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simpa [contraction_apply] using (principal_identity (fun _ _ => 0) x 0 H).symm
  simp only [contraction_apply,weighted,Finset.sum_mul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [hh,Finset.mul_sum,mul_assoc]

theorem weighted_angular (a : Fin n → Ambient n) (c : Fin n → ℝ)
    (s : Ambient n → ℝ) (x : Ambient n) :
    angular (weighted a c) s x = ∑ m, c m * form s x (a m) (a m) := by
  rw [angular,weighted_trace,weighted_contraction,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [form]; ring

theorem weighted_quadratic (a : Fin n → Ambient n) (c : Fin n → ℝ) (ξ : Ambient n) :
    (Matrix.of (weighted a c)).toQuadraticForm' ξ = ∑ i, c i * ⟪a i,ξ⟫^2 := by
  simp only [Matrix.toQuadraticForm'_apply_eq_sum_sum,Matrix.of_apply,weighted,Finset.sum_mul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← rank_form,Matrix.toQuadraticForm'_apply_eq_sum_sum,Matrix.of_apply,
    Finset.mul_sum,mul_assoc]


theorem weighted_lower {c : Fin n → ℝ} {l : ℝ} (ha : Frame x.val a)
    (hc : ∀ i, l ≤ c i) (ξ : Ambient n) :
    l * (‖ξ‖^2 - ⟪x.val,ξ⟫^2) ≤ (Matrix.of (weighted a c)).toQuadraticForm' ξ := by
  have he := congrArg (fun w => ⟪w,ξ⟫) (ha.expansion ξ)
  simp only [sum_inner,real_inner_smul_left,Newton.project,inner_sub_left,
    real_inner_self_eq_norm_sq,← sq] at he
  rw [weighted_quadratic,← he,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

theorem angular_rate (j : ℕ) {g : Ambient n → ℝ} (hs : ContDiffAt ℝ 2 s x.val)
    (hg : ContDiffAt ℝ 2 g x.val) (ha : Frame x.val a)
    (hA : (fun i l => form s x.val (a i) (a l)) = diag r) (hp : 0 < pk (j+1) r) :
    angular (matrix j (state s x.val)) g x.val =
      fderiv ℝ (localSpeed (j+1)) (state s x.val) (variation g x.val) := by
  rw [matrix_representation j ha hA,weighted_angular,speed_rate j hs hg ha hA hp]
  rfl

structure Linearized (k : ℕ) (s : Ambient n → ℝ) (A : Directions n → Array n) : Prop where
  positive : ∀ x : Directions n, ∃ (a : Fin n → Ambient n) (c : Fin n → ℝ),
    Frame x.val a ∧ (∀ i, 0 ≤ c i) ∧ A x = weighted a c
  rate : ∀ (x : Directions n) (g : Ambient n → ℝ), ContDiffAt ℝ 2 g x.val →
    angular (A x) g x.val =
      fderiv ℝ (localSpeed k) (state s x.val) (variation g x.val)

end ChristoffelMinkowski.Short

