module

public import ChristoffelMinkowski.ShortShape
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The local speed as a function of the matrix of radii

The Newton recursion defines a smooth polynomial in the direction and
the matrix. We compute its first variation in a fixed principal frame,
including at repeated principal radii.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton

variable {n k : ℕ}

def newton (z : State n) : ℕ → Ambient n → Ambient n
  | 0, v => Newton.project z.1 v
  | j+1, v =>
    let Y := fun w => newton z j (z.2.2 w)
    ambientScalar j Y • Newton.project z.1 v - Y v

def polynomial : ℕ → State n → ℝ
  | 0, _ => 1
  | j+1, z => ambientScalar j (fun w => newton z j (z.2.2 w))

def localSpeed (k : ℕ) (z : State n) := -(polynomial k z ^ (-(1:ℝ) / k))

def factor (k : ℕ) (p : ℝ) := -((-(1:ℝ) / k) * p ^ (-(1:ℝ) / k - 1))

theorem factor_pos (hk : 0 < k) {p : ℝ} (hp : 0 < p) : 0 < factor k p := by
  unfold factor
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num)
    (by positivity)) (Real.rpow_pos_of_pos hp _))

theorem newton_state (s : Ambient n → ℝ) (x : Ambient n) (k : ℕ) (v : Ambient n) :
    newton (state s x) k v = ambientTensor s k x v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [newton,ambientTensor,ih]
    simp only [state,shape_jet]

theorem polynomial_state (k : ℕ) (s : Ambient n → ℝ) (x : Directions n) :
    polynomial k (state s x.val) = density k s x := by
  cases k with
  | zero => rfl
  | succ j =>
    rw [polynomial,density_succ]
    exact congrArg (ambientScalar j) (funext fun w => by
      rw [newton_state]
      exact congrArg _ (shape_jet _ _ _))

theorem newton_smooth (k : ℕ) {V : State n → Ambient n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun z => newton z k (V z)) := by
  induction k generalizing V with
  | zero => exact hV.sub ((contDiff_fst.inner ℝ hV).smul contDiff_fst)
  | succ j ih =>
    have hM : ContDiff ℝ ∞ (fun z : State n => z.2.2) := contDiff_snd.snd
    have hc : ContDiff ℝ ∞ (fun z : State n =>
        ambientScalar j (fun w => newton z j (z.2.2 w))) :=
      (ContDiff.sum fun _ _ => (ih (hM.clm_apply contDiff_const)).inner ℝ
        contDiff_const).div_const _
    exact (hc.smul (hV.sub ((contDiff_fst.inner ℝ hV).smul contDiff_fst))).sub
      (ih (hM.clm_apply hV))

theorem polynomial_smooth (k : ℕ) : ContDiff ℝ ∞ (polynomial (n := n) k) := by
  cases k with
  | zero => exact contDiff_const
  | succ j =>
    have hM : ContDiff ℝ ∞ (fun z : State n => z.2.2) := contDiff_snd.snd
    exact (ContDiff.sum fun _ _ => (newton_smooth j (hM.clm_apply contDiff_const)).inner ℝ
      contDiff_const).div_const _

theorem localSpeed_smooth {z : State n} (hp : 0 < polynomial k z) :
    ContDiffAt ℝ ∞ (localSpeed k) z :=
  ((polynomial_smooth k).contDiffAt.rpow_const_of_ne hp.ne').neg

theorem localSpeed_rate {z : State n} (hp : 0 < polynomial k z) (v : State n) :
    fderiv ℝ (localSpeed k) z v = factor k (polynomial k z) * fderiv ℝ (polynomial k) z v := by
  have hd := (((polynomial_smooth k).differentiable (by simp) z).hasFDerivAt.rpow_const
    (p := -(1:ℝ) / k) (Or.inl hp.ne')).neg
  exact congrArg (fun L : State n →L[ℝ] ℝ => L v) hd.fderiv |>.trans
    (by simp only [factor,neg_apply,smul_apply,smul_eq_mul,neg_mul])


variable {s g : Ambient n → ℝ} {x : Directions n} {a : Fin n → Ambient n} {r : Fin n → ℝ}

theorem state_affine (hs : ContDiffAt ℝ 2 s x.val) (hg : ContDiffAt ℝ 2 g x.val) (t : ℝ) :
    state (fun y => s y + t * g y) x.val = state s x.val + t • variation g x.val := by
  rw [state_add hs (contDiffAt_const.mul hg),variation_smul hg]

theorem form_affine (hs : ContDiffAt ℝ 2 s x.val) (hg : ContDiffAt ℝ 2 g x.val)
    (t : ℝ) (v w : Ambient n) (hv : ⟪x.val,v⟫ = 0) (hw : ⟪x.val,w⟫ = 0) :
    form (fun y => s y + t * g y) x.val v w =
      form s x.val v w + t * form g x.val v w := by
  rw [← state_form _ _ _ _ hv hw,state_affine hs hg]
  simp only [Prod.snd_add,Prod.smul_snd,add_apply,smul_apply,inner_add_right,
    real_inner_smul_right]
  exact congrArg₂ (· + ·) (state_form s _ _ _ hv hw)
    (congrArg (t * ·) (state_form g _ _ _ hv hw))

theorem polynomial_rate (j : ℕ) (hs : ContDiffAt ℝ 2 s x.val)
    (hg : ContDiffAt ℝ 2 g x.val) (ha : Frame x.val a)
    (hA : (fun i l => form s x.val (a i) (a l)) = diag r) :
    fderiv ℝ (polynomial (j+1)) (state s x.val) (variation g x.val) =
      ∑ i, coeff j r i * form g x.val (a i) (a i) := by
  let A := fun (t : ℝ) (i l : Fin n) => form (fun y => s y + t * g y) x.val (a i) (a l)
  let H := fun i l => form g x.val (a i) (a l)
  have he (t : ℝ) : polynomial (j+1) (state s x.val + t • variation g x.val) =
      scalar j (tensor j (A t)) (A t) := by
    rw [← state_affine hs hg t,polynomial_state]
    exact ha.density_eq _ _
  have hz : A 0 = diag r := by simpa [A] using hA
  have hd (i l) : HasDerivAt (fun t => A t i l) (H i l) 0 := by
    simp only [A,form_affine hs hg _ _ _ (ha.normal i) (ha.normal l)]
    simpa only [one_mul] using!
      ((hasDerivAt_id' (0:ℝ)).mul_const (H i l)).const_add (form s x.val (a i) (a l))
  have hr : HasDerivAt (fun t : ℝ => polynomial (j+1)
      (state s x.val + t • variation g x.val))
      (fderiv ℝ (polynomial (j+1)) (state s x.val) (variation g x.val)) 0 :=
    ((polynomial_smooth _).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _
  simp_rw [he] at hr
  exact (hr.unique (scalar_deriv hz hd j (tensor_deriv hz hd j))).trans
    (coeff_sum j r (diagonal H)).symm

theorem polynomial_diag (j : ℕ) (ha : Frame x.val a)
    (hA : (fun i l => form s x.val (a i) (a l)) = diag r) :
    polynomial (j+1) (state s x.val) = pk (j+1) r := by
  rw [polynomial_state,ha.density_eq,hA,tensor_diag,scalar_diag]

theorem speed_rate (j : ℕ) (hs : ContDiffAt ℝ 2 s x.val)
    (hg : ContDiffAt ℝ 2 g x.val) (ha : Frame x.val a)
    (hA : (fun i l => form s x.val (a i) (a l)) = diag r) (hp : 0 < pk (j+1) r) :
    fderiv ℝ (localSpeed (j+1)) (state s x.val) (variation g x.val) =
      ∑ i, (factor (j+1) (pk (j+1) r) * coeff j r i) * form g x.val (a i) (a i) := by
  have he := polynomial_diag j ha hA
  rw [localSpeed_rate (hp.trans_eq he.symm),he,polynomial_rate j hs hg ha hA,Finset.mul_sum]
  simp only [mul_assoc]

end ChristoffelMinkowski.Short

