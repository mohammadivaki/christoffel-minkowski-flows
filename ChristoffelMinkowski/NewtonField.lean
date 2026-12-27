module

public import ChristoffelMinkowski.SphereTrace
import Mathlib.Tactic.Ring

/-!
# Smooth ambient representatives of the tangent Newton tensors

We use the ambient metric to raise an index of the support Hessian and
project onto the tangent space. The Newton recursion then defines a field
without making any choice of principal frame. In an arbitrary tangent frame
its components satisfy the same matrix recursion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Newton

variable {n : ℕ} {x : Ambient n} {a : Fin n → Ambient n}

theorem project_normal (h : ‖x‖ = 1) (v : Ambient n) : ⟪x,project x v⟫ = 0 := by
  simp only [project, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    h, one_pow, mul_one, sub_self]

theorem Frame.project_inner (h : Frame x a) (v : Ambient n) (i : Fin n) :
    ⟪a i,project x v⟫ = ⟪a i,v⟫ := by
  rw [project, inner_sub_right, real_inner_smul_right, real_inner_comm x (a i), h.normal,
    mul_zero, sub_zero]

def raise (L : Ambient n →L[ℝ] ℝ) : Ambient n := ∑ m, L (axes n m) • axes n m

theorem raise_inner (L : Ambient n →L[ℝ] ℝ) (v : Ambient n) : ⟪v,raise L⟫ = L v := by
  rw [real_inner_comm, raise, sum_inner]
  simpa only [real_inner_smul_left, map_sum, map_smul, smul_eq_mul, mul_comm] using
    congrArg L ((axes n).sum_repr' v)

def ambientR (s : Ambient n → ℝ) (x v : Ambient n) : Ambient n :=
  project x (raise (fderiv ℝ (fderiv ℝ s) x (project x v)) +
    (s x - fderiv ℝ s x x) • project x v)

def ambientScalar (k : ℕ) (Y : Ambient n → Ambient n) : ℝ :=
  (∑ m, ⟪Y (axes n m),axes n m⟫) / ((k : ℝ) + 1)

def ambientTensor (s : Ambient n → ℝ) : ℕ → Ambient n → Ambient n → Ambient n
  | 0, x, v => project x v
  | k+1, x, v =>
    let Y := fun w => ambientTensor s k x (ambientR s x w)
    ambientScalar k Y • project x v - Y v

def field (s : Ambient n → ℝ) (k : ℕ) (f g : Ambient n → ℝ) (x : Ambient n) : Ambient n :=
  f x • ambientTensor s k x (raise (fderiv ℝ g x))

structure Components (x : Ambient n) (a : Fin n → Ambient n)
    (Y : Ambient n → Ambient n) (T : Mat n) : Prop where
  normal : ∀ v, ⟪x,Y v⟫ = 0
  coord : ∀ v i, ⟪a i,Y v⟫ = ∑ j, T i j * ⟪a j,v⟫

variable {Y Z : Ambient n → Ambient n} {T A : Mat n}

theorem Components.comp (h : Components x a Y T) (h' : Components x a Z A) :
    Components x a (fun v => Y (Z v)) (step T A) := by
  refine ⟨fun v => h.normal _, fun v i => ?_⟩
  simp only [step, h.coord, h'.coord, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem Components.trace (h : Components x a Y T) (ha : Frame x a) :
    (∑ m, ⟪Y (axes n m),axes n m⟫) = ∑ i, T i i := by
  have he (v) : Y v = ∑ i, (∑ j, T i j * ⟪a j,v⟫) • a i := by
    simp only [← h.coord, ha.expansion, project, h.normal, zero_smul, sub_zero]
  simp only [he, sum_inner, real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  have hi (j) : (∑ m, T i j * ⟪a j,axes n m⟫ * ⟪a i,axes n m⟫) =
      T i j * ⟪a j,a i⟫ := by
    simp only [mul_assoc, ← mul_sum, real_inner_comm (axes n _) (a i),
      (axes n).sum_inner_mul_inner]
  simp only [hi, ha.orth, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

theorem Frame.radii (h : Frame x a) (s : Ambient n → ℝ) :
    Components x a (ambientR s x) (fun i j => form s x (a i) (a j)) := by
  refine ⟨fun v => project_normal h.unit _, fun v i => ?_⟩
  rw [ambientR, h.project_inner, inner_add_right, raise_inner, real_inner_smul_right,
    ← h.expansion]
  let L := (fderiv ℝ (fderiv ℝ s) x).flip (a i)
  change L _ + _ = _
  simp only [map_sum, map_smul,
    smul_eq_mul, inner_sum, real_inner_smul_right, mul_sum, ← sum_add_distrib, form]
  refine sum_congr rfl fun j _ => ?_
  change ⟪a j,v⟫ * L (a j) + _ = (L (a j) + _) * _
  ring

theorem Frame.newton (h : Frame x a) (s : Ambient n → ℝ) (k : ℕ) :
    Components x a (ambientTensor s k x) (tensor k (fun i j => form s x (a i) (a j))) := by
  induction k with
  | zero =>
    refine ⟨fun v => project_normal h.unit _, fun v i => ?_⟩
    simp [ambientTensor, h.project_inner, tensor, diag, ite_mul]
  | succ k ih =>
    let A := fun i j => form s x (a i) (a j)
    let Y := fun v => ambientTensor s k x (ambientR s x v)
    have hY : Components x a Y (step (tensor k A) A) := ih.comp (h.radii s)
    have he : ambientScalar k Y = scalar k (tensor k A) A := by
      rw [ambientScalar, scalar, hY.trace h]
    refine ⟨fun v => ?_, fun v i => ?_⟩
    · change ⟪x,ambientScalar k Y • project x v - Y v⟫ = _
      rw [inner_sub_right, real_inner_smul_right, project_normal h.unit, hY.normal, mul_zero,
        sub_zero]
    · change ⟪a i,ambientScalar k Y • project x v - Y v⟫ = ∑ j, tensor (k+1) A i j * ⟪a j,v⟫
      rw [inner_sub_right, real_inner_smul_right, h.project_inner, hY.coord, he]
      simp only [tensor, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ,
        ite_true]

theorem Frame.field_normal (h : Frame x a) (s : Ambient n → ℝ) (k : ℕ) (f g : Ambient n → ℝ) :
    ⟪x,field s k f g x⟫ = 0 := by
  rw [field, real_inner_smul_right, (h.newton s k).normal, mul_zero]

theorem Frame.field_inner (h : Frame x a) (s : Ambient n → ℝ) (k : ℕ)
    (f g : Ambient n → ℝ) (i : Fin n) :
    ⟪field s k f g x,a i⟫ =
      ∑ j, f x * tensor k (fun p q => form s x (a p) (a q)) i j * fderiv ℝ g x (a j) := by
  rw [real_inner_comm, field, real_inner_smul_right, (h.newton s k).coord]
  simp only [raise_inner, mul_sum, mul_assoc]

variable {s f g : Ambient n → ℝ} {V : Ambient n → Ambient n}

theorem project_smooth (hV : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ ∞ (fun y => project y (V y)) x :=
  hV.sub ((contDiffAt_id.inner ℝ hV).smul contDiffAt_id)

theorem raise_smooth {L : Ambient n → Ambient n →L[ℝ] ℝ} (hL : ContDiffAt ℝ ∞ L x) :
    ContDiffAt ℝ ∞ (fun y => raise (L y)) x :=
  ContDiffAt.sum fun _ _ => (hL.clm_apply contDiffAt_const).smul contDiffAt_const

theorem ambientR_smooth (hs : ContDiffAt ℝ ∞ s x) (hV : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ ∞ (fun y => ambientR s y (V y)) x := by
  have hd := hs.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  exact project_smooth ((raise_smooth (he.clm_apply (project_smooth hV))).add
    ((hs.sub (hd.clm_apply contDiffAt_id)).smul (project_smooth hV)))

theorem ambientTensor_smooth (hs : ContDiffAt ℝ ∞ s x) (k : ℕ) (hV : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ ∞ (fun y => ambientTensor s k y (V y)) x := by
  induction k generalizing V with
  | zero => exact project_smooth hV
  | succ k ih =>
    have hY (m) : ContDiffAt ℝ ∞
        (fun y => ambientTensor s k y (ambientR s y (axes n m))) x :=
      ih (ambientR_smooth hs contDiffAt_const)
    have hc : ContDiffAt ℝ ∞
        (fun y => ambientScalar k (fun w => ambientTensor s k y (ambientR s y w))) x :=
      (ContDiffAt.sum fun m _ => (hY m).inner ℝ contDiffAt_const).div_const _
    exact (hc.smul (project_smooth hV)).sub (ih (ambientR_smooth hs hV))

theorem field_smooth (hs : Smooth s) (k : ℕ) (hf : Smooth f) (hg : Smooth g)
    (u : Directions n) : ContDiffAt ℝ ∞ (field s k f g) u.val :=
  (hf u).smul (ambientTensor_smooth (hs u) k
    (raise_smooth ((hg u).fderiv_right (m := ∞) (by simp))))

end ChristoffelMinkowski.Spherical.Newton
