module

public import ChristoffelMinkowski.SmoothSymbolSmooth

/-!
# Linearization in a principal frame

A perturbation in the last variable leaves the normal unchanged.
The matrix of the shape operator therefore varies affinely in a fixed
principal frame of the initial jet. Its distinct eigenvalues need not
remain separated.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.SmoothSymbol

open Spherical Pinching TauCeti.PDE SpatialSchauder BellmanChart
open PaperLib.Analysis.PDE.EvansKrylov

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {P : Continuation.Bounds} {q : Jets (n+1)} {a b : Fin n → Ambient n} {N : Ambient n}

variable {κ : Fin n → ℝ} {M : MatField (n+1)}

structure Diagonal (q : Jets (n+1)) (a : Fin n → Ambient n) (κ : Fin n → ℝ) : Prop where
  regular : valid q
  frame : Newton.Frame (normal q) a
  matrix : components (form q) a = Newton.diag κ

theorem Diagonal.mem (h : Diagonal q a κ) (hp : ∀ i, 0 < κ i) (k : ℕ) :
    q ∈ domain n k := by
  refine ⟨h.regular,a,h.frame,?_⟩
  rw [h.matrix,matrixPk_diag,matrixPk_diag]
  exact ⟨pk_pos le_rfl hp,pk_pos (Nat.sub_le n k) hp⟩

theorem Diagonal.curvature_eq (h : Diagonal q a κ) (k : ℕ) :
    curvature k q = curvatureSpeed k κ := by
  rw [curvature_in_frame h.regular h.frame,h.matrix,matrixSpeed,matrixPk_diag,matrixPk_diag]
  rfl

def variation (q : Jets (n+1)) (M : MatField (n+1)) (s : ℝ) : Jets (n+1) :=
  (q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2 + s • M)

def direction (M : MatField (n+1)) : Jets (n+1) := (0,0,0,0,M)

theorem variation_eq (q : Jets (n+1)) (M : MatField (n+1)) (s : ℝ) :
    variation q M s = q + s • direction M := by
  ext <;> simp [variation,direction]

@[simp] theorem variation_zero (q : Jets (n+1)) (M : MatField (n+1)) :
    variation q M 0 = q := by simp [variation_eq]

theorem variation_deriv (q : Jets (n+1)) (M : MatField (n+1)) :
    HasDerivAt (variation q M) (direction M) 0 := by
  simp only [show variation q M = fun s => q + s • direction M from
    funext (variation_eq q M)]
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (direction M)).const_add q)

def increment (q : Jets (n+1)) (a : Fin n → Ambient n) (M : MatField (n+1)) : Mat n :=
  (-scale q) • components (sym n M) a

theorem variation_matrix (q : Jets (n+1)) (a : Fin n → Ambient n) (M : MatField (n+1)) (s : ℝ) :
    components (form (variation q M s)) a = components (form q) a + s • increment q a M := by
  funext i j
  simp only [components,form_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,increment]
  change theta q / q.2.2.1 * (⟪a i,a j⟫ - ⟪ray q,a i⟫ * ⟪ray q,a j⟫) -
    scale q * sym n (q.2.2.2.2 + s • M) (a i) (a j) = _
  rw [map_add,map_smul]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem variation_radial (q : Jets (n+1)) (M : MatField (n+1)) :
    HasDerivAt (fun s => radial (variation q M s)) (sym n M (ray q) (ray q)) 0 := by
  have he (s : ℝ) : radial (variation q M s) = radial q + s * sym n M (ray q) (ray q) := by
    change sym n (q.2.2.2.2 + s • M) (ray q) (ray q) = _
    rw [map_add,map_smul]
    rfl
  simp only [he]
  simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const
    (sym n M (ray q) (ray q))).const_add (radial q))

theorem Diagonal.variation_speed (h : Diagonal q a κ) (hp : ∀ i, 0 < κ i) (k : ℕ)
    (M : MatField (n+1)) :
    HasDerivAt (fun s => curvature k (variation q M s))
      (fderiv ℝ (matrixSpeed k) (Newton.diag κ) (increment q a M)) 0 := by
  have he (s : ℝ) : curvature k (variation q M s) =
      matrixSpeed k (Newton.diag κ + s • increment q a M) := by
    rw [curvature_in_frame (q := variation q M s) h.regular h.frame,
      variation_matrix,h.matrix]
  simp only [he]
  exact ((matrixSpeed_smooth k hp).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _


theorem Diagonal.derivative (h : Diagonal q a κ) (hp : ∀ i, 0 < κ i)
    (hd : WeakLimit.StrictData (area n) k φ) (M : MatField (n+1)) :
    fderiv ℝ (op k φ) q (direction M) =
      (0 - fderiv ℝ (matrixSpeed k) (Newton.diag κ) (increment q a M) +
        sym n M (ray q) (ray q)) / theta q := by
  have hh : HasFDerivAt (op k φ) (fderiv ℝ (op k φ) q) (variation q M 0) := by
    rw [variation_zero]
    exact ((op_smooth hd (h.mem hp _)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := hh.comp_hasDerivAt 0 (variation_deriv q M)
  have h₂ := (((hasDerivAt_const (0:ℝ) (forcing k φ q)).sub
    (h.variation_speed hp k M)).add (variation_radial q M)).div_const (theta q)
  exact h₁.unique h₂

def speedWeights (k : ℕ) (κ : Fin n → ℝ) (i : Fin n) :=
  fderiv ℝ (curvatureSpeed k) κ (Pi.single i 1)

theorem Diagonal.linearization (h : Diagonal q a κ) (hp : ∀ i, 0 < κ i)
    (hd : WeakLimit.StrictData (area n) k φ) :
    lin (op k φ) q =
      (theta q)⁻¹ • Parabolic.lift (ray q) a (fun i => scale q * speedWeights k κ i) := by
  ext i j
  change fderiv ℝ (op k φ) q (direction (Matrix.single i j 1)) = _
  rw [h.derivative hp hd,matrixSpeed_derivative k hp,derivative_sum,Matrix.smul_apply,
    Parabolic.lift,Matrix.of_apply]
  simp only [Newton.diagonal,increment,Pi.smul_apply,components,smul_eq_mul,sym_single,
    speedWeights]
  rw [div_eq_inv_mul]
  congr 1
  rw [zero_sub,add_comm]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ChristoffelMinkowski.Continuation.Radial.SmoothSymbol
