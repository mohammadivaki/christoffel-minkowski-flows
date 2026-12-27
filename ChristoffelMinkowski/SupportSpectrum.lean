module

public import ChristoffelMinkowski.ProductSupport
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FunProp

/-!
# The Hessian matrix of the support function on the product

The lifted principal frame is orthonormal. The matrix of second derivatives
is V diag(r/|x|) Vᵀ, where V is the matrix of this frame.
-/

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Spherical.ProductSupport
open Newton Continuation TauCeti.PDE

variable {n d : ℕ}

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def columns (e : Fin n → Vec d) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i j => e j i

def spectral (e : Fin n → Vec d) (r : Fin n → ℝ) : Mat d :=
  columns e * diagonal r * (columns e)ᵀ

theorem spectral_apply (e : Fin n → Vec d) (r : Fin n → ℝ) (i j : Fin d) :
    spectral e r i j = ∑ l, r l * e l i * e l j := by
  simp only [spectral,Matrix.mul_apply,Matrix.diagonal_apply,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,columns,of_apply,transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem continuous_spectral :
    Continuous (fun p : (Fin n → Vec d) × (Fin n → ℝ) => spectral p.1 p.2) := by
  apply continuous_matrix
  intro i j
  simp only [spectral_apply]
  fun_prop

theorem gram_apply (e : Fin n → Vec d) (i j : Fin n) :
    ((columns e)ᵀ * columns e) i j = ⟪e j, e i⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mul_apply,columns,dotProduct]

def frames (d n : ℕ) :=
  {e : Fin n → Vec d | (columns e)ᵀ * columns e = 1}

theorem frames_compact (d n : ℕ) : IsCompact (frames d n) := by
  have hc : Continuous (fun e : Fin n → Vec d => (columns e)ᵀ * columns e) := by
    apply continuous_matrix
    intro i j
    simp only [gram_apply]
    fun_prop
  refine (isCompact_univ_pi (fun _ : Fin n => isCompact_sphere (0 : Vec d) 1)).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro e he i _
  have hh := gram_apply e i i
  rw [show (columns e)ᵀ * columns e = 1 from he, Matrix.one_apply_eq,
    real_inner_self_eq_norm_sq] at hh
  rw [mem_sphere,dist_zero_right]
  nlinarith [norm_nonneg (e i)]

variable (B : WeakLimit.Support (Ambient n) n) (u : Directions n) (a : Param n) {x : E n}

def frame (i : Fin n) := lift n (direction B u i)

theorem frame_mem : frame B u ∈ frames (dim n) n := by
  apply Matrix.ext
  intro i j
  rw [gram_apply]
  unfold frame
  rw [inner_lift,point_lift,Matrix.one_apply]
  change ⟪basis B u j,basis B u i⟫ = _
  rw [OrthonormalBasis.inner_eq_ite]
  simp [eq_comm]

theorem matrix (hs : B.Strict) (hx : point n x ≠ 0) (hu : unit (point n x) = u.val) :
    hessianMatrix (f B a) x = spectral (frame B u) (fun i => ‖point n x‖⁻¹ * B.radii u i) := by
  ext i j
  rw [hessianMatrix_apply, second B a hs hx _ _ u hu, spectral_apply]
  simp [frame, EuclideanSpace.inner_single_left]

end ChristoffelMinkowski.Spherical.ProductSupport
