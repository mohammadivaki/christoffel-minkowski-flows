module

public import ChristoffelMinkowski.AnnulusMatrix
public import ChristoffelMinkowski.ShortProjection
public import ChristoffelMinkowski.ShortExtension
public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward

/-!
# The Euclidean Cauchy problem for the auxiliary equation

The inverse in the global parabolic Schauder theorem is uniformly bounded
when the ellipticity constant and the bounds on the coefficients are fixed.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {hT : 0 < T}

abbrev Ind (n : ℕ) := Fin (n+1)
abbrev Principal (n : ℕ) (α : ℝ≥0) (T : ℝ) := Ind n → Ind n → Euclidean n α T
abbrev Drift (n : ℕ) (α : ℝ≥0) (T : ℝ) := Ind n → Euclidean n α T

structure Extended (A : Directions n → Array n) (l M : ℝ) (a : Principal n α T)
    (b : Drift n α T) (c : Euclidean n α T) : Prop where
  lower : ∀ p (ξ : Ambient n), l * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j p).toQuadraticForm' ξ
  a_bound : ∀ i j, ‖a i j‖ ≤ M
  b_bound : ∀ i, ‖b i‖ ≤ M
  c_bound : ‖c‖ ≤ M
  principal : ∀ (x : Directions n) t r, r ∈ Icc (1:ℝ) 2 →
    ∀ i j, a i j (slabMk (r • x.val) t) = r^2 * A x i j + x.val i * x.val j
  drift : ∀ (x : Directions n) t r, r ∈ Icc (1:ℝ) 2 →
    ∀ i, b i (slabMk (r • x.val) t) = -trace (A x) * r * x.val i
  potential : ∀ (x : Directions n) t r, r ∈ Icc (1:ℝ) 2 →
    c (slabMk (r • x.val) t) = trace (A x)

theorem principal_identity (A : Array n) (x : Ambient n) (r : ℝ) (H : Bilinear n) :
    (∑ i, ∑ j, (r^2 * A i j + x i * x j) *
      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      r^2 * contraction A H + H x x := by
  rw [contraction_apply]
  have he : H x x = ∑ i, ∑ j, x i * x j * H (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
    conv_lhs => rw [← Parabolic.single_sum x]
    simp only [map_sum,map_smul,sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [he,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem drift_identity (A : Array n) (x : Ambient n) (r : ℝ) (L : Ambient n →L[ℝ] ℝ) :
    (∑ i, -trace A * r * x i * L (EuclideanSpace.single i 1)) =
      -trace A * r * L x := by
  conv_rhs => rw [← Parabolic.single_sum x]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]

variable {A : Directions n → Array n} {l M : ℝ} {a : Principal n α T}
    {b : Drift n α T} {c : Euclidean n α T}

set_option maxHeartbeats 600000 in
theorem Extended.equation (h : Extended A l M a b c) (hα : α ≤ 1) (u : Classical n α hT)
    (x : Directions n) (t : Icc (0:ℝ) T) {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) :
    euclideanParabolicOperatorL hα a b c u (slabMk (r • x.val) t) =
      timeDerivL u (slabMk (r • x.val) t) - annular (A x) x.val r (slice u t) := by
  rw [euclideanParabolicOperatorL_apply]
  simp only [h.principal x t r hr,h.drift x t r hr,h.potential x t r hr]
  rw [principal_identity,drift_identity,annular]
  unfold slice
  rw [u.fderiv_fderiv_eq,u.fderiv_eq]
  ring!


end ChristoffelMinkowski.Short
