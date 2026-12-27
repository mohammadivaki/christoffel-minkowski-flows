module

public import ChristoffelMinkowski.GeneralPinchingSpeed
public import ChristoffelMinkowski.MatrixSpeed
public import ChristoffelMinkowski.AndrewsInequality

/-!
# Speeds covered by Remark 3.2

The trace speed and all the curvature quotients in (1.8) satisfy the
algebraic speed assumptions. The verification is independent of the
choice of a multiplier and of a particular motion.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Pinching

open Evolution Spectral

variable {n k : ℕ} {F : Entries n → ℝ}

/-- The trace of the mixed Weingarten matrix is the mean curvature. -/
theorem AndrewsSpeed.meanCurvature :
    AndrewsSpeed (fun M : Entries n => ∑ i, M i i) := by
  let L : Entries n →L[ℝ] ℝ :=
    ∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i)
  have he (M : Entries n) : L M = ∑ i, M i i := by
    simp [L, ContinuousLinearMap.comp_apply]
  rw [← funext he]
  refine AndrewsSpeed.of_homogeneous (fun P _ c _ => L.map_smul c (h P)) ?_
  intro P S _ _ _ _
  have hD := S.first.unique L.hasFDerivAt
  have hD' : HasFDerivAt (𝕜 := ℝ) (fderiv ℝ L) 0 (h P) := by
    rw [show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv]
    exact hasFDerivAt_const _ _
  have h₂ := S.second.unique hD'
  have hz (m : Fin n) : P.secondDerivativeTerm m = 0 := by
    have hh := S.components (fun p q => P.T p q m) (fun p q => P.T p q m)
    rw [h₂] at hh
    exact hh.symm.trans (by simp)
  constructor
  · intro j
    have hh := S.diagonal (diagonalMatrix (Pi.single j 1))
    rw [hD, he] at hh
    simp [diagonalMatrix, Pi.single_apply, mul_ite] at hh
    exact zero_le_one.trans_eq hh
  intro ε _ i _ _ η hη
  refine ⟨0, ?_⟩
  simpa [Frame.gradientTerm, hz, Frame.correction] using hη

/-- All spectral realizations of the quotient speed meet the same criterion,
including at repeated principal curvatures. -/
theorem AndrewsSpeed.of_quotient (hk : 0 < k) (hkn : k ≤ n)
    (hF : ∀ (P : Frame n) (M : Entries n), Spectral P M → F M = curvatureSpeed k P.κ) :
    AndrewsSpeed F := by
  intro P S hval hp hswap hcod
  have hdiag (v : Fin n → ℝ) : F (diagonalMatrix v) = curvatureSpeed k v :=
    hF {P with κ := v} _ (spectral_diagonal _)
  have hd := speed_differential S hdiag hp
  have he : Euler P := euler_of_curvatureSpeed P hk hkn hp (hval.trans (hdiag _)) hd
  have hpos (i) : 0 < P.dF i := by rw [hd]; exact curvature_elliptic hk hkn hp _
  refine ⟨fun i => (hpos i).le, (P.eulerDifference_eq_zero he).ge, ?_⟩
  have hD : S.D ≠ 0 := by
    let i : Fin n := ⟨0, hk.trans_le hkn⟩
    intro hz
    have hh := S.diagonal (diagonalMatrix (Pi.single i 1))
    simp [hz, diagonalMatrix, Pi.single_apply, mul_ite, (hpos i).ne] at hh
  have hineq := divided_ineq S hF hk hkn hp hD hd
  apply SpectralHessian.andrews _ hp
  refine {
    D := diagonalHessian k P.κ
    b := dividedDifference S
    positive := hpos
    diag := dividedDifference_zero S
    symm := dividedDifference_symm S
    nonneg := fun p q => (hineq p q).1
    upper := fun p q => (hineq p q).2
    diff := divided_difference S hF hk hkn hp hD hd
    concave := curvature_concave hk hkn hp
    inverse := ?_
    expansion := ?_
    swap := hswap
    codazzi := hcod }
  · simp_rw [hd]
    exact curvature_inverse_concave hk hkn hp
  intro m
  have hh := hessian_expansion S hF hp hD (M := fun p q => P.T p q m)
    (fun p q => hswap p q m)
  rw [S.components] at hh
  exact hh

theorem AndrewsSpeed.quotient (hk : 0 < k) (hkn : k ≤ n) :
    AndrewsSpeed (matrixSpeed k : Entries n → ℝ) :=
  AndrewsSpeed.of_quotient hk hkn (matrixSpeed_spectral k)

end ChristoffelMinkowski.Pinching

