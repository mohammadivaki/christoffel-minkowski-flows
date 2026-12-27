module

public import ChristoffelMinkowski.GuanMaVariation
public import ChristoffelMinkowski.GuanMaInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The gradient error in the minimum principle

The variation of a principal vector uses the orthogonal complement of
that vector. When applying the second derivative estimate we delete the
corresponding row and column of the variation of the support Hessian.
By Codazzi the omitted entries are first derivatives of the lower test.
The reciprocal root is smooth on pₖ > 0, including the singular forms in
the range of the support Hessian. Thus its second derivative is bounded
there, independently of the least radius.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open Finset hiding diag
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Newton Pinching Evolution

variable {n k : ℕ} {x : Fin n → ℝ} {M : Entries n}
    {B : WeakLimit.Support (Ambient n) n}

/-- Uniform estimate in arbitrary principal frames. -/
theorem covariant_bound (B : WeakLimit.Support (Ambient n) n) :
    ∃ C ≥ 0, ∀ u i, ‖covariant B u i‖ ≤ C := by
  let f := fun p : Directions n × Directions n × Directions n × Directions n =>
    third B.s p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h := B.smooth p.1
    have h₂ := h.fderiv_right (m := ∞) (by simp)
    have h₃ := h₂.fderiv_right (m := ∞) (by simp)
    have hA := (h₂.continuousAt_fderiv (by simp)).comp
      (f := fun q : Directions n × Directions n × Directions n × Directions n => q.1.val)
      (x := p) (continuous_subtypeVal.comp continuous_fst).continuousAt
    have hD := (h₃.continuousAt_fderiv (by simp)).comp
      (f := fun q : Directions n × Directions n × Directions n × Directions n => q.1.val)
      (x := p) (continuous_subtypeVal.comp continuous_fst).continuousAt
    unfold f third
    simp only [Function.comp_def] at hA hD
    refine (((((hD.clm_apply ?_).clm_apply ?_).clm_apply ?_).sub
      (ContinuousAt.mul ?_ ((hA.clm_apply ?_).clm_apply ?_))).sub
      (ContinuousAt.mul ?_ ((hA.clm_apply ?_).clm_apply ?_))).sub
      (ContinuousAt.mul ?_ ((hA.clm_apply ?_).clm_apply ?_))
    all_goals first | exact ContinuousAt.inner (by fun_prop) (by fun_prop) | fun_prop
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hp := le_max_left (0:ℝ) C
  refine ⟨_,hp, fun u i => (pi_norm_le_iff_of_nonneg hp).mpr fun j =>
    (pi_norm_le_iff_of_nonneg hp).mpr fun p => ?_⟩
  exact (hC (u,Parallel.axis B u i,Parallel.axis B u j,Parallel.axis B u p)
    (Set.mem_univ _)).trans (le_max_right _ _)

def normalizedHessian (k : ℕ) (x : Fin n → ℝ) :=
  (scale k x)⁻¹ • fderiv ℝ (fderiv ℝ (reciprocal k)) (diag x)

theorem normalized_bound (hk : 0 < k) (had : Admissible k B) :
    ∃ C ≥ 0, ∀ u, ‖normalizedHessian k (B.radii u)‖ ≤ C := by
  have hc : Continuous (fun u => normalizedHessian k (B.radii u)) := by
    have hr := B.continuous_radii
    have hd : Continuous (fun u => diag (B.radii u)) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      unfold diag
      by_cases h : i = j
      · simp only [h,ite_true]; exact (continuous_apply _).comp hr
      · simp only [ite_eq_right h]; exact continuous_const
    refine continuous_iff_continuousAt.mpr fun u => ?_
    have hp : 0 < pk k (B.radii u) := had u k hk le_rfl
    have hf := (reciprocal_smooth hp).fderiv_right (m := ∞) (by simp)
    have h : ContinuousAt (fun v => pk k (B.radii v)) u := ((continuous_pk k).comp hr).continuousAt
    have hs : ContinuousAt (fun v => scale k (B.radii v)) u :=
      (h.rpow_const (Or.inl hp.ne')).div (continuousAt_const.mul h)
        (mul_pos (Nat.cast_pos.mpr hk) hp).ne'
    exact (hs.inv₀ (scale_pos hk hp).ne').smul
      ((hf.continuousAt_fderiv (by simp)).comp (f := fun v => diag (B.radii v)) hd.continuousAt)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun u => normalizedHessian k (B.radii u)) hc.continuousOn
  exact ⟨max 0 C,le_max_left _ _,fun u => (hC u (Set.mem_univ _)).trans (le_max_right _ _)⟩

def restrictMatrix (j : Fin n) (M : Entries n) : Entries n :=
  fun i p => if i = j ∨ p = j then 0 else M i p

theorem restrict_norm (j : Fin n) (M : Entries n) : ‖restrictMatrix j M‖ ≤ ‖M‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun p => ?_
  unfold restrictMatrix
  split
  · rw [norm_zero]; exact norm_nonneg _
  · exact (norm_le_pi_norm (M i) p).trans (norm_le_pi_norm M i)

theorem restrict_difference (j : Fin n) (hs : ∀ i p, M i p = M p i) :
    ‖M - restrictMatrix j M‖ ≤ Real.sqrt (∑ i, (M i j)^2) := by
  have h (i) : ‖M i j‖ ≤ Real.sqrt (∑ p, (M p j)^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact single_le_sum (f := fun p => (M p j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hp := Real.sqrt_nonneg (∑ i, (M i j)^2)
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hp).mpr fun p => ?_
  simp only [Pi.sub_apply,restrictMatrix]
  split
  · rw [sub_zero]
    next h' =>
      rcases h' with rfl | rfl
      · rw [hs]; exact h _
      · exact h _
  · rw [sub_self,norm_zero]; exact hp

theorem restrict_error (j : Fin n) (hs : ∀ i p, M i p = M p i)
    {A : Entries n →L[ℝ] Entries n →L[ℝ] ℝ} {C D : ℝ} (hc : ‖A‖ ≤ C) (hd : ‖M‖ ≤ D) :
    A M M ≤ A (restrictMatrix j M) (restrictMatrix j M) +
      (2*C*D) * Real.sqrt (∑ i, (M i j)^2) := by
  let K := restrictMatrix j M
  have hK := (restrict_norm j M).trans hd
  have hδ := restrict_difference j hs
  have hC := (norm_nonneg A).trans hc
  have hD := (norm_nonneg M).trans hd
  have h₁ := (le_abs_self _).trans ((A.le_opNorm₂ (M-K) M).trans
    (mul_le_mul (mul_le_mul hc hδ (norm_nonneg _) hC) hd (norm_nonneg _) (by positivity)))
  have h₂ := (le_abs_self _).trans ((A.le_opNorm₂ K (M-K)).trans
    (mul_le_mul (mul_le_mul hc hK (norm_nonneg _) hC) hδ (norm_nonneg _) (by positivity)))
  simp only [map_sub,sub_apply] at h₁ h₂
  change _ ≤ A K K + _
  linarith


theorem normalized_test (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (j : Fin n) (hs : ∀ i p, M i p = M p i) :
    normalizedHessian k x (restrictMatrix j M) (restrictMatrix j M) ≤
      ∑ i, fderiv ℝ (pk k) x (Pi.single i 1) *
        (2 * ∑ p ∈ univ.erase j, (M i p)^2 / x p) := by
  have he (a b) : restrictMatrix j M a b = restrictMatrix j M b a := by
    simp only [restrictMatrix,or_comm (a := a = j),hs a b]
  have h := inverse_test hk hkn hx he
  simp only [normalizedHessian,smul_apply,smul_eq_mul]
  apply (inv_mul_le_iff₀ (scale_pos hk (pk_pos hkn hx))).mpr
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (scale_pos hk (pk_pos hkn hx)).le)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    (pk_partial_pos hk (fun i => (hx i).le) (pk_pos hkn hx) i).le
  rw [← sum_erase_add _ _ (mem_univ j)]
  simp only [show restrictMatrix j M i j = 0 by simp [restrictMatrix],
    zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
  refine sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ (hx p).le
  unfold restrictMatrix
  split
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (M i p)
  · exact le_rfl

theorem error_bound (hk : 0 < k) (hkn : k ≤ n) (had : Admissible k B) :
    ∃ C ≥ 0, ∀ u j, (∀ i, 0 < B.radii u i) →
      normalizedHessian k (B.radii u) (covariant B u j) (covariant B u j) ≤
        (∑ i, fderiv ℝ (pk k) (B.radii u) (Pi.single i 1) *
          (2 * ∑ p ∈ univ.erase j, (covariant B u j i p)^2 / B.radii u p)) +
        C * Real.sqrt (∑ i, (covariant B u j i j)^2) := by
  obtain ⟨A,hA,hA'⟩ := normalized_bound hk had
  obtain ⟨D,hD,hD'⟩ := covariant_bound B
  refine ⟨2*A*D, by positivity, fun u j hu => ?_⟩
  have h := Parallel.symmetric B u j
  exact (restrict_error j h (hA' u) (hD' u j)).trans
    (add_le_add_left (normalized_test hk hkn hu j h) _)

end ChristoffelMinkowski.GuanMa
