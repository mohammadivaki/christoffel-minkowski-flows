module

public import ChristoffelMinkowski.BellmanBounds

/-!
# The two integrals in Lemma 6.2

We join the two shape operators by a segment in the pinched cone. The differential of the speed is uniformly bounded along the segment. By homogeneity, this also bounds the speed, even when the principal curvatures approach zero.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching Regularity

variable {n k : ℕ} {a b R : Mat n} {l L U M K C H B ε τ : ℝ} {V dV : ℝ → ℝ}

/-- The differential of the matrix speed on the segment from a to b. -/
def linearization (k : ℕ) (a b : Mat n) (s : ℝ) : Mat n →L[ℝ] ℝ :=
  fderiv ℝ (matrixSpeed k) (segment a b s)

theorem segment_data (ha : a ∈ cone ε n) (hb : b ∈ cone ε n) (hV : ContDiff ℝ ∞ V)
    (k : ℕ) (τ : ℝ) :
    SegmentData (matrixSpeed k) a b (fun s => V (s * τ)) (fun s => deriv V (s * τ))
      (linearization k a b) τ := by
  have hh (s) (hs : s ∈ uIcc (0:ℝ) 1) : ContDiffAt ℝ ∞ (matrixSpeed k) (segment a b s) :=
    speed_smooth (segment_mem ha hb (by rwa [uIcc_of_le zero_le_one] at hs)) k
  have hτ : Continuous (fun s => s * τ) := continuous_id.mul continuous_const
  refine ⟨fun s _ => ?_,fun s hs => ((hh s hs).differentiableAt (by simp)).hasFDerivAt,
    ((hV.continuous_deriv (by simp)).comp hτ).continuousOn,fun s hs => ?_⟩
  · have hd : HasDerivAt (fun r => r * τ) τ s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const τ
    exact ((hV.differentiable (by simp) _).hasDerivAt.comp s hd).congr_deriv (mul_comm _ _)
  · have hc : ContinuousAt (segment a b) s := by unfold Regularity.segment; fun_prop
    exact (((hh s hs).fderiv_right (m := 1) (by simp)).continuousAt.comp hc).continuousWithinAt

theorem segment_bound (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖segment a b s‖ ≤ M := by
  have he : segment a b s = (1-s) • a + s • b := by
    rw [Regularity.segment,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.1,Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left hb hs.1)).trans_eq (by ring)

theorem integral_bound {g : ℝ → ℝ} (h : ∀ s ∈ Icc (0:ℝ) 1, |g s| ≤ M) :
    |∫ s in (0:ℝ)..1, g s| ≤ M := by
  rw [← Real.norm_eq_abs]
  have hi : ∀ s ∈ uIoc (0:ℝ) 1, ‖g s‖ ≤ M := by
    rw [uIoc_of_le zero_le_one]
    exact fun s hs => (Real.norm_eq_abs _).trans_le (h s ⟨hs.1.le,hs.2⟩)
  simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hi

theorem normBound_nonneg (n : ℕ) (hL : 0 < L) : 0 ≤ normBound n L := by
  unfold normBound
  positivity

theorem speed_integral (hk : 0 < k) (hkn : k ≤ n) (h : Bounds n k ε l L)
    (ha : a ∈ cone ε n) (hb : b ∈ cone ε n) (ha' : ‖a‖ ≤ M) (hb' : ‖b‖ ≤ M)
    (hd : ∀ s ∈ Icc (0:ℝ) 1, |dV s| ≤ K) :
    |∫ s in (0:ℝ)..1, dV s * matrixSpeed k (segment a b s)| ≤ K * (normBound n L * M) := by
  apply integral_bound
  intro s hs
  have hc := segment_mem ha hb hs
  rw [abs_mul]
  refine mul_le_mul (hd s hs) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hd s hs))
  rw [← euler hk hkn hc]
  exact (h.derivative hc _).trans (mul_le_mul_of_nonneg_left (segment_bound ha' hb' hs)
    (normBound_nonneg _ h.upper))

theorem coefficient_integral (h : Bounds n k ε l L)
    (ha : a ∈ cone ε n) (hb : b ∈ cone ε n) (hr : ‖R‖ ≤ B)
    (hv : ∀ s ∈ Icc (0:ℝ) 1, |V s| ≤ U)
    (hd : SegmentData (matrixSpeed k) a b V dV (linearization k a b) τ) :
    |coefficient V (linearization k a b) R| ≤ U * (normBound n L * B) := by
  have hc : ContinuousOn V (uIcc 0 1) :=
    fun s hs => (hd.velocity s hs).continuousAt.continuousWithinAt
  rw [coefficient_apply hc hd.continuous_L]
  apply integral_bound
  intro s hs
  rw [abs_mul]
  refine mul_le_mul (hv s hs) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hv s hs))
  exact (h.derivative (segment_mem ha hb hs) _).trans
    (mul_le_mul_of_nonneg_left hr (normBound_nonneg _ h.upper))

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
