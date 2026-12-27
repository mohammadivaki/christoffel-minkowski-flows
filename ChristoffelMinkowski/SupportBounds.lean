module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Support function bounds in Lemma 4.2

The measure on the sphere is the spherical measure induced by an additive Haar
measure on the ambient real inner product space. An integral bound controls the
circumradius by integration over a cap. For the inradius we assume the width
comparison, the inclusion for a body translated by its centroid, and monotonicity
of the mixed volume under inclusion in a ball.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace ChristoffelMinkowski.Support

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "S" => sphere (0 : E) 1

/-- The support function of K on the unit sphere. -/
def IsSupport (K : Set E) (s : S → ℝ) : Prop :=
  ∀ u : S, IsGreatest ((fun x => ⟪x, (u : E)⟫) '' K) (s u)

def width (s : S → ℝ) (u : S) : ℝ := s u + s (-u)

variable {K : Set E} {s : sphere (0 : E) 1 → ℝ}

theorem IsSupport.inner_le (hs : IsSupport K s) {x : E} (hx : x ∈ K) (u : S) :
    ⟪x, (u : E)⟫ ≤ s u := (hs u).2 ⟨x, hx, rfl⟩

/-- Subtracting the centroid, or any fixed vector, changes the support function
by a linear function on the ambient space restricted to the sphere. -/
theorem IsSupport.translate (hs : IsSupport K s) (c : E) :
    IsSupport ((fun x => x - c) '' K) (fun u => s u - ⟪c, (u : E)⟫) := by
  intro u
  constructor
  · obtain ⟨x, hx, he⟩ := (hs u).1
    exact ⟨x - c, ⟨x, hx, rfl⟩, (inner_sub_left _ _ _).trans (congrArg (· - ⟪c, (u : E)⟫) he)⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change ⟪x - c, (u : E)⟫ ≤ s u - ⟪c, (u : E)⟫
    rw [inner_sub_left]
    exact sub_le_sub (hs.inner_le hx u) le_rfl

private theorem unit_direction {x : E} (hn : 0 < ‖x‖) :
    ∃ u : S, ⟪x, (u : E)⟫ = ‖x‖ := by
  refine ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, hn.ne']⟩, ?_⟩
  change ⟪x, ‖x‖⁻¹ • x⟫ = _
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn.ne']

theorem IsSupport.subset_ball (hs : IsSupport K s) {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ u, s u ≤ R) : K ⊆ closedBall 0 R := by
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  by_cases he : x = 0
  · simpa [he] using hR
  have hn := norm_pos_iff.mpr he
  obtain ⟨u, hxu⟩ := unit_direction hn
  exact hxu.ge.trans ((hs.inner_le hx u).trans (hu u))

theorem IsSupport.width_nonneg (hs : IsSupport K s) (u : S) : 0 ≤ width s u := by
  obtain ⟨x, hx, hxu⟩ := (hs u).1
  have he := hs.inner_le hx (-u)
  rw [coe_neg_sphere, inner_neg_right] at he
  exact neg_le_iff_add_nonneg'.mp (hxu ▸ he)

theorem IsSupport.nonneg (hs : IsSupport K s) (h₀ : (0 : E) ∈ K) (u : S) :
    0 ≤ s u := by simpa using hs.inner_le h₀ u

theorem IsSupport.continuous (hs : IsSupport K s) (hK : IsCompact K) : Continuous s := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_norm.continuousOn
  have hsub (u v : S) : s u - s v ≤ (Real.toNNReal R : ℝ) * dist u v := by
    obtain ⟨x, hx, hxu⟩ := (hs u).1
    have hxr : ‖x‖ ≤ (Real.toNNReal R : ℝ) :=
      (show ‖x‖ ≤ R from hR ⟨x, hx, rfl⟩).trans (Real.le_coe_toNNReal _)
    calc
      _ ≤ ⟪x, (u : E)⟫ - ⟪x, (v : E)⟫ := sub_le_sub hxu.ge (hs.inner_le hx v)
      _ = ⟪x, (u : E) - (v : E)⟫ := (inner_sub_right _ _ _).symm
      _ ≤ ‖x‖ * ‖(u : E) - (v : E)‖ := real_inner_le_norm _ _
      _ ≤ _ := by
        rw [Subtype.dist_eq, dist_eq_norm_sub]
        exact mul_le_mul_of_nonneg_right hxr (norm_nonneg _)
  apply (LipschitzWith.of_dist_le_mul (K := R.toNNReal) ?_).continuous
  intro u v
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, hsub u v⟩
  rw [neg_le, neg_sub, dist_comm]
  exact hsub v u

theorem IsSupport.bounds_of_balls (hs : IsSupport K s) {a b : ℝ} (ha : 0 ≤ a)
    (hin : closedBall 0 a ⊆ K) (hout : K ⊆ closedBall 0 b) (u : S) :
    s u ∈ Icc a b := by
  constructor
  · have hx : a • (u : E) ∈ closedBall 0 a := by
      simp [norm_smul, abs_of_nonneg ha]
    simpa [real_inner_smul_left, real_inner_self_eq_norm_sq] using hs.inner_le (hin hx) u
  · obtain ⟨x, hx, he⟩ := (hs u).1
    rw [← he]
    exact (real_inner_le_norm _ _).trans (by simpa using mem_closedBall_zero_iff.mp (hout hx))

/-- The cap of chordal radius 1/2 about the direction of x. -/
theorem exists_cap (hs : IsSupport K s) {x : E} (hx : x ∈ K) (hne : x ≠ 0) :
    ∃ u : S, ∀ v ∈ ball u (1 / 2), ‖x‖ / 2 ≤ s v := by
  have hn := norm_pos_iff.mpr hne
  obtain ⟨u, hxu⟩ := unit_direction hn
  refine ⟨u, fun v hv => ?_⟩
  have hd : ‖(u : E) - (v : E)‖ ≤ 1 / 2 := by
    rw [← dist_eq_norm_sub, ← Subtype.dist_eq, dist_comm]
    exact (mem_ball.mp hv).le
  have he := (real_inner_le_norm x ((u : E) - (v : E))).trans
    (mul_le_mul_of_nonneg_left hd hn.le)
  rw [inner_sub_right, hxu] at he
  exact le_trans (by linarith only [he]) (hs.inner_le hx v)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A common positive lower bound for the spherical measure of all the caps. -/
def capBound : ℝ :=
  (Measure.toSphereBallBound (Module.finrank ℝ E) (1 / 2) : ℝ) * μ.real (ball 0 1)

omit [BorelSpace E] in
theorem capBound_pos : 0 < capBound μ := by
  have hm : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  exact mul_pos (NNReal.coe_pos.mpr (Measure.toSphereBallBound_pos _ _)) hm

theorem capBound_le (u : S) : capBound μ ≤ μ.toSphere.real (ball u (1 / 2)) :=
  μ.toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball (by norm_num) u

/-- The cap estimate bounds every point of the body by the same weighted integral. -/
theorem norm_mul_le_energy {φ : S → ℝ} {m : ℝ} (hm : 0 < m)
    (hφ : Continuous φ) (hl : ∀ u, m ≤ φ u)
    (hs : IsSupport K s) (hK : IsCompact K) (h₀ : (0 : E) ∈ K)
    {x : E} (hx : x ∈ K) :
    ‖x‖ * (capBound μ * m / 2) ≤ ∫ u, s u * φ u ∂μ.toSphere := by
  have hi : Integrable (fun u => s u * φ u) μ.toSphere :=
    ((hs.continuous hK).mul hφ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hn (u : S) : 0 ≤ s u * φ u := mul_nonneg (hs.nonneg h₀ u) (hm.le.trans (hl u))
  by_cases he : x = 0
  · simpa [he] using integral_nonneg (μ := μ.toSphere) hn
  obtain ⟨v, hv⟩ := exists_cap hs hx he
  calc
    _ = capBound μ * (‖x‖ / 2 * m) := by ring
    _ ≤ μ.toSphere.real (ball v (1 / 2)) * (‖x‖ / 2 * m) :=
      mul_le_mul_of_nonneg_right (capBound_le μ v) (by positivity)
    _ = ∫ _ in ball v (1 / 2), ‖x‖ / 2 * m ∂μ.toSphere := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ u in ball v (1 / 2), s u * φ u ∂μ.toSphere := by
      refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
        measurableSet_ball fun u hu => ?_
      exact mul_le_mul (hv u hu) (hl u) hm.le (hs.nonneg h₀ u)
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall hn)

/-- For the unnormalized elementary symmetric polynomial the mixed integral on
a ball of radius R is the area of the unit sphere times (n choose k) times R^(k+1). -/
def BallComparison (n k : ℕ) (s p : S → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → (∀ u, s u ≤ R) →
    (∫ u, s u * p u ∂μ.toSphere) ≤ μ.toSphere.real univ * (n.choose k : ℝ) * R^(k+1)

/-- The inclusion for a convex body with centroid at the origin in dimension n + 1. -/
def CentroidInclusion (n : ℕ) (K : Set E) (s : S → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → (∀ u, (n + 2 : ℝ) * r ≤ width s u) → closedBall 0 r ⊆ K

variable {n k : ℕ} {C L : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem ballComparison_of_inclusion {p : S → ℝ} (hs : IsSupport K s)
    (hmix : ∀ R : ℝ, 0 ≤ R → K ⊆ closedBall 0 R →
      (∫ u, s u * p u ∂μ.toSphere) ≤ μ.toSphere.real univ * (n.choose k : ℝ) * R^(k+1)) :
    BallComparison μ n k s p :=
  fun R hR hu => hmix R hR (hs.subset_ball hR hu)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem CentroidInclusion.zero_mem (hs : IsSupport K s) (hcen : CentroidInclusion n K s) :
    (0 : E) ∈ K :=
  hcen 0 le_rfl (fun u => by simpa using hs.width_nonneg u) (mem_closedBall_self le_rfl)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A positive mixed integral bounds every width from below. -/
theorem width_lower {p : S → ℝ}
    (hs : IsSupport K s) (h₀ : (0 : E) ∈ K)
    (hC : 0 < C) (hw : ∀ u v, width s u ≤ C * width s v)
    (hL : 0 < L) (hl : L ≤ ∫ u, s u * p u ∂μ.toSphere)
    (hvol : 0 < μ.toSphere.real univ * (n.choose k : ℝ))
    (hmix : BallComparison μ n k s p) (v : S) :
    (L / (μ.toSphere.real univ * (n.choose k : ℝ))) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ / C ≤ width s v := by
  let R := C * width s v
  have hr : 0 ≤ R := mul_nonneg hC.le (hs.width_nonneg v)
  have hu (u : S) : s u ≤ R := (le_add_of_nonneg_right (hs.nonneg h₀ (-u))).trans (hw u v)
  have h := (div_le_iff₀' hvol).mpr (hl.trans (hmix R hr hu))
  have hroot := Real.rpow_le_rpow (div_pos hL hvol).le h
    (inv_nonneg.mpr (Nat.cast_nonneg (k+1)))
  rw [Real.pow_rpow_inv_natCast hr (Nat.succ_ne_zero k)] at hroot
  exact (div_le_iff₀' hC).mpr hroot

/-- Lemma 4.2 with a general time set. The centroids of the bodies K t have
already been translated to the origin. The hypotheses on the integrals follow
from the monotonicity and conservation laws when the initial mixed integral
is positive. -/
theorem uniform_support_bounds {T : Type*} {K : T → Set E} {s p : T → S → ℝ}
    {φ : S → ℝ} {U : ℝ}
    (hdim : Module.finrank ℝ E = n + 1) (hkn : k ≤ n)
    (hφ : Continuous φ) (hφpos : ∀ u, 0 < φ u)
    (hK : ∀ t, IsCompact (K t)) (hs : ∀ t, IsSupport (K t) (s t))
    (hC : 0 < C) (hw : ∀ t u v, width (s t) u ≤ C * width (s t) v)
    (hcen : ∀ t, CentroidInclusion n (K t) (s t))
    (hmix : ∀ t, BallComparison μ n k (s t) (p t))
    (hL : 0 < L) (hl : ∀ t, L ≤ ∫ u, s t u * p t u ∂μ.toSphere)
    (hu : ∀ t, (∫ u, s t u * φ u ∂μ.toSphere) ≤ U) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t, closedBall 0 a ⊆ K t ∧
      K t ⊆ closedBall 0 b ∧ ∀ u, s t u ∈ Icc a b := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.succ_pos n)
  have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  obtain ⟨v, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuousOn
  have hvol : 0 < μ.toSphere.real univ * (n.choose k : ℝ) := by
    have hm : 0 < μ.real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
    rw [μ.toSphere_real_apply_univ, hdim]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hm)
      (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  let r := (L / (μ.toSphere.real univ * (n.choose k : ℝ))) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ / C
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos (div_pos hL hvol) _) hC
  let a := r / (n + 2 : ℝ)
  let b := max 1 U / (capBound μ * φ v / 2)
  have ha : 0 < a := div_pos hr (by positivity)
  have hc : 0 < capBound μ * φ v / 2 := half_pos (mul_pos (capBound_pos μ) (hφpos v))
  have hb : 0 < b := div_pos (zero_lt_one.trans_le (le_max_left _ _)) hc
  refine ⟨a, b, ha, hb, fun t => ?_⟩
  have h₀ := CentroidInclusion.zero_mem (hs t) (hcen t)
  have hin : closedBall 0 a ⊆ K t := by
    apply hcen t a ha.le
    intro u
    unfold a
    rw [mul_div_cancel₀ _ (show (n + 2 : ℝ) ≠ 0 by positivity)]
    exact width_lower μ (hs t) h₀ hC (hw t) hL (hl t) hvol (hmix t) u
  have hout : K t ⊆ closedBall 0 b := by
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    apply (le_div_iff₀ hc).mpr
    exact (norm_mul_le_energy μ (hφpos v) hφ (fun u => hmin (mem_univ u))
      (hs t) (hK t) h₀ hx).trans ((hu t).trans (le_max_right _ _))
  exact ⟨hin, hout, (hs t).bounds_of_balls ha.le hin hout⟩

end ChristoffelMinkowski.Support
