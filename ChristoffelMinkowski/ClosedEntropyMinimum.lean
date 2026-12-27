module

public import ChristoffelMinkowski.ClosedEntropyIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul

/-!
# Strict comparison with boundary points in Lemma 7.1

Suppose z minimizes the entropy in the interior. The first moment
then determines z uniquely. For every other point y of the body,
the midpoint of z and y lies in the interior and has strictly larger
entropy than z. If y has finite entropy, convexity of the integrand
bounds the entropy of the midpoint by the mean of the endpoint values.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace ChristoffelMinkowski.Approximation

open Homotopy WeakLimit

theorem convexOn_entropyKernel (k : ℕ) :
    ConvexOn ℝ (Ioi 0) (entropyKernel k) := by
  unfold entropyKernel
  split_ifs
  · exact strictConcaveOn_log_Ioi.concaveOn.neg
  · simpa only [zpow_neg, zpow_natCast] using!
      (convexOn_zpow (𝕜 := ℝ) (-((k - 1 : ℕ) : ℤ)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure (Sphere E)) {k : ℕ} {h : Sphere E → ℝ} {z y : E}

/-- Here membership in the closed body is part of the minimizing property. -/
def ClosedEntropyPoint (k : ℕ) (h : Sphere E → ℝ) (z : E) : Prop :=
  z ∈ body h ∧ IsMinOn (closedEnergy μ k h) (body h) z

omit [MeasurableSpace E] in
private theorem gap_midpoint (h : Sphere E → ℝ) (z y : E) (u : Sphere E) :
    gap h (midpoint ℝ z y) u = (1 / 2 : ℝ) • gap h z u + (1 / 2 : ℝ) • gap h y u := by
  rw [gap, midpoint_eq_smul_add, invOf_eq_inv, real_inner_smul_left, inner_add_left,
    gap, gap, smul_eq_mul, smul_eq_mul]
  ring

private theorem integral_midpoint (hz : ∀ u, 0 < gap h z u)
    (hy : ∀ᵐ u ∂μ, 0 < gap h y u)
    (iz : Integrable (fun u => entropyKernel k (gap h z u)) μ)
    (iy : Integrable (fun u => entropyKernel k (gap h y u)) μ)
    (im : Integrable (fun u => entropyKernel k (gap h (midpoint ℝ z y) u)) μ) :
    2 * (∫ u, entropyKernel k (gap h (midpoint ℝ z y) u) ∂μ) ≤
      (∫ u, entropyKernel k (gap h z u) ∂μ) + ∫ u, entropyKernel k (gap h y u) ∂μ := by
  rw [← integral_const_mul, ← integral_add iz iy]
  refine integral_mono_ae (im.const_mul 2) (iz.add iy) ?_
  filter_upwards [hy] with u hu
  have H := (convexOn_entropyKernel k).2 (hz u) hu (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [gap_midpoint]
  simp only [smul_eq_mul] at H ⊢
  linarith

variable [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ]

theorem ClosedEntropyPoint.entropyPoint (hk : 0 < k) (hc : Continuous h)
    (hz : z ∈ interior (body h)) (hm : ClosedEntropyPoint μ k h z) :
    EntropyPoint μ k h z := by
  refine ⟨hz, fun y hy => ?_⟩
  have hle : closedEnergy μ k h z ≤ closedEnergy μ k h y := hm.2 (interior_subset hy)
  rw [closedEnergy_interior μ hk hc hz, closedEnergy_interior μ hk hc hy,
    EReal.coe_le_coe_iff] at hle
  exact le_of_mul_le_mul_left hle (entropyFactor_pos hk)

variable [μ.IsOpenPosMeasure]

theorem EntropyPoint.unique (hk : 0 < k) (hc : Continuous h)
    (hz : EntropyPoint μ k h z) (hy : EntropyPoint μ k h y) : y = z :=
  moment_unique μ hk hc ((mem_interior_iff hc).mp hy.1) ((mem_interior_iff hc).mp hz.1)
    (EntropyPoint.moment_eq_zero μ hk hc hy) (EntropyPoint.moment_eq_zero μ hk hc hz)

theorem EntropyPoint.strict_interior (hk : 0 < k) (hc : Continuous h)
    (hz : EntropyPoint μ k h z) (hy : y ∈ interior (body h)) (hne : y ≠ z) :
    energy μ k h z < energy μ k h y := by
  refine lt_of_le_of_ne (hz.2 hy) fun he => hne ?_
  exact EntropyPoint.unique μ hk hc hz ⟨hy, fun x hx => he ▸ hz.2 hx⟩

/-- Every distinct point of the closed body has strictly larger entropy.
A finite boundary value is compared via the interior midpoint. -/
theorem EntropyPoint.strict_closed (hk : 0 < k) (hc : Continuous h)
    (hz : EntropyPoint μ k h z) (hy : y ∈ body h) (hne : y ≠ z) :
    closedEnergy μ k h z < closedEnergy μ k h y := by
  rcases eq_or_lt_of_le (le_top : closedEnergy μ k h y ≤ ⊤) with he | hfin
  · rw [he, closedEnergy_interior μ hk hc hz.1]
    exact EReal.coe_lt_top _
  obtain ⟨hp,iy⟩ := (closedEnergy_lt_top_iff μ hc).mp hfin
  have hm : midpoint ℝ z y ∈ interior (body h) := by
    rw [midpoint_eq_smul_add, smul_add, invOf_eq_inv]
    exact (convex_body h).combo_interior_closure_mem_interior hz.1 (subset_closure hy)
      (by norm_num) (by norm_num) (by norm_num)
  have hn : midpoint ℝ z y ≠ z := fun he => hne ((midpoint_eq_left_iff ℝ).mp he).symm
  have iz := integrable_entropyKernel μ hk hc hz.1
  have im := integrable_entropyKernel μ hk hc hm
  have hpos := (mem_interior_iff hc).mp hz.1
  have hle := integral_midpoint μ hpos hp iz iy im
  have hlt : (∫ u, entropyKernel k (gap h z u) ∂μ) <
      ∫ u, entropyKernel k (gap h (midpoint ℝ z y) u) ∂μ := by
    simp_rw [entropyKernel_eq hk, integral_const_mul]
    exact mul_lt_mul_of_pos_left (EntropyPoint.strict_interior μ hk hc hz hm hn)
      (entropyFactor_pos hk)
  rw [closedEnergy_eq_integral μ (Eventually.of_forall hpos) iz,
    closedEnergy_eq_integral μ hp iy, EReal.coe_lt_coe_iff]
  linarith

theorem EntropyPoint.closed (hk : 0 < k) (hc : Continuous h)
    (hz : EntropyPoint μ k h z) : ClosedEntropyPoint μ k h z := by
  refine ⟨interior_subset hz.1,fun y hy => ?_⟩
  change closedEnergy μ k h z ≤ closedEnergy μ k h y
  by_cases he : y = z
  · subst y
    exact le_rfl
  exact (EntropyPoint.strict_closed μ hk hc hz hy he).le

theorem EntropyPoint.closed_iff (hk : 0 < k) (hc : Continuous h)
    (hz : EntropyPoint μ k h z) (y : E) :
    ClosedEntropyPoint μ k h y ↔ y = z := by
  refine ⟨fun hy => ?_, fun he => he ▸ EntropyPoint.closed μ hk hc hz⟩
  by_contra hn
  exact (EntropyPoint.strict_closed μ hk hc hz hy.1 hn).not_ge (hy.2 (interior_subset hz.1))

theorem EntropyPoint.existsUnique_closed (hk : 0 < k) (hc : Continuous h)
    (hz : EntropyPoint μ k h z) : ∃! y, ClosedEntropyPoint μ k h y :=
  ⟨z, EntropyPoint.closed μ hk hc hz, fun y => (EntropyPoint.closed_iff μ hk hc hz y).mp⟩

theorem closed_iff_entropyPoint (hk : 0 < k) (hc : Continuous h)
    (hex : ∃ z, EntropyPoint μ k h z) (y : E) :
    ClosedEntropyPoint μ k h y ↔ EntropyPoint μ k h y := by
  obtain ⟨z,hz⟩ := hex
  rw [EntropyPoint.closed_iff μ hk hc hz y]
  exact ⟨fun he => he ▸ hz, EntropyPoint.unique μ hk hc hz⟩

local notation "dσ" => Measure.toSphere (volume : Measure E)

/-- On every interpolated body, including both endpoints, the unique
minimizer over the closed body is the interior entropy point. -/
theorem closedMinimizers (hk : 0 < k) (hc : Continuous h) (hp : ∀ u, 0 < h u)
    (hs : ChristoffelMinkowski.Support.IsSupport (body h) h)
    (hm : moment dσ k h 0 = 0) {τ : ℝ} (ht : τ ∈ Icc (0 : ℝ) 1) :
    let s := interpolate h τ
    (∃! v, v ∈ body s ∧ IsMinOn (closedEnergy dσ k s) (body s) v) ∧
      ∀ v, ClosedEntropyPoint dσ k s v ↔ EntropyPoint dσ k s v := by
  have hi := interpolate_continuous hc τ
  have h₀ : (0 : E) ∈ interior (body (interpolate h τ)) :=
    (mem_interior_iff hi).mpr fun u => by
      rw [gap, inner_zero_left, sub_zero]
      exact interpolate_pos hp ht u
  obtain ⟨z,hz⟩ := interiorMinimizers hk hc hp hs hm τ ht
    (compact_body hi) (convex_body _) ⟨0,h₀⟩ (isSupport_interpolate hs ht)
  exact ⟨EntropyPoint.existsUnique_closed dσ hk hi hz,
    closed_iff_entropyPoint dσ hk hi ⟨z,hz⟩⟩

end ChristoffelMinkowski.Approximation
