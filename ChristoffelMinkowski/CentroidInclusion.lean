module

public import ChristoffelMinkowski.Centroid
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# The centroid inclusions in Lemma 4.2

We prove both inclusions cited from Schneider [Sch13, p. 320] in the proof
of Lemma 4.2 on p. 2383. Fix a unit vector u and a point p of the body K.
The integral of s(u) − ⟪x,u⟫ over tK + (1 − t)p is at most its integral
over K for 0 < t ≤ 1. Its left derivative at t = 1 is nonnegative.
When the centroid is zero, this yields ⟪p,u⟫ ≥ −(n + 1)s(u).
-/

public section
noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace ChristoffelMinkowski.Spherical

variable {n : ℕ} {K : Set (Ambient n)} {s : Directions n → ℝ}

private theorem first_moment_zero (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hc : centroid K = 0) : ∫ x in K, x ∂volume = 0 := by
  have hm : 0 < volume.real K :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hi).trans_le
      (measure_mono interior_subset)).ne' hK.measure_lt_top.ne
  exact (smul_eq_zero.mp hc).resolve_left (inv_ne_zero hm.ne')

private theorem integral_affine (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hc : centroid K = 0) (u : Directions n) (a t : ℝ) :
    (∫ x in K, a - t * ⟪u.val, x⟫ ∂volume) = volume.real K * a := by
  have hx : IntegrableOn (fun x => x) K volume := continuousOn_id.integrableOn_compact hK
  have hg : IntegrableOn (fun x => t * ⟪u.val, x⟫) K volume :=
    (continuous_const.mul (continuous_const.inner continuous_id)).continuousOn.integrableOn_compact hK
  rw [integral_sub (integrableOn_const hK.measure_lt_top.ne) hg, integral_const_mul,
    setIntegral_const, smul_eq_mul, integral_inner (𝕜 := ℝ) hx u.val,
    first_moment_zero hK hi hc, inner_zero_right, mul_zero, sub_zero]

private theorem integral_contraction (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hc : centroid K = 0) (u : Directions n) (p : Ambient n) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x in (fun y => y + (1 - t) • p) '' (t • K), a - ⟪u.val, x⟫ ∂volume) =
      volume.real K * (t ^ (n + 1) * (a - (1 - t) * ⟪u.val, p⟫)) := by
  let c := (1 - t) • p
  let f := fun y => a - ⟪u.val, y + c⟫
  have H := Measure.setIntegral_comp_smul_of_pos volume f K ht
  have hd : Module.finrank ℝ (Ambient n) = n + 1 := by simp [Ambient]
  rw [hd, smul_eq_mul] at H
  have he : (∫ x in K, f (t • x) ∂volume) = volume.real K * (a - (1 - t) * ⟪u.val, p⟫) := by
    rw [← integral_affine hK hi hc u _ t]
    apply setIntegral_congr_fun hK.measurableSet
    intro x _
    simp only [f, c, inner_add_right, real_inner_smul_right]
    ring
  have hI := (measurePreserving_add_right volume c).setIntegral_image_emb
    (MeasurableEquiv.addRight c).measurableEmbedding (fun x => a - ⟪u.val, x⟫) (t • K)
  rw [hI]
  change (∫ y in t • K, f y ∂volume) = _
  rw [mul_left_comm, ← he, H, mul_inv_cancel_left₀ (pow_pos ht _).ne']

private theorem contraction_le (hK : IsCompact K) (hconv : Convex ℝ K)
    (hi : (interior K).Nonempty) (hc : centroid K = 0)
    (hs : Support.IsSupport K s) (u : Directions n) {p : Ambient n} (hp : p ∈ K)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    t ^ (n + 1) * (s u - (1 - t) * ⟪u.val, p⟫) ≤ s u := by
  have hm : 0 < volume.real K :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hi).trans_le
      (measure_mono interior_subset)).ne' hK.measure_lt_top.ne
  have hsub : (fun y => y + (1 - t) • p) '' (t • K) ⊆ K := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hconv hx hp ht.1.le (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
  have hg : IntegrableOn (fun x => s u - ⟪u.val, x⟫) K volume :=
    (continuous_const.sub (continuous_const.inner continuous_id)).continuousOn.integrableOn_compact hK
  have hn : 0 ≤ᵐ[volume.restrict K] (fun x => s u - ⟪u.val, x⟫) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact sub_nonneg.mpr ((real_inner_comm _ _).le.trans (hs.inner_le hx u))
  have h := setIntegral_mono_set hg hn (Eventually.of_forall hsub)
  have he := integral_affine hK hi hc u (s u) 1
  simp only [one_mul] at he
  rw [integral_contraction hK hi hc u p (s u) ht.1, he] at h
  exact le_of_mul_le_mul_left h hm

/-- The two supporting distances in opposite directions differ by a factor
of at most the ambient dimension. -/
theorem opposite_support_le (hK : IsCompact K) (hconv : Convex ℝ K)
    (hi : (interior K).Nonempty) (hc : centroid K = 0)
    (hs : Support.IsSupport K s) (u : Directions n) :
    s (-u) ≤ (n + 1 : ℝ) * s u := by
  obtain ⟨p, hp, he⟩ := (hs (-u)).1
  have hpu : ⟪u.val, p⟫ = -s (-u) := by
    change ⟪p, (-u).val⟫ = _ at he
    rw [coe_neg_sphere, inner_neg_right] at he
    rw [real_inner_comm, ← he, neg_neg]
  let F := fun t : ℝ => t ^ (n + 1) * (s u - (1 - t) * ⟪u.val, p⟫)
  have hd : HasDerivAt F ((n + 1 : ℝ) * s u + ⟪u.val, p⟫) 1 := by
    have H := (((hasDerivAt_id' (1 : ℝ)).const_sub 1).mul_const ⟪u.val, p⟫).const_sub (s u)
    exact (((hasDerivAt_id' (1 : ℝ)).fun_pow (n + 1)).mul H).congr_deriv (by simp)
  have hnonneg : 0 ≤ (n + 1 : ℝ) * s u + ⟪u.val, p⟫ := by
    apply ge_of_tendsto hd.tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    have hneg : t < 0 := ht
    have ht1 : 1 + t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [smul_eq_mul]
    apply mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hneg.le)
    exact sub_nonpos.mpr (by simpa [F] using contraction_le hK hconv hi hc hs u hp ht1)
  rw [hpu] at hnonneg
  exact sub_nonneg.mp (by simpa only [sub_eq_add_neg] using hnonneg)

/-- A point satisfying the support inequalities of a compact convex body
belongs to that body. A nearest point supplies a separating direction. -/
theorem mem_of_support_le (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) (hs : Support.IsSupport K s) {x : Ambient n}
    (hx : ∀ u, ⟪x, u.val⟫ ≤ s u) : x ∈ K := by
  obtain ⟨y, hy, he⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv x
  by_contra hn
  have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hy hn).symm)
  let u : Directions n := ⟨‖x - y‖⁻¹ • (x - y), by simp [norm_smul, hp.ne']⟩
  obtain ⟨p, hpm, hpu⟩ := (hs u).1
  have hle : ⟪p - y, u.val⟫ ≤ 0 := by
    change ⟪p - y, ‖x - y‖⁻¹ • (x - y)⟫ ≤ 0
    rw [real_inner_smul_right, real_inner_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le)
      ((norm_eq_iInf_iff_real_inner_le_zero hconv hy).mp he p hpm)
  have heq : ⟪x - y, u.val⟫ = ‖x - y‖ := by
    change ⟪x - y, ‖x - y‖⁻¹ • (x - y)⟫ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hp.ne']
  change ⟪p, u.val⟫ = s u at hpu
  rw [inner_sub_left, hpu] at hle
  rw [inner_sub_left] at heq
  linarith [hx u]

/-- The left inclusion in Lemma 4.2 for bodies with centroid at the origin. -/
theorem centroidInclusion (hK : IsCompact K) (hconv : Convex ℝ K)
    (hi : (interior K).Nonempty) (hc : centroid K = 0)
    (hs : Support.IsSupport K s) : Support.CentroidInclusion n K s := by
  intro r _ hw x hx
  apply mem_of_support_le hK hconv (hi.mono interior_subset) hs
  intro u
  have hu : ⟪x, u.val⟫ ≤ r := (real_inner_le_norm _ _).trans
    (by simpa using mem_closedBall_zero_iff.mp hx)
  have he := hw u
  unfold Support.width at he
  apply hu.trans
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 2 by positivity)
  linarith [opposite_support_le hK hconv hi hc hs u]

/-- Both sides of the width estimate for each direction separately. -/
theorem centroid_support_bounds (hK : IsCompact K) (hconv : Convex ℝ K)
    (hi : (interior K).Nonempty) (hc : centroid K = 0)
    (hs : Support.IsSupport K s) (u : Directions n) :
    Support.width s u / (n + 2 : ℝ) ≤ s u ∧
    s u ≤ (n + 1 : ℝ) / (n + 2 : ℝ) * Support.width s u := by
  have hp : (0 : ℝ) < n + 2 := by positivity
  unfold Support.width
  rw [div_le_iff₀ hp, div_mul_eq_mul_div, le_div_iff₀ hp]
  have hv := opposite_support_le hK hconv hi hc hs (-u)
  rw [neg_neg] at hv
  constructor <;> linarith [opposite_support_le hK hconv hi hc hs u]

/-- Schneider's two inclusions for K translated by its centroid. The bounds
a and b may be the minimum and maximum widths of K. -/
theorem centroid_inclusions (hK : IsCompact K) (hconv : Convex ℝ K)
    (hi : (interior K).Nonempty) (hs : Support.IsSupport K s)
    {a b : ℝ} (ha : 0 ≤ a) (hw : ∀ u, Support.width s u ∈ Icc a b) :
    closedBall 0 (a / (n + 2 : ℝ)) ⊆ (fun x => x - centroid K) '' K ∧
      (fun x => x - centroid K) '' K ⊆ closedBall 0 ((n + 1 : ℝ) / (n + 2 : ℝ) * b) := by
  let J := (fun x => x - centroid K) '' K
  let q := fun u : Directions n => s u - ⟪centroid K, u.val⟫
  have hJ : IsCompact J := hK.image (continuous_id.sub continuous_const)
  have hJc : Convex ℝ J := by
    simpa only [J, sub_eq_add_neg, add_comm] using hconv.translate (-centroid K)
  have hJi : (interior J).Nonempty := by
    change (interior ((Homeomorph.subRight (centroid K)) '' K)).Nonempty
    rw [← Homeomorph.image_interior]
    exact hi.image _
  have hJz : centroid J = 0 := centroid_sub_centroid hK hi
  have hq : Support.IsSupport J q := support_sub_centroid hs
  have hwq (u) : Support.width q u = Support.width s u := by
    simp only [Support.width, q, coe_neg_sphere, inner_neg_right]
    ring
  have hb : 0 ≤ b := by
    obtain ⟨u⟩ := directions_nonempty n
    exact ha.trans ((hw u).1.trans (hw u).2)
  constructor
  · apply centroidInclusion hJ hJc hJi hJz hq _ (by positivity)
    intro u
    rw [mul_div_cancel₀ _ (show (n + 2 : ℝ) ≠ 0 by positivity), hwq]
    exact (hw u).1
  · apply hq.subset_ball (by positivity)
    intro u
    apply (centroid_support_bounds hJ hJc hJi hJz hq u).2.trans
    rw [hwq]
    exact mul_le_mul_of_nonneg_left (hw u).2 (by positivity)

end ChristoffelMinkowski.Spherical
