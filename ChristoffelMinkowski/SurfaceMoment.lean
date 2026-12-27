module

public import ChristoffelMinkowski.MixedMinimum
public import ChristoffelMinkowski.Continuity
public import PaperLib.Geometry.Convex.SteinerPoint
public import PaperLib.Geometry.Convex.MixedVolume.SurfaceAreaMeasure

/-!
# Conditions (1.6) and (1.7)

The support of a segment detects mass in the corresponding open
hemisphere. Compactness of the sphere makes this estimate uniform.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski.Introduction

open Spherical

variable {n i : ℕ} {K L : ConvexBody (Ambient n)}
    {μ : Measure (Directions n)} [IsFiniteMeasure μ]

/-- The moment condition (1.6). -/
def Balanced (μ : Measure (Directions n)) : Prop :=
  (∫ u : Directions n, u.val ∂μ) = 0

/-- Condition (1.7). -/
def Hemispheres (μ : Measure (Directions n)) : Prop :=
  ∀ v : Directions n, 0 < μ {u : Directions n | 0 < ⟪u.val,v.val⟫}

def J (μ : Measure (Directions n)) (K : ConvexBody (Ambient n)) : ℝ :=
  ∫ u : Directions n, K.innerSupportFun u.val ∂μ

theorem sphere_integrable {E : Type*} [NormedAddCommGroup E]
    {f : Directions n → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem Balanced.linear (hm : Balanced μ) (x : Ambient n) :
    (∫ u : Directions n, ⟪x,u.val⟫ ∂μ) = 0 := by
  rw [integral_inner (sphere_integrable (μ := μ) continuous_subtypeVal) x,
    show (∫ u : Directions n, u.val ∂μ) = 0 from hm,inner_zero_right]

/-- Necessity in the classical Minkowski problem. If an open hemisphere
has zero mass, (1.6) concentrates the entire measure on its equator. -/
theorem necessary (hK : Full K) :
    Balanced (areaMeasure n K) ∧ Hemispheres (areaMeasure n K) := by
  have hm : Balanced (areaMeasure n K) := integral_coe_areaMeasure_eq_zero n K
  refine ⟨hm, fun v => pos_iff_ne_zero.mpr fun hv => ?_⟩
  let f : Directions n → ℝ := fun u => -⟪v.val,u.val⟫
  have hi : Integrable f (areaMeasure n K) :=
    sphere_integrable (continuous_const.inner continuous_subtypeVal).neg
  have hn : 0 ≤ᵐ[areaMeasure n K] f := by
    apply ae_iff.mpr
    simpa only [f,Pi.zero_apply,not_le,neg_lt_zero,real_inner_comm v.val] using hv
  have hz : f =ᵐ[areaMeasure n K] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    unfold f
    rw [integral_neg,hm.linear,neg_zero]
  have h := areaMeasure_inner_ne_zero_ne_zero_of_nonempty_interior (by omega) hK v
  apply h
  simpa only [f,Pi.zero_apply,Nat.add_sub_cancel,ne_eq,neg_eq_zero,real_inner_comm v.val] using ae_iff.mp hz

theorem support_continuous : Continuous
    (Convex.supportFunOnSphere (E := Ambient n)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro K L
  rw [NNReal.coe_one,one_mul]
  refine (ContinuousMap.dist_le dist_nonneg).mpr ?_
  intro u
  rw [Real.dist_eq,Convex.supportFunOnSphere_apply,Convex.supportFunOnSphere_apply]
  exact abs_innerSupportFun_sub_le_dist K L (norm_eq_of_mem_sphere u).le

theorem continuous_J (μ : Measure (Directions n)) [IsFiniteMeasure μ] :
    Continuous (J μ) := by
  change Continuous fun K : ConvexBody (Ambient n) => ∫ u : Directions n,
    K.innerSupportFun u.val ∂μ
  apply continuous_integral_compact μ
  have h : Continuous (fun z : ConvexBody (Ambient n) × Directions n =>
      Convex.supportFunOnSphere z.1 z.2) :=
    (support_continuous.comp continuous_fst).eval continuous_snd
  simpa only [Convex.supportFunOnSphere_apply, Function.uncurry_def] using h

theorem support_integrable (K : ConvexBody (Ambient n)) :
    Integrable (fun u : Directions n => K.innerSupportFun u.val) μ := by
  apply sphere_integrable
  simpa only [Convex.supportFunOnSphere_def] using (Convex.supportFunOnSphere K).continuous

theorem Balanced.J_vadd (hm : Balanced μ) (x : Ambient n) (K : ConvexBody (Ambient n)) :
    J μ (x +ᵥ K) = J μ K := by
  unfold J
  simp_rw [innerSupportFun_vadd]
  rw [integral_add (sphere_integrable (continuous_const.inner continuous_subtypeVal))
    (support_integrable K),hm.linear,zero_add]

omit [IsFiniteMeasure μ] in
theorem J_smul {a : ℝ} (ha : 0 ≤ a) (K : ConvexBody (Ambient n)) :
    J μ (a • K) = a * J μ K := by
  unfold J
  simp_rw [innerSupportFun_smul_eq_mul_of_nonneg ha]
  rw [integral_const_mul]

def segmentIntegral (μ : Measure (Directions n)) (v : Directions n) : ℝ :=
  ∫ u : Directions n, max 0 ⟪u.val,v.val⟫ ∂μ

theorem segment_positive (hh : Hemispheres μ) (v : Directions n) :
    0 < segmentIntegral μ v := by
  unfold segmentIntegral
  rw [integral_pos_iff_support_of_nonneg (μ := μ) (f := fun u : Directions n => max 0 ⟪u.val,v.val⟫)
    (fun _ => le_max_left _ _)
    (sphere_integrable (continuous_const.max (continuous_subtypeVal.inner continuous_const)))]
  exact (hh v).trans_le (measure_mono fun u hu =>
    (lt_of_lt_of_le hu (le_max_right _ _)).ne')

theorem segment_lower (hh : Hemispheres μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c ≤ segmentIntegral μ v := by
  have hc : Continuous (segmentIntegral μ) :=
    continuous_integral_compact μ (f := fun (v u : Directions n) => max 0 ⟪u.val,v.val⟫)
      (continuous_const.max ((continuous_subtypeVal.comp continuous_snd).inner
        (continuous_subtypeVal.comp continuous_fst)))
  have := directions_nonempty n
  obtain ⟨v, _, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨_,segment_positive hh v,fun u => isMinOn_iff.mp h u (mem_univ _)⟩

theorem J_lower {c : ℝ} (hc : ∀ v, c ≤ segmentIntegral μ v)
    (h₀ : (0 : Ambient n) ∈ K) {x : Ambient n} (hx : x ∈ K) : c * ‖x‖ ≤ J μ K := by
  obtain ⟨v,hv⟩ : ∃ v : Directions n, ‖x‖ • v.val = x := by
    by_cases hz : x = 0
    · exact ⟨(directions_nonempty n).some,by simp [hz]⟩
    have hn := norm_pos_iff.mpr hz
    refine ⟨⟨‖x‖⁻¹ • x,?_⟩,smul_inv_smul₀ hn.ne' _⟩
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left (hc v) (norm_nonneg _)).trans
  unfold J segmentIntegral
  rw [← integral_const_mul]
  have hi : Continuous (fun u : Directions n => ‖x‖ * max 0 ⟪u.val,v.val⟫) := by fun_prop
  refine integral_mono (sphere_integrable hi) (support_integrable K) fun u => ?_
  have h0 := inner_le_innerSupportFun u.val h₀
  rw [inner_zero_left] at h0
  rw [mul_max_of_nonneg _ _ (norm_nonneg _),mul_zero,real_inner_comm,
    ← real_inner_smul_left,hv]
  exact max_le h0 (inner_le_innerSupportFun u.val hx)

end ChristoffelMinkowski.Introduction
