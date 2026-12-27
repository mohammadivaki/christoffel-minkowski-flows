module

public import ChristoffelMinkowski.SurfaceCompact
public import PaperLib.Geometry.Convex.DualCurvature.Aleksandrov
public import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea

/-!
# The first variation at a minimizer of E₀

Write Kₜ = [s_K + t g] for the Wulff body. Its support is at most
s_K + t g, with equality at t = 0. The minimizing property and
Alexandrov's variational lemma identify the surface area measure.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski.Introduction

open Spherical

variable {n i : ℕ} {K L : ConvexBody (Ambient n)}
    {μ : Measure (Directions n)} [IsFiniteMeasure μ]

variable {g : Directions n → ℝ} {t : ℝ}

theorem J_positive (h₀ : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hh : Hemispheres μ) : 0 < J μ K := by
  have hp (u : Directions n) : 0 < K.innerSupportFun u.val := by
    rw [← Convex.supportFun_eq_innerSupportFun]
    exact ((Convex.isOriginConvexBody_toConvexBody_iff K).mpr h₀).supportFun_pos
      (norm_ne_zero_iff.mp (by simp))
  unfold J
  apply (integral_pos_iff_support_of_nonneg (fun u => (hp u).le)
    (support_integrable K)).mpr
  exact (hh (directions_nonempty n).some).trans_le
    (measure_mono fun u _ => (hp u).ne')

def WulffVolume (K : ConvexBody (Ambient n)) (g : Directions n → ℝ) (t : ℝ) : ℝ :=
  volume.real (Convex.wulffPerturb (K : Set (Ambient n)) g t)

theorem wulffVolume_zero (hw : quermassintegralMixed 0 K = 1) (g : Directions n → ℝ) :
    WulffVolume K g 0 = 1 := by
  rw [WulffVolume,Convex.wulffPerturb_zero K.isCompact K.convex K.nonempty,← quermass_zero,hw]

theorem wulffVolume_derivative (h₀ : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hg : Continuous g) :
    HasDerivAt (WulffVolume K g) (∫ u, g u ∂areaMeasure n K) 0 := by
  have h := Convex.hasDerivAt_volumeReal_wulffShape K h₀ hg
  rw [Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K h₀,Nat.add_sub_cancel] at h
  have he : WulffVolume K g = fun t : ℝ =>
      volume.real (Convex.wulffShape (fun u => K.innerSupportFun u.val + t * g u)) := by
    funext t
    simp only [WulffVolume,Convex.wulffPerturb_def,Convex.supportFun_eq_innerSupportFun]
  rwa [he]

theorem wulff_support_le (hg : Continuous g)
    (ht : Convex.IsOriginConvexBody (Convex.wulffPerturb (K : Set (Ambient n)) g t)) :
    J μ ht.toConvexBody ≤ J μ K + t * ∫ u, g u ∂μ := by
  unfold J
  rw [← integral_const_mul,← integral_add (support_integrable K)
    ((sphere_integrable hg).const_mul t)]
  refine integral_mono (support_integrable _) ((support_integrable K).add
    ((sphere_integrable hg).const_mul t)) fun u => ?_
  obtain ⟨x,hx,he⟩ := ht.toConvexBody.exists_mem_inner_eq_innerSupportFun u.val
  have hb := Convex.mem_wulffPerturb_iff.mp (ht.mem_toConvexBody_iff.mp hx) u
  rw [he,Convex.supportFun_eq_innerSupportFun] at hb
  exact hb

theorem wulff_local_minimum (h₀ : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hw : quermassintegralMixed 0 K = 1) (h : IsMinOn (energy 0 μ) {L | Full L} K)
    (hg : Continuous g) :
    IsLocalMin (fun t : ℝ => (J μ K + t * ∫ u, g u ∂μ) -
      J μ K * WulffVolume K g t ^ (1 / ((n:ℝ)+1))) 0 := by
  have hK := (Convex.isOriginConvexBody_toConvexBody_iff K).mpr h₀
  filter_upwards [Convex.eventually_isOriginConvexBody_wulffPerturb hK hg] with t ht
  have hL : Full ht.toConvexBody := ⟨0,ht.zero_mem_interior⟩
  have e := isMinOn_iff.mp h ht.toConvexBody hL
  rw [energy_one μ hw,energy,Nat.sub_zero,Nat.cast_add,Nat.cast_one,le_div_iff₀
    (Real.rpow_pos_of_pos (quermassintegralMixed_pos_of_nonempty_interior 0 hL) _),
    quermass_zero] at e
  simp only [zero_mul,add_zero,wulffVolume_zero hw,Real.one_rpow,mul_one,sub_self]
  exact sub_nonneg.mpr (e.trans (wulff_support_le hg ht))

/-- The factor J(K)/(n+1) is fixed by the volume normalization. -/
theorem first_variation_minimum (h₀ : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hw : quermassintegralMixed 0 K = 1) (h : IsMinOn (energy 0 μ) {L | Full L} K)
    (hg : Continuous g) :
    (∫ u, g u ∂μ) = (J μ K / ((n:ℝ)+1)) * ∫ u, g u ∂areaMeasure n K := by
  have hd := (wulffVolume_derivative h₀ hg).rpow_const (p := 1 / ((n:ℝ)+1))
    (Or.inl (by rw [wulffVolume_zero hw]; exact one_ne_zero))
  have hl := (((hasDerivAt_id' (0:ℝ)).mul_const (∫ u, g u ∂μ)).const_add (J μ K)).sub
    (hd.const_mul (J μ K))
  have he := (wulff_local_minimum h₀ hw h hg).hasDerivAt_eq_zero hl
  rw [one_mul,wulffVolume_zero hw,Real.one_rpow,mul_one] at he
  rw [sub_eq_zero.mp he]
  ring

end ChristoffelMinkowski.Introduction
