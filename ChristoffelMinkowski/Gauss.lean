module

public import ChristoffelMinkowski.Main
public import ChristoffelMinkowski.SupportBounds
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Convergence in Gauss parametrization

A supporting point maximizes a linear function on the body. Differentiating
the supporting inequality along great circles determines the tangential
component of this point. Joint continuity of the spatial derivatives of the
support functions implies the corresponding property for the parametrizations.
-/

@[expose] public section
noncomputable section

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski

namespace WeakLimit.Support

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (B : Support V n)

/-- Orthogonal projection of the ambient gradient onto the tangent space at a unit vector. -/
def sphericalGradient (u : V) : V :=
  (toDual ℝ V).symm (fderiv ℝ B.s u) - (fderiv ℝ B.s u u) • u

/-- The inverse Gauss map on the unit sphere, extended to ambient directions. -/
def gauss (u : V) : V := B.s u • u + B.sphericalGradient u

theorem gauss_normal (u : Sphere V) : ⟪B.gauss u.val, u.val⟫ = B.s u.val := by
  simp [gauss, sphericalGradient, inner_add_left, inner_sub_left, real_inner_smul_left,
    toDual_symm_apply]

omit [FiniteDimensional ℝ V] in
/-- At every point of contact the derivative in a unit tangent direction v equals ⟪x,v⟫. -/
theorem derivative_at_contact {K : Set V}
    (hs : ChristoffelMinkowski.Support.IsSupport K (fun u => B.s u.val))
    {x : V} (hx : x ∈ K) (u : Sphere V) (he : ⟪x, u.val⟫ = B.s u.val)
    (v : Sphere V) (ho : ⟪u.val, v.val⟫ = 0) :
    fderiv ℝ B.s u.val v.val = ⟪x, v.val⟫ := by
  let c := fun t => (Homotopy.circle u v ho t).val
  have h0 : c 0 = u.val := by simp [c, Homotopy.circle]
  have hc : HasDerivAt c v.val 0 := by
    simpa [c, Homotopy.circle] using!
      (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
  have hm : IsLocalMin (fun t => B.s (c t) - ⟪x, c t⟫) 0 := by
    apply Eventually.of_forall
    intro t
    change B.s (c 0) - ⟪x, c 0⟫ ≤ _
    rw [h0, he, sub_self]
    exact sub_nonneg.mpr (hs.inner_le hx (Homotopy.circle u v ho t))
  have hd : DifferentiableAt ℝ B.s (c 0) := h0.symm ▸ (B.smooth u).differentiableAt (by simp)
  have h := hm.hasDerivAt_eq_zero ((hd.hasFDerivAt.comp_hasDerivAt 0 hc).sub
    ((hasDerivAt_const (0 : ℝ) x).inner ℝ hc))
  simpa [h0, sub_eq_zero] using h

/-- The support plane with exterior unit normal u meets the body only at the Gauss point. -/
theorem eq_gauss {K : Set V}
    (hs : ChristoffelMinkowski.Support.IsSupport K (fun u => B.s u.val))
    {x : V} (hx : x ∈ K) (u : Sphere V) (he : ⟪x, u.val⟫ = B.s u.val) :
    x = B.gauss u.val := by
  by_contra hn
  let d := x - B.gauss u.val
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let v : Sphere V := ⟨‖d‖⁻¹ • d, by simp [norm_smul, hd.ne']⟩
  have ho : ⟪u.val, v.val⟫ = 0 := by
    rw [real_inner_comm]
    change ⟪‖d‖⁻¹ • d, u.val⟫ = 0
    rw [real_inner_smul_left, show d = x - B.gauss u.val from rfl, inner_sub_left, he, gauss_normal, sub_self, mul_zero]
  have hv : ⟪d, v.val⟫ = 0 := by
    unfold d
    rw [inner_sub_left, gauss, inner_add_left, sphericalGradient, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, toDual_symm_apply, ho,
      B.derivative_at_contact hs hx u he v ho]
    ring
  change ⟪d, ‖d‖⁻¹ • d⟫ = 0 at hv
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hd.ne'] at hv
  exact hd.ne' hv

theorem gauss_mem {K : Set V}
    (hs : ChristoffelMinkowski.Support.IsSupport K (fun u => B.s u.val))
    (u : Sphere V) : B.gauss u.val ∈ K := by
  obtain ⟨x, hx, he⟩ := (hs u).1
  rwa [← B.eq_gauss hs hx u he]

end WeakLimit.Support

namespace Spherical

open WeakLimit

section Regularity

variable {E : Type*} [TopologicalSpace E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : Set (E × V)}
    {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

private structure Regular (T : Set (E × V)) (f : E → V → A) : Prop where
  smooth : ∀ p ∈ T, ContDiffAt ℝ ∞ (f p.1) p.2
  cont : ∀ m : ℕ, ContinuousOn (fun p => iteratedFDeriv ℝ m (f p.1) p.2) T

variable {f : E → V → A} {g : E → V → B}

private lemma Regular.der (hf : Regular T f) :
    Regular T (fun y => fderiv ℝ (f y)) := by
  refine ⟨fun p hp => (hf.smooth p hp).fderiv_right (by simp), fun m => ?_⟩
  have H := (continuousMultilinearCurryRightEquiv' ℝ m V A).continuous.comp_continuousOn
    (hf.cont (m+1))
  simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using H

private lemma Regular.val (hf : Regular T f) : ContinuousOn (fun p => f p.1 p.2) T := by
  have H := (continuousMultilinearCurryFin0 ℝ V A).continuous.comp_continuousOn (hf.cont 0)
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using H

private lemma Regular.bilin (hf : Regular T f) (hg : Regular T g) (L : A →L[ℝ] B →L[ℝ] C) :
    Regular T (fun y u => L (f y u) (g y u)) := by
  refine ⟨fun p hp => (L.contDiff.contDiffAt.comp _ (hf.smooth p hp)).clm_apply
    (hg.smooth p hp), fun m => ?_⟩
  induction m generalizing A B C with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ V C).symm.continuous.comp_continuousOn
      ((L.continuous.comp_continuousOn hf.val).clm_apply hg.val)
  | succ m ih =>
    have H := (ih hf hg.der (L.precompR V)).add (ih hf.der hg (L.precompL V))
    apply ((continuousMultilinearCurryRightEquiv' ℝ m V C).symm.continuous.comp_continuousOn H).congr
    intro p hp
    dsimp only
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, Function.comp_apply]
    congr 1
    have Hf := hf.smooth p hp
    have Hg := hg.smooth p hp
    have he : fderiv ℝ (fun u => L (f p.1 u) (g p.1 u)) =ᶠ[𝓝 p.2]
        fun u => L.precompR V (f p.1 u) (fderiv ℝ (g p.1) u) +
          L.precompL V (fderiv ℝ (f p.1) u) (g p.1 u) := by
      filter_upwards [(Hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
        (Hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with u h₁ h₂
      exact (L.hasFDerivAt_of_bilinear (h₁.differentiableAt (by simp)).hasFDerivAt
        (h₂.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [(he.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
    exact fun_iteratedFDeriv_add_apply
      (((L.precompR V).contDiff.contDiffAt.comp _ (Hf.of_le (by simp))).clm_apply
        (Hg.fderiv_right (by simp)))
      (((L.precompL V).contDiff.contDiffAt.comp _ (Hf.fderiv_right (by simp))).clm_apply
        (Hg.of_le (by simp)))

private lemma Regular.add {h : E → V → A} (hf : Regular T f) (hh : Regular T h) :
    Regular T (fun y u => f y u + h y u) := by
  refine ⟨fun p hp => (hf.smooth p hp).add (hh.smooth p hp), fun m => ?_⟩
  apply ((hf.cont m).add (hh.cont m)).congr
  exact fun p hp => fun_iteratedFDeriv_add_apply ((hf.smooth p hp).of_le (by simp))
    ((hh.smooth p hp).of_le (by simp))

private lemma Regular.fixed {h : V → A} (hh : ContDiff ℝ ∞ h) : Regular T (fun _ => h) :=
  ⟨fun _ _ => hh.contDiffAt, fun _ =>
    ((hh.continuous_iteratedFDeriv (by simp)).comp continuous_snd).continuousOn⟩

end Regularity

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ}

theorem CompactFlow.gauss_limit (F : CompactFlow E k φ)
    (hk : 0 < k) (hkn : k ≤ n) (hd : StrictData (area n) k φ)
    (hreg : ∀ m : ℕ, ContinuousOn
      (fun p : E × Ambient n => iteratedFDeriv ℝ m (F.B p.1).s p.2)
      (F.K ×ˢ Metric.sphere (0 : Ambient n) 1)) :
    ∃ y ∈ F.K, Tendsto F.z atTop (𝓝 y) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (F.B (F.z t)).gauss)
        (iteratedFDeriv ℝ m (F.B y).gauss) atTop (Metric.sphere (0 : Ambient n) 1)) ∧
      ∃ γ : ℝ, 0 < γ ∧
        Prescribed k (F.S y) (fun u => γ * φ u.val) ∧
        Prescribed k (fun u => γ ^ (-(1 : ℝ) / k) * F.S y u) (fun u => φ u.val) := by
  obtain ⟨y, hy, ht, _, hsol⟩ := F.smooth_limit hk hkn hd hreg
  refine ⟨y, hy, ht, ?_, hsol⟩
  let T := F.K ×ˢ Metric.sphere (0 : Ambient n) 1
  have hs : Regular T (fun w => (F.B w).s) :=
    ⟨fun p hp => (F.B p.1).smooth ⟨p.2, hp.2⟩, hreg⟩
  have hu : Regular T (fun _ u => u) := Regular.fixed contDiff_id
  let L : (Ambient n →L[ℝ] ℝ) →L[ℝ] Ambient n :=
    (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : Regular T (fun _ _ => L) := Regular.fixed contDiff_const
  have hg := hL.bilin hs.der (ContinuousLinearMap.apply ℝ (Ambient n) |>.flip)
  have hc := hs.der.bilin hu (ContinuousLinearMap.apply ℝ ℝ |>.flip)
  let M := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Ambient n →L[ℝ] Ambient n)
  have hx : Regular T (fun w u => (F.B w).gauss u) := by
    simp only [WeakLimit.Support.gauss, WeakLimit.Support.sphericalGradient, sub_eq_add_neg]
    exact (hs.bilin hu M).add (hg.add (hc.bilin hu (-M)))
  intro m
  have htk : Tendsto F.z atTop (𝓝[F.K] y) := tendsto_nhdsWithin_iff.mpr
    ⟨ht, (eventually_ge_atTop (0 : ℝ)).mono F.mem⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨U, hU, h⟩ := (isCompact_sphere (0 : Ambient n) 1).mem_uniformity_of_prod
    (f := fun w => iteratedFDeriv ℝ m (F.B w).gauss) (hx.cont m) hy (Metric.dist_mem_uniformity hε)
  filter_upwards [htk.eventually hU] with t htu
  intro w hw
  rw [dist_comm]
  exact h _ htu w hw

end Spherical
end ChristoffelMinkowski
