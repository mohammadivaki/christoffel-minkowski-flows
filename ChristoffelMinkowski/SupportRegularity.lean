module

public import ChristoffelMinkowski.SmoothMaximum
public import ChristoffelMinkowski.SupportLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint smoothness of the support function

At a point of contact the second derivative of the height in a nonzero
tangent direction is strictly negative. To prove this we compare the height
of a curve on the hypersurface with the support along a great circle of
normals, allowing arbitrary relative speeds. The smooth maximum theorem
then applies to the extended embedding near each time and normal.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation
open Spherical Homotopy

variable {n k : ℕ} {u w : Directions n} {Y : ℝ → Ambient n} {v : Ambient n}
    {s : Directions n → ℝ} {a : ℝ → ℝ}

/-- If the height has zero second derivative, the acceleration is tangent
to the supporting plane. -/
private theorem flat_height (hs : ContDiffAt ℝ ∞ Y 0) (hv : HasDerivAt Y v 0)
    (ha : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun t => ⟪Y t, u.val⟫) (a r) r)
    (ha' : HasDerivAt a 0 0) :
    ∃ (V : ℝ → Ambient n) (A : Ambient n), V 0 = v ∧
      (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt Y (V r) r) ∧ HasDerivAt V A 0 ∧ ⟪A,u.val⟫ = 0 := by
  let V := fun t => fderiv ℝ Y t 1
  have hV : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Y (V t) t := by
    have hu : ContDiffAt ℝ 1 Y 0 := hs.of_le (by simp)
    filter_upwards [hu.eventually (by simp)] with r hr
    exact (hr.differentiableAt one_ne_zero).hasDerivAt
  have hd : ContDiffAt ℝ ∞ V 0 :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hdd := (hd.differentiableAt (by simp)).hasDerivAt
  refine ⟨V, _, hV.self_of_nhds.unique hv, hV, hdd, ?_⟩
  have hc : a =ᶠ[𝓝 0] fun r => ⟪V r,u.val⟫ := by
    filter_upwards [hV, ha] with r hr hr'
    simpa using hr'.unique (hr.inner ℝ (hasDerivAt_const _ u.val))
  simpa using ((hdd.inner ℝ (hasDerivAt_const _ u.val)).congr_of_eventuallyEq hc).unique ha'

/-- The second derivative test applied to the support minus the height
of Y(c t), along the great circle with initial velocity w. -/
private theorem compare_height {ho : ⟪u.val,w.val⟫ = 0} {r : ℝ}
    (hs : ContDiffAt ℝ ∞ Y 0) (hv : HasDerivAt Y v 0)
    (ha : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun t => ⟪Y t, u.val⟫) (a r) r)
    (ha' : HasDerivAt a 0 0) (he : ⟪Y 0,u.val⟫ = s u)
    (hu : ∀ t, ∀ z : Directions n, ⟪Y t,z.val⟫ ≤ s z)
    (hr : HasRadius u w ho s r) (c : ℝ) : 2 * c * ⟪v,w.val⟫ ≤ r := by
  obtain ⟨V, A, hv₀, hV, hA, ht⟩ := flat_height hs hv ha ha'
  obtain ⟨d, hd, hdd⟩ := hr
  let Z := fun t => (circle u w ho t).val
  let U := fun t => (-Real.sin t) • u.val + Real.cos t • w.val
  have hZ (t) : HasDerivAt Z (U t) t :=
    ((Real.hasDerivAt_cos t).smul_const u.val).add ((Real.hasDerivAt_sin t).smul_const w.val)
  have hU : HasDerivAt U (-u.val) 0 := by
    apply (((Real.hasDerivAt_sin 0).neg.smul_const u.val).add
      ((Real.hasDerivAt_cos 0).smul_const w.val)).congr_deriv
    simp
  have hz : circle u w ho 0 = u := Subtype.ext (by simp [circle])
  have hz₀ : Z 0 = u.val := congrArg Subtype.val hz
  have hu₀ : U 0 = w.val := by simp [U]
  have hc (t : ℝ) : HasDerivAt (fun t => c*t) c t := by
    simpa using (hasDerivAt_id' t).const_mul c
  have hct : Tendsto (fun t => c*t) (𝓝 0) (𝓝 0) := by
    simpa using (hc 0).continuousAt.tendsto
  have hY : HasDerivAt (fun t => Y (c*t)) (c • v) 0 :=
    hv.scomp_of_eq 0 (hc 0) (by simp)
  have hY' : HasDerivAt (fun t => c • V (c*t)) (c • c • A) 0 :=
    (hA.scomp_of_eq 0 (hc 0) (by simp)).const_smul c
  have hm (t : ℝ) : s (circle u w ho 0) - ⟪Y (c*0), Z 0⟫ ≤
      s (circle u w ho t) - ⟪Y (c*t), Z t⟫ := by
    rw [hz, hz₀, mul_zero, he, sub_self]
    exact sub_nonneg.mpr (hu _ _)
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt
      (fun r => s (circle u w ho r) - ⟪Y (c*r), Z r⟫)
      (d t - (⟪Y (c*t), U t⟫ + ⟪c • V (c*t), Z t⟫)) t := by
    filter_upwards [hd, hct.eventually hV] with t hd' hV'
    exact hd'.sub ((hV'.scomp t (hc t)).inner ℝ (hZ t))
  have h := WeakLimit.second_nonneg hm hf
    (hdd.sub ((hY.inner ℝ hU).add (hY'.inner ℝ (hZ 0))))
  simp only [mul_zero, hv₀, hz₀, hu₀, real_inner_smul_left, inner_neg_right, he, ht] at h
  linarith only [h]

private theorem zero_velocity {r : Fin n → ℝ}
    (hs : ContDiffAt ℝ ∞ Y 0) (hv : HasDerivAt Y v 0)
    (ha : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun t => ⟪Y t, u.val⟫) (a r) r)
    (ha' : HasDerivAt a 0 0) (he : ⟪Y 0,u.val⟫ = s u)
    (hu : ∀ t, ∀ z : Directions n, ⟪Y t,z.val⟫ ≤ s z)
    (hr : PrincipalRadii s u r) : v = 0 := by
  have hm : IsLocalMax (fun t => ⟪Y t,u.val⟫) 0 :=
    Eventually.of_forall fun t => (hu t u).trans_eq he.symm
  have ho : ⟪v,u.val⟫ = 0 := by
    simpa using hm.hasDerivAt_eq_zero (hv.inner ℝ (hasDerivAt_const 0 u.val))
  by_contra hn
  let w : Directions n := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hn]⟩
  have hw : ⟪u.val,w.val⟫ = 0 := by
    change ⟪u.val, ‖v‖⁻¹ • v⟫ = 0
    rw [real_inner_smul_right, real_inner_comm, ho, mul_zero]
  have hp := norm_pos_iff.mpr hn
  have hpair : ⟪v,w.val⟫ = ‖v‖ := by
    simp [w, real_inner_smul_right, sq, hp.ne']
  obtain ⟨e, he'⟩ := hr.2
  let R := ∑ i, r i * ⟪e i, tangentVector u w hw⟫ ^ 2
  have h := compare_height hs hv ha ha' he hu (he' w hw) ((R + 1) / (2 * ‖v‖))
  change _ ≤ R at h
  rw [hpair, mul_assoc, mul_left_comm, div_mul_cancel₀ _ (mul_pos zero_lt_two hp).ne'] at h
  linarith

variable {W : ℝ → Slice n} {φ : Ambient n → ℝ} {t : ℝ}
    {Z : ℝ → Ambient n → Ambient n}

variable {X : C(Directions n, Ambient n)} {p : Directions n → ℝ}

/-- Only the values of the extended position on the sphere enter
the nondegeneracy argument. We may differentiate the immersion given
by the solution at this time. -/
private theorem nondegenerate_height (hp : Prescribed k (Embedding.support X) p)
    (hm : Immersed X)
    (he : ∀ z : Directions n, Z t z.val = X z) {y : Directions n}
    (hy : ⟪X y,u.val⟫ = Embedding.support X u) :
    SmoothMaximum.Nondegenerate (fun z => ⟪Z t z,u.val⟫) y := by
  have : Nonempty (Directions n) := ⟨u⟩
  obtain ⟨B,hB⟩ := hm
  intro c hc hs d hd a ha ha'
  have ht : d ∈ Tangent y := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have hh := hd.norm_sq
    simp only [norm_eq_of_mem_sphere, one_pow] at hh
    simpa [hc] using hh.unique (hasDerivAt_const 0 (1 : ℝ))
  have hsB : ContDiffAt ℝ ∞ B (c 0).val := (hB _).2.1
  let Y := fun r => B (c r).val
  have hsY : ContDiffAt ℝ ∞ Y 0 := hsB.comp (f := fun r => (c r).val) 0 hs
  have hY (r) : Y r = X (c r) := (hB _).1
  have hv : HasDerivAt Y (fderiv ℝ B y.val d) 0 := by
    rw [← hc]
    exact (hsB.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  have haY : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun l => ⟪Y l,u.val⟫) (a r) r := by
    simpa only [he, hY] using ha
  have hyY : ⟪Y 0,u.val⟫ = Embedding.support X u := by rw [hY, hc, hy]
  have hu (r) (z : Directions n) : ⟪Y r,z.val⟫ ≤ Embedding.support X z := by
    rw [hY]
    exact (Embedding.support_max _ _).2 (mem_range_self _)
  obtain ⟨_,hr,_⟩ := hp u
  apply (hB y).2.2 ht (Submodule.zero_mem _)
  rw [map_zero]
  exact zero_velocity hsY hv haY ha' hyY hu hr

private theorem smooth_height_maximum (hp : Prescribed k (Embedding.support X) p)
    (hi : Function.Injective X) (hm : Immersed X)
    (he : ∀ y : Directions n, Z t y.val = X y)
    (hs : ∀ y : Directions n, ContDiffAt ℝ ∞ Z.uncurry (t,y.val))
    (u : Directions n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n =>
      sSup ((fun z : Directions n => ⟪Z p.1 z.val,p.2⟫) '' univ)) (t,u.val) := by
  have : Nonempty (Directions n) := ⟨u⟩
  obtain ⟨y,hy⟩ := (Embedding.support_max X u).1
  dsimp only at hy
  let f := fun (p : ℝ × Ambient n) z => ⟪Z p.1 z,p.2⟫
  apply SmoothMaximum.smooth (f := f) (y := y) _ _ (nondegenerate_height hp hm he hy)
  · intro z
    have hZ := (hs z).comp (f := fun q : (ℝ × Ambient n) × Ambient n => (q.1.1,q.2))
      ((t,u.val),z.val) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact hZ.inner ℝ (contDiffAt_snd.comp _ contDiffAt_fst)
  · intro z hz
    dsimp only [f]
    rw [he, he, hy]
    have hm (w) : X w ∈ Approximation.body (Embedding.support X) :=
      fun v => (Embedding.support_max _ v).2 (mem_range_self w)
    exact (hm z u).lt_of_ne fun h =>
      hz (hi (eq_of_supporting_plane hp (hm z) (hm y) u h hy))

private def maxHeight (Z : ℝ → Ambient n → Ambient n) (t : ℝ) (w : Ambient n) :=
  sSup ((fun z : Directions n => ⟪Z t z.val,w⟫) '' univ)

private theorem height_eq (he : ∀ y : Directions n, Z t y.val = X y) :
    rawExtend (fun u : Directions n => maxHeight Z t u.val) =
      extend (Embedding.support X) := by
  rw [← rawExtend_eq_extend]
  apply congrArg rawExtend
  funext u
  simp only [maxHeight, he]
  rfl

/-- The extension of the support of a fixed smooth immersion is smooth
when contact points are unique and the principal radii are positive. -/
theorem smooth_support (hp : Prescribed k (Embedding.support X) p)
    (hi : Function.Injective X) (hm : Immersed X) :
    Newton.Smooth (extend (Embedding.support X)) := by
  obtain ⟨B,hB⟩ := hm
  let Z : ℝ → Ambient n → Ambient n := fun _ => B
  have he (y : Directions n) : Z 0 y.val = X y := (hB y).1
  have hs (y : Directions n) : ContDiffAt ℝ ∞ Z.uncurry (0,y.val) :=
    (hB y).2.1.comp (f := Prod.snd) (0,y.val) contDiffAt_snd
  intro u
  have hh := rawExtend_smooth (f := maxHeight Z) (u := u)
    (smooth_height_maximum hp hi ⟨B,hB⟩ he hs u)
  rw [← height_eq he]
  exact hh.comp (f := fun z => ((0 : ℝ),z)) u.val (contDiffAt_const.prodMk contDiffAt_id)

/-- Smoothness is local in time. The ambient extensions of the embedding
at different times need not be chosen compatibly off the sphere. -/
theorem SolvesAt.smooth_support (hw : SolvesAt k φ W t) (u : Directions n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => extend (Embedding.support (W p.1).X) p.2)
      (t,u.val) := by
  obtain ⟨Z,he,hs⟩ := hw.spacetime
  have hh := rawExtend_smooth (f := maxHeight Z) (u := u)
    (smooth_height_maximum hw.density hw.injective hw.smooth he.self_of_nhds hs u)
  apply hh.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,u.val)).eventually he] with p hp
  exact congrFun (height_eq hp).symm p.2

/-- The extension is obtained by maximizing the heights of the extended
immersion and extending the result homogeneously. Its smoothness at the
initial time requires no equation at earlier times. -/
theorem SolvesOn.smooth_support {a b : ℝ} (hw : SolvesOn k φ W a b)
    {Z : ℝ → Ambient n → Ambient n}
    (he : ∀ t ∈ Ico a b, ∀ y : Directions n, Z t y.val = (W t).X y)
    (hs : ∀ t ∈ Ico a b, ∀ y : Directions n, ContDiffAt ℝ ∞ Z.uncurry (t,y.val)) :
    ∃ g : ℝ → Ambient n → ℝ, (∀ t ∈ Ico a b, g t = extend (Embedding.support (W t).X)) ∧
      ∀ t ∈ Ico a b, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (t, u.val) := by
  refine ⟨fun t => rawExtend (fun u : Directions n => maxHeight Z t u.val),
    fun t ht => height_eq (he t ht), fun t ht u => ?_⟩
  exact rawExtend_smooth (f := maxHeight Z) (u := u)
    (smooth_height_maximum (hw t ht).density (hw t ht).injective (hw t ht).smooth
      (he t ht) (hs t ht) u)

end ChristoffelMinkowski.Continuation

namespace ChristoffelMinkowski.Spherical
open Continuation

/-- Injectivity of the differential on the tangent space is independent
of the smooth extension off the sphere. -/
theorem tangent_immersion {n : ℕ} {X : C(Directions n, Ambient n)} (hx : Immersed X)
    {Z : Ambient n → Ambient n} (he : ∀ y : Directions n, Z y.val = X y)
    (y : Directions n) (hs : ContDiffAt ℝ ∞ Z y.val) :
    InjOn (fderiv ℝ Z y.val) (Tangent y : Set (Ambient n)) := by
  obtain ⟨B,hB⟩ := hx
  have h (v) (hv : v ∈ Tangent y) : fderiv ℝ Z y.val v = fderiv ℝ B y.val v := by
    obtain ⟨c,hc,_,hd⟩ := SmoothMaximum.curve y v
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)
    have hZ : ContDiffAt ℝ ∞ Z (c 0).val := by rwa [hc]
    have h₁ := (hZ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun r => (c r).val) 0 hd
    have h₂ := ((hB (c 0)).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun r => (c r).val) 0 hd
    rw [hc] at h₁ h₂
    exact h₁.unique (h₂.congr_of_eventuallyEq
      (Eventually.of_forall fun r => (he (c r)).trans (hB (c r)).1.symm))
  intro v hv w hw heq
  apply (hB y).2.2 hv hw
  rwa [← h v hv, ← h w hw]

end ChristoffelMinkowski.Spherical
