module

public import ChristoffelMinkowski.InitialHypersurfaceHeight

/-!
# The second derivatives of the support and of the heights

We compare a point moving on the hypersurface with a moving supporting
plane. The speed of the point may be rescaled by any real constant.
The resulting quadratic inequality implies positivity of the support
Hessian. Conversely, finite second derivatives of the support force
the height to have strictly negative second derivative in every
nonzero tangent direction.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation Homotopy

variable {n : ℕ} {X : C(Directions n, Ambient n)} {K : Set (Ambient n)}
    {u y w : Directions n}

namespace InitialHypersurface

variable {Y : ℝ → Ambient n} {v : Ambient n} {s : Directions n → ℝ}
    {r : ℝ} {ho : ⟪u.val,w.val⟫ = 0}

theorem mixed_height (hs : ContDiffAt ℝ ∞ Y 0) (hv : HasDerivAt Y v 0)
    (he : ⟪Y 0,u.val⟫ = s u) (hu : ∀ t, ∀ z : Directions n, ⟪Y t,z.val⟫ ≤ s z)
    (hr : HasRadius u w ho s r) (c : ℝ) :
    2 * c * ⟪v,w.val⟫ + c ^ 2 * deriv (deriv (fun t => ⟪Y t,u.val⟫)) 0 ≤ r := by
  let V := deriv Y
  let A := deriv V 0
  have hV : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Y (V t) t := by
    have hh : ContDiffAt ℝ 1 Y 0 := hs.of_le (by simp)
    exact (hh.eventually (by simp)).mono fun _ ht => (ht.differentiableAt one_ne_zero).hasDerivAt
  have hsV : ContDiffAt ℝ ∞ V 0 :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hA : HasDerivAt V A 0 := (hsV.differentiableAt (by simp)).hasDerivAt
  have ht : deriv (deriv (fun t => ⟪Y t,u.val⟫)) 0 = ⟪A,u.val⟫ := by
    have hh : deriv (fun t => ⟪Y t,u.val⟫) =ᶠ[𝓝 0] fun t => ⟪V t,u.val⟫ := by
      filter_upwards [hV] with t ht
      simpa using (ht.inner ℝ (hasDerivAt_const _ u.val)).deriv
    simpa using ((hA.inner ℝ (hasDerivAt_const _ u.val)).congr_of_eventuallyEq hh).deriv
  obtain ⟨d,hd,hdd⟩ := hr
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
  have hv₀ : V 0 = v := hv.deriv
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
    rw [hz,hz₀,mul_zero,he,sub_self]
    exact sub_nonneg.mpr (hu _ _)
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt
      (fun r => s (circle u w ho r) - ⟪Y (c*r), Z r⟫)
      (d t - (⟪Y (c*t), U t⟫ + ⟪c • V (c*t), Z t⟫)) t := by
    filter_upwards [hd,hct.eventually hV] with t hd' hV'
    exact hd'.sub ((hV'.scomp t (hc t)).inner ℝ (hZ t))
  have h := WeakLimit.second_nonneg hm hf
    (hdd.sub ((hY.inner ℝ hU).add (hY'.inner ℝ (hZ 0))))
  simp only [mul_zero,hv₀,hz₀,hu₀,real_inner_smul_left,inner_neg_right,he] at h
  rw [ht]
  linarith only [h]

theorem radius_pos (hs : ContDiffAt ℝ ∞ Y 0) (hv : HasDerivAt Y w.val 0)
    (he : ⟪Y 0,u.val⟫ = s u) (hu : ∀ t, ∀ z : Directions n, ⟪Y t,z.val⟫ ≤ s z)
    (hr : HasRadius u w ho s r) : 0 < r := by
  let a := deriv (deriv (fun t => ⟪Y t,u.val⟫)) 0
  apply lt_of_lt_of_le _ (mixed_height hs hv he hu hr (|a|+1)⁻¹)
  rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one]
  change 0 < 2 * (|a|+1)⁻¹ + ((|a|+1)⁻¹)^2 * a
  have ha : 0 < |a| + 1 := by positivity
  field_simp
  linarith [neg_le_abs a,abs_nonneg a]

theorem height_neg {q : Fin n → ℝ} (hs : ContDiffAt ℝ ∞ Y 0) (hv : HasDerivAt Y v 0)
    (hne : v ≠ 0) (he : ⟪Y 0,u.val⟫ = s u)
    (hu : ∀ t, ∀ z : Directions n, ⟪Y t,z.val⟫ ≤ s z) (hp : PrincipalRadii s u q) :
    deriv (deriv (fun t => ⟪Y t,u.val⟫)) 0 < 0 := by
  have hm : IsLocalMax (fun t => ⟪Y t,u.val⟫) 0 :=
    Eventually.of_forall fun t => (hu t u).trans_eq he.symm
  have ho : ⟪v,u.val⟫ = 0 := by
    simpa using hm.hasDerivAt_eq_zero (hv.inner ℝ (hasDerivAt_const 0 u.val))
  let w : Directions n := ⟨‖v‖⁻¹ • v, by simp [norm_smul,hne]⟩
  have hw : ⟪u.val,w.val⟫ = 0 := by
    change ⟪u.val, ‖v‖⁻¹ • v⟫ = 0
    rw [real_inner_smul_right,real_inner_comm,ho,mul_zero]
  have hn := norm_pos_iff.mpr hne
  have hpair : ⟪v,w.val⟫ = ‖v‖ := by
    simp [w,real_inner_smul_right,sq,hn.ne']
  obtain ⟨e,he'⟩ := hp.2
  let R := ∑ i, q i * ⟪e i,tangentVector u w hw⟫ ^ 2
  let c := (R + 1) / (2 * ‖v‖)
  have h := mixed_height hs hv he hu (he' w hw) c
  have hc : 2 * c * ⟪v,w.val⟫ = R + 1 := by
    rw [hpair,mul_assoc,mul_left_comm,div_mul_cancel₀ _ (mul_pos zero_lt_two hn).ne']
  rw [hc] at h
  by_contra! hbad
  have ha := mul_nonneg (sq_nonneg c) hbad
  change R + 1 + _ ≤ R at h
  linarith only [h,ha]

end InitialHypersurface

end ChristoffelMinkowski.Spherical
