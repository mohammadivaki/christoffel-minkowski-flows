module

public import ChristoffelMinkowski.ShortDensity

/-!
# Second derivatives along great circles

Only two derivatives at the initial direction enter the comparison.
In particular the form on tangent vectors is independent of the
choice of a twice continuously differentiable extension.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.LabelFlow
open Spherical Spherical.Newton Homotopy Short

variable {n : ℕ} {u : Directions n} {f g : Ambient n → ℝ} {a : ℝ}

theorem form_max (hf : ContDiffAt ℝ 2 f u.val) (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0)
    (hm : ∀ y : Directions n, a * f y.val ≤ a * f u.val) :
    a * Newton.form f u.val v.val v.val ≤ a * f u.val := by
  let c := fun t => (circle u v ho t).val
  let d := fun t => -Real.sin t • u.val + Real.cos t • v.val
  have hc : ∀ t, HasDerivAt c (d t) t := fun t =>
    ((Real.hasDerivAt_cos t).smul_const u.val).add ((Real.hasDerivAt_sin t).smul_const v.val)
  have hc₀ : c 0 = u.val := by simp [c,circle]
  have hd₀ : d 0 = v.val := by simp [d]
  have hd : HasDerivAt d (-u.val) 0 := by
    simpa [d] using! (((Real.hasDerivAt_sin 0).neg.smul_const u.val).add
      ((Real.hasDerivAt_cos 0).smul_const v.val))
  have hg : DifferentiableAt ℝ (fderiv ℝ f) (c 0) := by
    rw [hc₀]
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hh := ((hg.hasFDerivAt.comp_hasDerivAt 0 (hc 0)).clm_apply hd).const_mul (-a)
  have hn := WeakLimit.second_nonneg (f := fun t => -a * f (c t))
    (d := fun t => -a * fderiv ℝ f (c t) (d t))
    (fun t => by rw [hc₀,neg_mul,neg_mul,neg_le_neg_iff]; exact hm (circle u v ho t))
    (by
      have ht : Tendsto c (𝓝 0) (𝓝 u.val) := hc₀ ▸ (hc 0).continuousAt
      filter_upwards [ht.eventually (hf.eventually (by simp))] with t h
      exact ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc t)).const_mul _)
    hh
  simp only [Function.comp_apply,hc₀,hd₀,map_neg] at hn
  rw [Newton.form,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one]
  linarith

theorem unit_form_congr (hf : ContDiffAt ℝ 2 f u.val) (hg : ContDiffAt ℝ 2 g u.val)
    (he : ∀ v : Directions n, f v.val = g v.val)
    (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    Newton.form f u.val v.val v.val = Newton.form g u.val v.val v.val := by
  let h := fun x => f x + (-1) * g x
  have hh : ContDiffAt ℝ 2 h u.val := hf.add (contDiffAt_const.mul hg)
  have hz (x : Directions n) : h x.val = 0 := by simp [h,he]
  have hb (a : ℝ) := form_max (a := a) hh v ho (fun y => by rw [hz,hz])
  have ha := Short.form_affine hf hg (-1) v.val v.val ho ho
  change Newton.form h u.val v.val v.val = _ at ha
  have h₁ := hb 1
  have h₂ := hb (-1)
  rw [hz] at h₁ h₂
  linarith

theorem form_diag_congr (hf : ContDiffAt ℝ 2 f u.val) (hg : ContDiffAt ℝ 2 g u.val)
    (he : ∀ v : Directions n, f v.val = g v.val)
    {v : Ambient n} (ho : ⟪u.val,v⟫ = 0) :
    Newton.form f u.val v v = Newton.form g u.val v v := by
  by_cases hv : v = 0
  · simp [hv,Newton.form]
  let w : Directions n := ⟨‖v‖⁻¹ • v,by simp [norm_smul,hv]⟩
  have hw : ⟪u.val,w.val⟫ = 0 := by simp [w,real_inner_smul_right,ho]
  have he' : ‖v‖ • w.val = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  have hs (h : Ambient n → ℝ) : Newton.form h u.val v v =
      ‖v‖ ^ 2 * Newton.form h u.val w.val w.val := by
    conv_lhs => rw [← he']
    simp only [Newton.form,map_smul,smul_apply,smul_eq_mul,real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hs f,hs g,unit_form_congr hf hg he w hw]

theorem form_congr (hf : ContDiffAt ℝ 2 f u.val) (hg : ContDiffAt ℝ 2 g u.val)
    (he : ∀ v : Directions n, f v.val = g v.val)
    {a b : Ambient n} (ha : ⟪u.val,a⟫ = 0) (hb : ⟪u.val,b⟫ = 0) :
    Newton.form f u.val a b = Newton.form g u.val a b := by
  have hp (s : Ambient n → ℝ) (hs : ContDiffAt ℝ 2 s u.val) :
      Newton.form s u.val (a+b) (a+b) = Newton.form s u.val a a +
        2 * Newton.form s u.val a b + Newton.form s u.val b b := by
    simp only [Newton.form,map_add,add_apply,inner_add_left,inner_add_right,
      hs.isSymmSndFDerivAt (by simp) a b,real_inner_comm a b]
    ring
  have h := form_diag_congr hf hg he (v := a+b) (by rw [inner_add_right,ha,hb,add_zero])
  rw [hp f hf,hp g hg,form_diag_congr hf hg he ha,form_diag_congr hf hg he hb] at h
  linarith

end ChristoffelMinkowski.LabelFlow
