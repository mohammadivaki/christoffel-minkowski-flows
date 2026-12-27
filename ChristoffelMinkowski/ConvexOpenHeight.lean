module

public import ChristoffelMinkowski.ConvexOpenBasic

/-!
# Height along a great circle

The height and its first two derivatives depend continuously on
time, normal, base point, initial tangent and angle. For an oriented
critical point the first derivative vanishes at angle zero.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper.ConvexOpen
open Spherical Continuation Homotopy

variable {n : ℕ} {X : Motion n}

abbrev Parameters (n : ℕ) := ℝ × Ambient n × Ambient n × Ambient n

def parameters (s : Time) (y u v : Directions n) : Parameters n :=
  (s.val,y.val,u.val,v.val)

theorem smooth_deriv {g : Parameters n → ℝ → ℝ} {a : Parameters n} {b : ℝ}
    (h : ContDiffAt ℝ ∞ g.uncurry (a,b)) :
    ContDiffAt ℝ ∞ (fun z : Parameters n × ℝ => deriv (g z.1) z.2) (a,b) :=
  (Newton.smooth_spatial_fderiv h).clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem circle_ne {y v : Directions n} (ho : ⟪y.val,v.val⟫ = 0)
    {a : ℝ} (ha : a ∈ Ioc 0 Real.pi) : circle y v ho a ≠ y := by
  intro he
  have hc : Real.cos a < Real.cos 0 :=
    Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) (Ioc_subset_Icc_self ha) ha.1
  have hh := congrArg (fun z : Directions n => ⟪y.val,z.val⟫) he
  simp [circle,inner_add_right,real_inner_smul_right,ho] at hh
  exact hc.ne (hh.trans Real.cos_zero.symm)

/-- If the strict height comparison fails, the second derivative is
strictly negative on the entire intervening arc. Two applications of
the mean value theorem exclude this case. -/
theorem strict_drop {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h₀ : deriv f 0 = 0)
    {a : ℝ} (ha : 0 < a) (h : ∀ b ∈ Icc 0 a, f a < f 0 ∨ deriv (deriv f) b < 0) :
    f a < f 0 := by
  by_contra hn
  obtain ⟨b,hb,hb'⟩ := exists_deriv_eq_slope f ha hf.continuous.continuousOn
    (hf.differentiable (by simp)).differentiableOn
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (by simpa using hf)
  obtain ⟨d,hd₀,hd'⟩ := exists_deriv_eq_slope (deriv f) hb.1 hd.continuous.continuousOn
    (hd.differentiable (by simp)).differentiableOn
  have hneg := (h d ⟨hd₀.1.le,(hd₀.2.trans hb.2).le⟩).resolve_left hn
  rw [hd',h₀,sub_zero,sub_zero,hb',sub_zero] at hneg
  exact (not_lt.mpr (div_nonneg (div_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) ha.le)
    hb.1.le)) hneg

namespace Chart

variable (D : Chart X) {s : Time} {y u v : Directions n} {c : Ambient n}

def height (p : Parameters n) (a : ℝ) :=
  ⟪D.Z p.1 (Real.cos a • p.2.1 + Real.sin a • p.2.2.2),p.2.2.1⟫

theorem height_eq (s : Time) (y u v : Directions n) (ho : ⟪y.val,v.val⟫ = 0) :
    D.height (parameters s y u v) = fun a => ⟪X s (circle y v ho a),u.val⟫ := by
  funext a
  rw [← D.value]
  rfl

theorem height_zero (s : Time) (y u v : Directions n) :
    D.height (parameters s y u v) 0 = ⟪X s y,u.val⟫ := by
  simp [height,parameters,D.value]

theorem height_smooth (s : Time) (y u v : Directions n) (ho : ⟪y.val,v.val⟫ = 0) (a : ℝ) :
    ContDiffAt ℝ ∞ D.height.uncurry (parameters s y u v,a) := by
  let G := fun p : Parameters n × ℝ =>
    (p.1.1,Real.cos p.2 • p.1.2.1 + Real.sin p.2 • p.1.2.2.2)
  have hg : ContDiffAt ℝ ∞ G (parameters s y u v,a) := by unfold G; fun_prop
  have hz : ContDiffAt ℝ ∞ D.Z.uncurry (G (parameters s y u v,a)) :=
    D.smooth s (circle y v ho a)
  exact (hz.comp _ hg).inner ℝ
    (show ContDiffAt ℝ ∞ (fun p : Parameters n × ℝ => p.1.2.2.1)
      (parameters s y u v,a) by fun_prop)

theorem height_second (s : Time) (y u v : Directions n) (ho : ⟪y.val,v.val⟫ = 0) (a : ℝ) :
    ContinuousAt (fun p : Parameters n × ℝ => deriv (deriv (D.height p.1)) p.2)
      (parameters s y u v,a) :=
  (smooth_deriv (g := fun z => deriv (D.height z))
    (smooth_deriv (D.height_smooth s y u v ho a))).continuousAt

theorem height_critical (h : D.Critical s y u) (ho : ⟪y.val,v.val⟫ = 0) :
    deriv (D.height (parameters s y u v)) 0 = 0 := by
  let q := circle y v ho
  have hq : q 0 = y := Subtype.ext (by simp [q,circle])
  have he : HasFDerivAt (D.Z s.val) (D.differential s y) (q 0).val := by
    rw [hq]
    exact ((D.slice s y).differentiableAt (by simp)).hasFDerivAt
  have hv := (he.comp_hasDerivAt (f := fun a => (q a).val) 0
    (InitialHypersurface.circle_velocity y v ho)).inner ℝ (hasDerivAt_const _ u.val)
  exact hv.deriv.trans (by simp [h _ ho])

theorem height_drop (h : D.Critical s y u) (ho : ⟪y.val,v.val⟫ = 0)
    {a : ℝ} (ha : 0 < a)
    (hh : ∀ b ∈ Icc 0 a, D.height (parameters s y u v) a < ⟪X s y,u.val⟫ ∨
      deriv (deriv (D.height (parameters s y u v))) b < 0) :
    ⟪X s (circle y v ho a),u.val⟫ < ⟪X s y,u.val⟫ := by
  have hf : ContDiff ℝ ∞ (D.height (parameters s y u v)) := by
    rw [contDiff_iff_contDiffAt]
    intro b
    exact (D.height_smooth s y u v ho b).comp (f := fun r => (parameters s y u v,r))
      _ (contDiffAt_const.prodMk contDiffAt_id)
  have he := strict_drop hf (D.height_critical h ho) ha
    (by rw [D.height_zero]; exact hh)
  rwa [D.height_zero,D.height_eq s y u v ho] at he

end Chart

end ChristoffelMinkowski.Paper.ConvexOpen
