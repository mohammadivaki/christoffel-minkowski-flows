module

public import ChristoffelMinkowski.LocalMaximumSphere
public import ChristoffelMinkowski.LowerSpeed

/-!
# Both inequalities of (6.5)

The negative exponential weight is at most one on the chart.
The reciprocal weight is at most exp (γ ℓ). We use the same
coordinate system in both integrals and in both suprema.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open Spherical LowerSpeed Continuation Continuation.Radial

variable {n : ℕ} {l L U B p q C R γ s t a b α β ℓ : ℝ}
    {V : ℝ → Directions n → ℝ}

/-- The interval Iα on page 2389 for a chart starting at s of duration ℓ. -/
def lateInterval (s ℓ α : ℝ) : Set ℝ := Ico (s+(1-α)*ℓ) (s+ℓ)

/-- The supremum over the time interval and all spherical directions. -/
def peak (I : Set ℝ) (V : ℝ → Directions n → ℝ) : ℝ :=
  sSup (V.uncurry '' (I ×ˢ univ))

theorem lateInterval.subset (hℓ : 0 < ℓ) (hβ : β ≤ 1) :
    lateInterval s ℓ β ⊆ Ico s (s+ℓ) :=
  Ico_subset_Ico_left (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hβ) hℓ.le))

theorem lateInterval.nonempty (s : ℝ) (hℓ : 0 < ℓ) (hα : 0 < α) :
    (lateInterval s ℓ α).Nonempty :=
  nonempty_Ico.mpr (by linarith [mul_pos hα hℓ])

private theorem integrable_power (hp : 0 < p)
    (hc : ContinuousOn V.uncurry (Ico a b ×ˢ univ))
    (hu : ∀ t ∈ Ico a b, ∀ u, V t u ∈ Icc 0 U) :
    IntegrableOn (fun z : ℝ × Directions n => V z.1 z.2 ^ p)
      (Ico a b ×ˢ univ) (volume.prod (area n)) := by
  let μ := (volume : Measure ℝ).prod (area n)
  have hK : IsCompact (Icc a b ×ˢ (univ : Set (Directions n))) :=
    isCompact_Icc.prod isCompact_univ
  have hm : μ (Ico a b ×ˢ univ) < ⊤ :=
    (measure_mono (Set.prod_mono Ico_subset_Icc_self Subset.rfl)).trans_lt hK.measure_lt_top
  have hi : IntegrableOn (fun _ => U ^ p) (Ico a b ×ˢ univ) μ := integrableOn_const hm.ne
  have hc' := hc.rpow_const (p := p) (fun _ _ => Or.inr hp.le)
  refine Integrable.mono' hi (hc'.aestronglyMeasurable
    (measurableSet_Ico.prod MeasurableSet.univ)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod MeasurableSet.univ)] with z hz
  obtain ⟨hl,hh⟩ := hu _ hz.1 z.2
  change |V z.1 z.2 ^ p| ≤ U ^ p
  rw [abs_of_nonneg (Real.rpow_nonneg hl _)]
  exact Real.rpow_le_rpow hl hh hp.le

private theorem weighted_bound (hγ : 0 ≤ γ) (ht : s ≤ t) (u : Directions n) (hv : 0 ≤ V t u) :
    weighted (-γ) s V t u ∈ Icc 0 (V t u) := by
  refine ⟨mul_nonneg (Real.exp_pos _).le hv,mul_le_of_le_one_left hv ?_⟩
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ)
    (sub_nonneg.mpr ht))

/-- The subsolution estimate, with the exponent and both intervals
chosen independently of the weak Harnack exponent. -/
theorem Harnack.windows (H : Harnack (n+1) l L B q C R) (hL : 0 < L)
    (hp : 0 < p) (hℓ : 0 < ℓ) (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1)
    (hγ : 0 ≤ γ) :
    ∃ M > 0, ∀ {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ} {s U : ℝ},
      (∀ t ∈ Ico s (s+ℓ), Angular t t w (weighted (-γ) s V)) →
      Subsolution (tube n ×ˢ Ioo s (s+ℓ)) l L B w →
      ContinuousOn V.uncurry (Ico s (s+ℓ) ×ˢ univ) →
      (∀ t ∈ Ico s (s+ℓ), ∀ u, V t u ∈ Icc 0 U) →
      peak (lateInterval s ℓ α) V ≤
          Real.exp (γ*ℓ) * peak (lateInterval s ℓ α) (weighted (-γ) s V) ∧
        Real.exp (γ*ℓ) * peak (lateInterval s ℓ α) (weighted (-γ) s V) ≤
          M * lp (area n) p (lateInterval s ℓ β) V := by
  let g := (β-α) * ℓ
  have hg : 0 < g := mul_pos (sub_pos.mpr hαβ) hℓ
  obtain ⟨K,hK,hm⟩ := H.maximum_lp hL hp hg
  refine ⟨Real.exp (γ*ℓ) * K,mul_pos (Real.exp_pos _) hK,?_⟩
  intro w V s U hw hs hc hu
  let a := s + (1-β)*ℓ
  let T := s + ℓ
  let W := weighted (-γ) s V
  have ha : s ≤ a := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hβ) hℓ.le)
  have hi : Ico a T ⊆ Ico s (s+ℓ) := Ico_subset_Ico_left ha
  have hj : lateInterval s ℓ α ⊆ Ico s (s+ℓ) := lateInterval.subset hℓ (hαβ.le.trans hβ)
  have hb (t) (ht : t ∈ Ico s (s+ℓ)) (u) : W t u ∈ Icc 0 (V t u) :=
    weighted_bound hγ ht.1 u (hu t ht u).1
  have he : Continuous (fun z : ℝ × Directions n => Real.exp (-γ * (z.1-s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
  have hc' : ContinuousOn W.uncurry (Ico s (s+ℓ) ×ˢ univ) := he.continuousOn.mul hc
  have hV := integrable_power hp (hc.mono (prod_mono hi Subset.rfl))
    (fun t ht => hu t (hi ht))
  have hW := integrable_power (U := U) hp (hc'.mono (prod_mono hi Subset.rfl))
    (fun t ht u => ⟨(hb t (hi ht) u).1,(hb t (hi ht) u).2.trans (hu t (hi ht) u).2⟩)
  have hmono : sphereMoment a T p W ^ (1 / p) ≤ lp (area n) p (lateInterval s ℓ β) V := by
    refine Real.rpow_le_rpow ?_ ?_ (one_div_pos.mpr hp).le
    · apply setIntegral_nonneg (measurableSet_Ico.prod MeasurableSet.univ)
      exact fun z hz => Real.rpow_nonneg (hb _ (hi hz.1) _).1 _
    · apply setIntegral_mono_on hW hV (measurableSet_Ico.prod MeasurableSet.univ)
      intro z hz
      have h := hb _ (hi hz.1) z.2
      exact Real.rpow_le_rpow h.1 h.2 hp.le
  have heq : lateInterval s ℓ α = Ico (a+g) T := by
    unfold lateInterval a g T
    congr 1
    ring
  have hpoint : ∀ t ∈ lateInterval s ℓ α, ∀ u,
      W t u ≤ K * lp (area n) p (lateInterval s ℓ β) V := by
    rw [heq]
    intro t ht u
    exact (hm (fun r hr => hw r (hi hr)) (hs.mono (prod_mono Subset.rfl
      (Ioo_subset_Ioo ha le_rfl))) hW t ht u).trans (mul_le_mul_of_nonneg_left hmono hK.le)
  have : Nonempty (Directions n) := directions_nonempty n
  have hI : (lateInterval s ℓ α ×ˢ (univ : Set (Directions n))).Nonempty :=
    (lateInterval.nonempty s hℓ hα).prod univ_nonempty
  have hsup : peak (lateInterval s ℓ α) W ≤ K * lp (area n) p (lateInterval s ℓ β) V := by
    apply csSup_le (hI.image W.uncurry)
    rintro _ ⟨⟨t,u⟩,ht,rfl⟩
    exact hpoint t ht.1 u
  refine ⟨?_,by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsup (Real.exp_pos _).le⟩
  have hbd : BddAbove (W.uncurry '' (lateInterval s ℓ α ×ˢ univ)) := by
    refine ⟨U,?_⟩
    rintro _ ⟨⟨t,u⟩,ht,rfl⟩
    exact (hb t (hj ht.1) u).2.trans (hu t (hj ht.1) u).2
  apply csSup_le (hI.image V.uncurry)
  rintro _ ⟨⟨t,u⟩,ht,rfl⟩
  have ht' := hj ht.1
  have hwu : W t u ≤ peak (lateInterval s ℓ α) W :=
    le_csSup hbd (mem_image_of_mem W.uncurry ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hwu (Real.exp_pos _).le)
  change V t u ≤ Real.exp (γ*ℓ) * (Real.exp (-γ*(t-s)) * V t u)
  rw [← mul_assoc,← Real.exp_add]
  apply le_mul_of_one_le_left (hu t ht' u).1
  apply Real.one_le_exp
  rw [neg_mul,← sub_eq_add_neg,← mul_sub]
  exact mul_nonneg hγ (by linarith [ht'.2])

end ChristoffelMinkowski.Parabolic
