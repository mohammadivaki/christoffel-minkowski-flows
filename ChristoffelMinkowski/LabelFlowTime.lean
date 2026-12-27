module

public import ChristoffelMinkowski.LabelFlowJets
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time derivatives on the closed slab

We integrate the evolution equation and differentiate the integral in
space. This identifies the time derivative of each spatial derivative.
The resulting total derivative on the interior extends continuously
to both ends of the interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.LabelFlow

variable {E F G D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {T : ℝ} {U : Set E} {m : ℕ∞} {f : ℝ → E → F} {g : ℝ → E → G}

open MeasureTheory
namespace Mixed

variable {V : ℝ → E → F} {x : E} {t : ℝ}

theorem continuous_time (h : Mixed m T U f) (hx : x ∈ U) :
    ContinuousOn (fun r => f r x) (Icc 0 T) :=
  h.joint.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hr => ⟨hr,hx⟩)

theorem jet_time (h : Mixed m T U f) (hx : x ∈ U) (q : ℕ) :
    ContinuousOn (fun r => iteratedFDeriv ℝ q (f r) x) (Icc 0 T) :=
  (h.jets q).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hr => ⟨hr,hx⟩)

attribute [local instance] Measure.Subtype.measureSpace in
theorem integrated [CompleteSpace F] (h : Mixed m T U f) (hV : Mixed m T U V)
    (he : ∀ t ∈ Icc 0 T, ∀ x ∈ U, HasDerivWithinAt (fun r => f r x) (V t x) (Icc 0 T) t)
    (ht : t ∈ Icc 0 T) (hx : x ∈ U) (q : ℕ) :
    (∫ r in (0:ℝ)..t, iteratedFDeriv ℝ q (V r) x) =
      iteratedFDeriv ℝ q (f t) x - iteratedFDeriv ℝ q (f 0) x := by
  have hb : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have hn : (fun y => ∫ r : Icc (0:ℝ) t, V r y) =ᶠ[𝓝 x] f t - f 0 := by
    filter_upwards [h.domain.mem_nhds hx] with y hy
    rw [integral_subtype measurableSet_Icc (fun r => V r y),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((h.continuous_time hy).mono hb) ?_
      (((hV.continuous_time hy).mono hb).intervalIntegrable_of_Icc ht.1)
    intro r hr
    exact (he r (hb ⟨hr.1.le,hr.2.le⟩) y hy).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))
  have hs (r : Icc (0:ℝ) t) := hV.slices r (hb r.prop)
  have hc (j : ℕ) : ContinuousOn
      (fun p : Icc (0:ℝ) t × E => iteratedFDeriv ℝ j (V p.1) p.2) (univ ×ˢ U) :=
    (hV.jets j).continuousOn.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨hb p.1.prop,hp.2⟩)
  have : IsFiniteMeasure (volume : Measure (Icc (0:ℝ) t)) := by
    constructor
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top
  have hi := TauCeti.iteratedFDeriv_integral_of_continuous_jets
    (μ := volume) (f := fun r : Icc (0:ℝ) t => V r) h.domain hs hc q hx
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc,← hi,(hn.iteratedFDeriv ℝ q).self_of_nhds]
  exact iteratedFDeriv_sub_apply
    (((h.slices t ht).contDiffAt (h.domain.mem_nhds hx)).of_le (by simp))
    (((h.slices 0 h₀).contDiffAt (h.domain.mem_nhds hx)).of_le (by simp))

theorem time_jet [CompleteSpace F] (h : Mixed m T U f) (hV : Mixed m T U V)
    (he : ∀ t ∈ Icc 0 T, ∀ x ∈ U, HasDerivWithinAt (fun r => f r x) (V t x) (Icc 0 T) t)
    (ht : t ∈ Ioo 0 T) (hx : x ∈ U) (q : ℕ) :
    HasDerivAt (fun r => iteratedFDeriv ℝ q (f r) x) (iteratedFDeriv ℝ q (V t) x) t := by
  have hc := hV.jet_time hx q
  have hi : IntervalIntegrable (fun r => iteratedFDeriv ℝ q (V r) x) volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))
  apply (hd.add_const (iteratedFDeriv ℝ q (f 0) x)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  rw [h.integrated hV he hr hx q,sub_add_cancel]

/-- Continuous extension of the derivative from the open slab. The
spatial domain need only be open, since one can localize to a ball. -/
theorem derivative_on_slab {a : ℝ × E → F} {d : ℝ × E → ℝ × E →L[ℝ] F}
    (hT : 0 < T) (hU : IsOpen U) (ha : ContinuousOn a (Icc 0 T ×ˢ U))
    (hd : ContinuousOn d (Icc 0 T ×ˢ U))
    (hi : ∀ p ∈ Ioo 0 T ×ˢ U, HasFDerivAt a (d p) p)
    {p : ℝ × E} (hp : p ∈ Icc 0 T ×ˢ U) :
    HasFDerivWithinAt a (d p) (Icc 0 T ×ˢ U) p := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp.2)
  let W := Ioo 0 T ×ˢ ball p.2 r
  have hw : W ⊆ Ioo 0 T ×ˢ U := prod_mono Subset.rfl (ball_subset_closedBall.trans hb)
  have he : closure W = Icc 0 T ×ˢ closedBall p.2 r := by
    simp only [W,closure_prod_eq,closure_Ioo hT.ne,closure_ball p.2 hr.ne']
  have hu : closure W ⊆ Icc 0 T ×ˢ U := by
    rw [he]
    exact prod_mono Subset.rfl hb
  have hs : W ⊆ Icc 0 T ×ˢ U := subset_closure.trans hu
  have ht : Tendsto (fun q => fderiv ℝ a q) (𝓝[W] p) (𝓝 (d p)) := by
    apply ((hd p hp).mono hs).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hi q (hw hq)).fderiv.symm
  have h₀ := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (s := W) (fun q hq => (hi q (hw hq)).differentiableAt.differentiableWithinAt)
    ((convex_Ioo (0:ℝ) T).prod (convex_ball p.2 r)) (isOpen_Ioo.prod isOpen_ball)
    (fun q hq => (ha q (hu hq)).mono hs) ht
  apply h₀.mono_of_mem_nhdsWithin
  rw [he,mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Prod.snd ⁻¹' closedBall p.2 r,
    continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hr),
    fun _ hq => ⟨hq.2.1,hq.1⟩⟩

theorem joint_step {d : ℝ → E → E →L[ℝ] F} (hT : 0 < T) (hU : IsOpen U)
    (ha : ContinuousOn f.uncurry (Icc 0 T ×ˢ U))
    (hV : ContDiffOn ℝ m V.uncurry (Icc 0 T ×ˢ U))
    (hd : ContDiffOn ℝ m d.uncurry (Icc 0 T ×ˢ U))
    (ht : ∀ t ∈ Ioo 0 T, ∀ x ∈ U, HasDerivAt (fun r => f r x) (V t x) t)
    (hx : ∀ t ∈ Ioo 0 T, ∀ x ∈ U, HasFDerivAt (f t) (d t x) x) :
    ContDiffOn ℝ (m + 1 : ℕ∞) f.uncurry (Icc 0 T ×ˢ U) := by
  let A := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (V t x)
  let D := fun p : ℝ × E => (A p.1 p.2).coprod (d p.1 p.2)
  have hc : ContDiffOn ℝ m A.uncurry (Icc 0 T ×ˢ U) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ F).toContinuousLinearEquiv.contDiff.comp_contDiffOn hV
  have hj : ContDiffOn ℝ m D (Icc 0 T ×ˢ U) :=
    (hc.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ E))).add
      (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ E)))
  have hi (p : ℝ × E) (hp : p ∈ Ioo 0 T ×ˢ U) : HasFDerivAt f.uncurry (D p) p := by
    have hh := (isOpen_Ioo.prod hU).mem_nhds hp
    have hu : Icc 0 T ×ˢ U ∈ 𝓝 p := mem_of_superset hh (prod_mono Ioo_subset_Icc_self Subset.rfl)
    exact (hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := A) (f₂ := d)
      (eventually_of_mem hh (fun q hq => (ht q.1 hq.1 q.2 hq.2).hasFDerivAt))
      (eventually_of_mem hh (fun q hq => hx q.1 hq.1 q.2 hq.2))
      (hc.continuousOn.continuousAt hu) (hd.continuousOn.continuousAt hu)).hasFDerivAt
  have hD (p) (hp : p ∈ Icc 0 T ×ˢ U) := derivative_on_slab hT hU ha hj.continuousOn hi hp
  have hu := UniqueDiffOn.prod (uniqueDiffOn_Icc hT) (hU.uniqueDiffOn (𝕜 := ℝ))
  rw [WithTop.coe_add,WithTop.coe_one,contDiffOn_succ_iff_fderivWithin hu]
  exact ⟨fun p hp => (hD p hp).differentiableWithinAt,by simp,
    hj.congr fun p hp => (hD p hp).fderivWithin (hu p hp)⟩

theorem step [CompleteSpace F] (hT : 0 < T) (h : Mixed m T U f) (hV : Mixed m T U V)
    (he : ∀ t ∈ Icc 0 T, ∀ x ∈ U, HasDerivWithinAt (fun r => f r x) (V t x) (Icc 0 T) t) :
    Mixed (m + 1) T U f := by
  refine ⟨h.domain,h.slices,?_⟩
  intro q
  let L : (E [×q + 1]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E [×q]→L[ℝ] F) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => E) F)
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiff ℝ m L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [×q + 1]→L[ℝ] F)
      (F := E →L[ℝ] E [×q]→L[ℝ] F) L
  refine joint_step (f := fun t => iteratedFDeriv ℝ q (f t))
    (V := fun t => iteratedFDeriv ℝ q (V t))
    (d := fun t x => L (iteratedFDeriv ℝ (q + 1) (f t) x)) hT h.domain
    (h.jets q).continuousOn (hV.jets q) (hL.comp_contDiffOn (h.jets (q + 1)))
    (fun _ ht _ hx => h.time_jet hV he ht hx q) ?_
  intro t ht x hx
  exact ((h.slices t ⟨ht.1.le,ht.2.le⟩).contDiffAt (h.domain.mem_nhds hx))
    |>.differentiableAt_iteratedFDeriv (by simp) |>.hasFDerivAt

end Mixed

end ChristoffelMinkowski.LabelFlow

