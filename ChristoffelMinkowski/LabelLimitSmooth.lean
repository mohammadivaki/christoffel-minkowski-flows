module

public import ChristoffelMinkowski.LabelLimitEstimates
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Smooth limits of the time dependent maps

Uniform convergence of consecutive spatial derivatives identifies
the derivative of each limit with the next limit. Thus all the limits
are the derivatives of a single smooth function.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow

namespace Decay

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : ℝ → E → F} {V : ℝ → F → F}
    {K U : Set E} {t : ℝ} {x : E}

theorem Orbit.jet_limit_derivative (h : Orbit X V K) (hU : IsOpen U) (hu : U ⊆ K)
    (hx : x ∈ U) (m : ℕ) {b : E → E [×m]→L[ℝ] F} {c : E → E [×m + 1]→L[ℝ] F}
    (hb : TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (X t)) b atTop U)
    (hc : TendstoUniformlyOn (fun t => iteratedFDeriv ℝ (m + 1) (X t)) c atTop U) :
    HasFDerivAt b (c x).curryLeft x := by
  let L : (E [×m + 1]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E [×m]→L[ℝ] F) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F)
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  have hc' := L.uniformContinuous.comp_tendstoUniformlyOn hc
  have hd := tendstoLocallyUniformlyOn_iff_filter.mp hc'.tendstoLocallyUniformlyOn x hx
  rw [hU.nhdsWithin_eq hx] at hd
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun t => iteratedFDeriv ℝ m (X t))
    hd ?_ (eventually_of_mem (hU.mem_nhds hx) fun z hz => hb.tendsto_at hz)
  have he : Ioi (0:ℝ) ×ˢ U ∈ (atTop : Filter ℝ) ×ˢ 𝓝 x :=
    prod_mem_prod (eventually_gt_atTop 0) (hU.mem_nhds hx)
  filter_upwards [he] with p hp
  exact ((h.spatial hp.1 (hu hp.2)).differentiableAt_iteratedFDeriv (by simp)).hasFDerivAt

theorem Orbit.smooth_limit [CompleteSpace F] (h : Orbit X V K)
    (hU : IsOpen U) (hu : U ⊆ K) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ TendstoUniformlyOn X g atTop U ∧
      ∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (X t))
        (iteratedFDeriv ℝ m g) atTop U := by
  choose p hp using fun m => uniform_limit ((h.control m).2.mono hu)
  let g := fun x => (p 0 x).curry0
  have hd (m) (x) (hx : x ∈ U) :=
    h.jet_limit_derivative hU hu hx m (hp m) (hp (m+1))
  have hs : HasFTaylorSeriesUpToOn ∞ g (fun x m => p m x) U := by
    refine ⟨fun _ _ => rfl,fun m _ x hx => (hd m x hx).hasFDerivWithinAt,?_⟩
    exact fun m _ x hx => (hd m x hx).continuousAt.continuousWithinAt
  refine ⟨g,hs.contDiffOn,?_,?_⟩
  · exact (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
      |>.uniformContinuous.comp_tendstoUniformlyOn (hp 0)
  · intro m
    apply (hp m).congr_right
    intro x hx
    exact (hs.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hU.uniqueDiffOn hx).trans
      (iteratedFDerivWithin_of_isOpen m hU hx)

end Decay

end ChristoffelMinkowski.LabelFlow

