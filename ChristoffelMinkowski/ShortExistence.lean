module

public import ChristoffelMinkowski.ShortSmoothOrbit
public import ChristoffelMinkowski.LabelFlowInitialBounds
public import ChristoffelMinkowski.LabelFlowBootstrap
public import ChristoffelMinkowski.LabelFlowSlab

/-!
# Short-time existence for the Christoffel–Minkowski flow

The scalar solution is smooth in space as a map into continuous paths.
Equation (1.4) recovers its time derivatives. We then pass from the
support function to the normal motion with the prescribed initial
parametrization. The time of existence is uniform for the initial
bounds in the continuation argument of Proposition 6.3.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime Continuation

variable {α : ℝ≥0} {T c C : ℝ} {n k : ℕ} {s f φ : Ambient n → ℝ}
    {D : Problem α k φ s f T c C}

namespace Evolution

variable (U : Evolution D)

theorem normalized_density (t : Icc (0:ℝ) T) :
    density k (U.normalized t) = density k (U.u t) :=
  funext fun x => LabelFlow.density_congr ((U.normalized_spatial t x).of_le (by simp))
    (U.spatial t x) (U.normalized_value t) k

theorem normalized_equation (t : ℝ) (ht : t ∈ Icc 0 T) (x : Directions n) :
    HasDerivWithinAt (fun r => U.normalized r x.val)
      (multiplier (area n) k (density k (U.normalized t)) (fun v => φ v.val) *
        φ x.val ^ (-(1:ℝ) / k) - density k (U.normalized t) x ^ (-(1:ℝ) / k)) (Icc 0 T) t := by
  simp_rw [U.normalized_value]
  rw [U.normalized_density ⟨t,ht⟩]
  exact U.equation x ⟨t,ht⟩

theorem normalized_smooth (t : ℝ) (ht : t ∈ Icc 0 T) (x : Directions n) :
    ContDiffWithinAt ℝ ∞ U.normalized.uncurry (Icc 0 T ×ˢ univ) (t,x.val) := by
  refine LabelFlow.temporal_bootstrap D.time U.smooth_path U.path_value
    (fun r _ => U.normalized_ray r) ?_ D.datum.smooth D.datum.positive U.normalized_equation
    t ht x
  intro r hr y
  rw [U.normalized_density ⟨r,hr⟩]
  exact U.density_pos y ⟨r,hr⟩

theorem closed {Z : Slice n} {z : Ambient n} (hi : LabelFlow.InitialData k Z c C z s f) :
    LabelFlow.ClosedSolution k φ Z T z U.normalized := by
  refine ⟨?_,fun t ht => U.normalized_smooth t ⟨ht.1,ht.2.le⟩,?_,?_,
    fun t ht => U.normalized_equation t ⟨ht.1,ht.2.le⟩⟩
  · intro x
    rw [U.normalized_value,U.initial,hi.value]
  · intro t ht x
    rw [U.normalized_value]
    exact (U.convex x ⟨t,ht.1,ht.2.le⟩).1
  · intro t ht x v hv
    let r : Icc (0:ℝ) T := ⟨t,ht.1,ht.2.le⟩
    have hh := LabelFlow.form_congr ((U.normalized_spatial r x).of_le (by simp))
      (U.spatial r x) (U.normalized_value t) hv hv
    exact (U.convex x r).2 v hv |>.trans_eq hh.symm

end Evolution

theorem scalar_short_time (hk : 0 < k) (hkn : k ≤ n)
    (hφ : WeakLimit.StrictData (area n) k φ) : LabelFlow.ClosedShortTime k φ := by
  intro δ d hδ hd K hK hp B
  obtain ⟨c,C,hc,hC,h⟩ := LabelFlow.initial_bounds hk hkn δ d hδ hd K hK hp B
  obtain ⟨T,hT,ht⟩ := uniform_time (α := 1/2) (by norm_num) (by norm_num) hk hkn hφ hc hC
  refine ⟨T,hT,fun Z hZ => ?_⟩
  obtain ⟨z,s,f,hi⟩ := h Z hZ
  obtain ⟨D⟩ := ht s f (data_of_initial hZ hi)
  obtain ⟨U⟩ := D.evolution
  exact ⟨z,U.normalized,U.closed hi⟩

/-- Uniform short-time existence for the embedding equation (1.4). -/
theorem short_time (hk : 0 < k) (hkn : k ≤ n)
    (hφ : WeakLimit.StrictData (area n) k φ) : Continuation.ShortTime k φ :=
  LabelFlow.of_closed hkn (scalar_short_time hk hkn hφ)

end ChristoffelMinkowski.Short

