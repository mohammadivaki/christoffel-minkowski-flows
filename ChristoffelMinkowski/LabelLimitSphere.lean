module

public import ChristoffelMinkowski.LabelLimitSmooth
public import ChristoffelMinkowski.LabelFlowNewton
public import ChristoffelMinkowski.LabelFlowParameters

/-!
# The limit of the normal maps on the sphere

The constant extension along positive rays transports the equation to
a fixed compact annulus. Its limit on the open annulus is again constant
along these rays.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation
namespace Decay

variable {n : ℕ} {N : ℝ → Directions n → Directions n}
    {V : ℝ → Ambient n → Ambient n} {t : ℝ} {ν : Directions n → Directions n}

/-- Extension of the sphere map by constancy on rays. -/
def extend (ν : Directions n → Directions n) (x : Ambient n) :=
  (ν (directionOf x)).val

theorem on_direction (ν : Directions n → Directions n) (u : Directions n) :
    extend ν u.val = (ν u).val := by rw [extend,direction_unit]

theorem normalized (ν : Directions n → Directions n) (x : Ambient n) (hx : x ≠ 0) :
    extend ν (unit x) = extend ν x := by
  rw [on_direction ν ⟨_,unit_mem hx⟩]
  simp [extend,directionOf,hx]

theorem tube_subset (n : ℕ) : tube n ⊆ annulus n :=
  fun _ hx => ⟨hx.1.le,hx.2.le⟩

theorem orbit_on_sphere
    (hs : ∀ t > 0, ∀ u : Directions n, ContDiffAt ℝ ∞
      (fun p : ℝ × Ambient n => (N p.1 (directionOf p.2)).val) (t,u.val))
    (hv : ∀ t > 0, ∀ u : Directions n, ContDiffAt ℝ ∞ (V t) u.val)
    (hb : ∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      ∀ u : Directions n, ‖iteratedFDeriv ℝ j (V t) u.val‖ ≤ A * Real.exp (-c * t))
    (he : ∀ t > 0, ∀ y, HasDerivAt (fun s => (N s y).val) (V t (N t y).val) t) :
    Orbit (fun t => extend (N t)) V (annulus n) := by
  refine ⟨compact_annulus n,?_,fun t ht x _ => hv t ht (N t (directionOf x)),
    fun t ht _ _ => Eventually.of_forall fun z => he t ht (directionOf z),?_⟩
  · intro t ht x hx
    have hn := annulus_ne hx
    have h₂ := (unit_smooth hn).comp (f := @Prod.snd ℝ (Ambient n)) (t,x) contDiffAt_snd
    have hm : ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => (p.1,unit p.2)) (t,x) :=
      contDiffAt_fst.prodMk h₂
    apply ((hs t ht ⟨_,unit_mem hn⟩).comp (t,x) hm).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds hn)] with p hp
    exact (normalized (N p.1) p.2 hp).symm
  · intro j
    obtain ⟨c,A,hc,ha,hb'⟩ := hb j
    exact ⟨c,A,hc,ha,hb'.mono fun t ht x _ => ht (N t (directionOf x))⟩

theorem sphere_limit (h : Orbit (fun t => extend (N t)) V (annulus n)) :
    ∃ ν : Directions n → Directions n, ContDiffOn ℝ ∞ (extend ν) (tube n) ∧
      TendstoUniformlyOn (fun t => extend (N t)) (extend ν) atTop (tube n) ∧
      ∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (extend (N t)))
        (iteratedFDeriv ℝ m (extend ν)) atTop (tube n) := by
  obtain ⟨g,hg,h₀,hm⟩ := h.smooth_limit (tube_open n) (tube_subset n)
  have he (u : Directions n) : g u.val ∈ sphere (0:Ambient n) 1 :=
    isClosed_sphere.mem_of_tendsto (h₀.tendsto_at (tube_sphere _ u.prop))
      (Eventually.of_forall fun t => (N t (directionOf u.val)).prop)
  let ν := fun u : Directions n => (⟨g u.val,he u⟩ : Directions n)
  have hh : EqOn g (extend ν) (tube n) := by
    intro x hx
    apply tendsto_nhds_unique (h₀.tendsto_at hx)
    have ht := h₀.tendsto_at (tube_sphere _ (directionOf x).prop)
    simp only [on_direction] at ht
    exact ht
  refine ⟨ν,hg.congr hh.symm,h₀.congr_right hh,?_⟩
  intro m
  apply (hm m).congr_right
  intro x hx
  have he' : g =ᶠ[𝓝 x] extend ν :=
    eventually_of_mem ((tube_open n).mem_nhds hx) fun _ hz => hh hz
  exact (he'.iteratedFDeriv ℝ m).self_of_nhds

end Decay

end ChristoffelMinkowski.LabelFlow
