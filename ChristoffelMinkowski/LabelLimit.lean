module

public import ChristoffelMinkowski.LabelLimitInverse
public import ChristoffelMinkowski.LabelLimitChords

/-!
# Smooth convergence of the moving normals

For the fixed-label formulation of Theorem 1.1 we follow the normals of
the particles. If the vector field in their equation decays exponentially
in every spatial derivative, the normal maps converge in all derivatives
to a diffeomorphism. The rate may depend on the order of the derivative.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation Decay

variable {n : ℕ} {N : ℝ → Directions n → Directions n} {V : ℝ → Ambient n → Ambient n}

theorem label_limit
    (hd : ∀ t > 0, ∃ e : Directions n ≃ₜ Directions n, (∀ y, e y = N t y) ∧ SmoothOnSphere e.symm)
    (hs : ∀ t > 0, ∀ u : Directions n, ContDiffAt ℝ ∞
      (fun p : ℝ × Ambient n => (N p.1 (directionOf p.2)).val) (t,u.val))
    (hv : ∀ t > 0, ∀ u : Directions n, ContDiffAt ℝ ∞ (V t) u.val)
    (hb : ∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      ∀ u : Directions n, ‖iteratedFDeriv ℝ j (V t) u.val‖ ≤ A * Real.exp (-c * t))
    (he : ∀ t > 0, ∀ y, HasDerivAt (fun s => (N s y).val) (V t (N t y).val) t) :
    ∃ ν : Directions n ≃ₜ Directions n, SmoothOnSphere ν ∧ SmoothOnSphere ν.symm ∧
      ∀ m : ℕ, TendstoUniformlyOn
        (fun t => iteratedFDeriv ℝ m (fun x => (N t (directionOf x)).val))
        (iteratedFDeriv ℝ m (fun x => (ν (directionOf x)).val)) atTop
        (sphere (0 : Ambient n) 1) := by
  obtain ⟨ν,hg,hν,hm⟩ := sphere_limit (orbit_on_sphere hs hv hb he)
  obtain ⟨s,hS,hch⟩ := limit_chords hv hb he hν
  obtain ⟨e,heq,hsm⟩ := hd s hS
  have hd' : ∀ t > 0, Function.Surjective (N t) := by
    intro t ht
    obtain ⟨g,hg',_⟩ := hd t ht
    rw [← funext hg']
    exact g.surjective
  obtain ⟨b,hb',hs',hi⟩ := homeo_limit hd' hsm hg hν (fun u v => by
    rw [heq,heq]
    exact hch u v)
  refine ⟨b,hs',hi,fun m => ?_⟩
  simp only [hb']
  exact (hm m).mono (tube_sphere n)

end ChristoffelMinkowski.LabelFlow
