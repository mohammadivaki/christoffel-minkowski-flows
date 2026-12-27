module

public import ChristoffelMinkowski.ZhangCompactDerivatives

/-!
# Compactness for the even C^{2,α} problem

A sequence with a fixed C^{2,α} bound has a subsequence converging
uniformly on the sphere through order two. The limit satisfies the
original Hölder bound, with exactly the same constant. This applies to
the homogeneous extensions used in the linearized prescription problem.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n : ℕ} {α C : ℝ}

/-- The Hölder estimate passes to a pointwise limit. -/
theorem Control.of_pointwise_limit {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → Directions n → E} {G : Directions n → E}
    (h : ∀ i, Control α C (F i))
    (ht : ∀ u, Tendsto (fun i => F i u) atTop (𝓝 (G u))) : Control α C G := by
  refine ⟨fun u => le_of_tendsto (ht u).norm
    (Eventually.of_forall fun i => (h i).bound u),fun u v => ?_⟩
  exact le_of_tendsto ((ht u).sub (ht v)).norm (Eventually.of_forall fun i => (h i).holder u v)

/-- Uniform convergence of the values, the gradient and the Hessian on
the unit sphere. The homogeneous limit is even and C² off the origin. -/
theorem bound_subseq_uniform (hα : 0 < α) {fs : ℕ → Ambient n → ℝ}
    (hb : ∀ i, Bound α C (fs i)) :
    ∃ (g : Ambient n → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ Bound α C g ∧
      TendstoUniformly (fun i (u : Directions n) => fs (σ i) u.val) (fun u => g u.val) atTop ∧
      TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fs (σ i)) u.val)
        (fun u => fderiv ℝ g u.val) atTop ∧
      TendstoUniformly (fun i (u : Directions n) => hessianMatrix (fs (σ i)) u.val)
        (fun u => hessianMatrix g u.val) atTop := by
  obtain ⟨σ,D,H,hσ,hD,hH⟩ := Compact.sphere_subseq hα hb
  have hf (i) := (hb (σ i)).toRegular
  have hv := Compact.uniform_value hf hD
  obtain ⟨hg,hd,hh⟩ := Compact.identify hf hD hH
  let g := Compact.value D
  have hd' : TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fs (σ i)) u.val)
      (fun u => fderiv ℝ g u.val) atTop := by
    have e : (fun u : Directions n => fderiv ℝ g u.val) = D := by
      funext u
      rw [hd u.val (dir_ne u),Compact.differential,Continuation.direction_unit]
    rwa [e]
  have hh' : TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fderiv ℝ (fs (σ i))) u.val)
      (fun u => fderiv ℝ (fderiv ℝ g) u.val) atTop := by
    have e : (fun u : Directions n => fderiv ℝ (fderiv ℝ g) u.val) = H := by
      funext u
      rw [hh u.val (dir_ne u),Compact.second,Continuation.direction_unit,
        norm_eq_of_mem_sphere,inv_one,one_smul]
    rwa [e]
  have hm : TendstoUniformly (fun i (u : Directions n) => hessianMatrix (fs (σ i)) u.val)
      (fun u => hessianMatrix g u.val) atTop := by
    simpa only [Function.comp_def,coordinates_hess] using
      (coordinates n).uniformContinuous.comp_tendstoUniformly hh'
  refine ⟨g,σ,hσ,⟨hg,?_,?_,?_⟩,hv,hd',hm⟩
  · intro u
    exact le_of_tendsto (hv.tendsto_at u).norm (Eventually.of_forall fun i => (hb (σ i)).value u)
  · intro u
    exact le_of_tendsto (hd'.tendsto_at u).norm
      (Eventually.of_forall fun i => (hb (σ i)).gradient u)
  · exact Control.of_pointwise_limit (fun i => (hb (σ i)).hessian) hm.tendsto_at

/-- The compactness statement needed for passing to the limit in the
linear equation at each direction. -/
theorem bound_subseq (hα : 0 < α) {fs : ℕ → Ambient n → ℝ}
    (hb : ∀ i, Bound α C (fs i)) :
    ∃ (g : Ambient n → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ Bound α C g ∧
      TendstoUniformly (fun i (u : Directions n) => fs (σ i) u.val) (fun u => g u.val) atTop ∧
      ∀ u : Directions n, Tendsto (fun i => (hessianMatrix (fs (σ i)) u.val))
        atTop (𝓝 (hessianMatrix g u.val)) := by
  obtain ⟨g,σ,hσ,hg,hv,_,hm⟩ := bound_subseq_uniform hα hb
  exact ⟨g,σ,hσ,hg,hv,hm.tendsto_at⟩

end ChristoffelMinkowski.Zhang
