module

public import ChristoffelMinkowski.LabelComposition
public import ChristoffelMinkowski.LabelFlowParameters
public import ChristoffelMinkowski.StrictTheorem

/-!
# The limiting embedding in the initial parametrization

A smooth change of labels with smooth inverse preserves immersion.
The support function, the body and its principal radii are unchanged.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n}
    {X : C(Directions n, Ambient n)} {D : WeakLimit.Support (Ambient n) n}
    {ν : Directions n ≃ₜ Directions n}

theorem normal_labels (hν : SmoothOnSphere ν) (hi : SmoothOnSphere ν.symm) :
    LabelFlow.Labels (fun x => (ν (directionOf x)).val) ν := by
  let f := fun x => (ν (directionOf x)).val
  let g := fun x => (ν.symm (directionOf x)).val
  have hf (y : Directions n) : f y.val = (ν y).val := by simp only [f,direction_unit]
  refine ⟨hf,ν.bijective,fun y => hν.radial _ y.prop,fun y => ?_⟩
  have h₁ : DifferentiableAt ℝ f y.val := (hν.radial _ y.prop).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ g (f y.val) := by
    rw [hf]
    exact (hi.radial _ (ν y).prop).differentiableAt (by simp)
  have ht (v : Ambient n) (hv : v ∈ Tangent y) :
      fderiv ℝ g (f y.val) (fderiv ℝ f y.val v) = v := by
    obtain ⟨c,hc,hd⟩ := InitialSphere.tangent y v
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)
    have h : HasFDerivAt (g ∘ f) ((fderiv ℝ g (f y.val)).comp (fderiv ℝ f y.val)) (c 0).val := by
      rw [hc]
      exact h₂.hasFDerivAt.comp _ h₁.hasFDerivAt
    have hh := h.comp_hasDerivAt (f := fun t => (c t).val) 0 hd
    simp only [Function.comp_def,g,f,direction_unit,Homeomorph.symm_apply_apply] at hh
    rw [hf]
    exact hh.unique hd
  intro v hv w hw he
  exact (ht v hv).symm.trans ((congrArg (fderiv ℝ g (f y.val)) he).trans (ht w hw))

/-- The limit in the original labels. -/
def labeled (D : WeakLimit.Support (Ambient n) n) (ν : Directions n ≃ₜ Directions n) :
    C(Directions n, Ambient n) :=
  ⟨fun y => D.embedding (ν y),D.embedding.continuous.comp ν.continuous⟩

theorem SmoothSolution.labeled_embedding (hD : SmoothSolution k φ D)
    (hν : SmoothOnSphere ν) (hi : SmoothOnSphere ν.symm) :
    StrictInitial (labeled D ν) ∧ IsClosedEmbedding (labeled D ν) ∧
      Embedding.Outward (labeled D ν) ν ∧
      range (labeled D ν) = frontier (Approximation.body (fun u => D.s u.val)) ∧
      Prescribed k (Embedding.support (labeled D ν)) (fun u => φ u.val) := by
  have he (y) : labeled D ν y = 0 + D.embedding (ν y) := (zero_add _).symm
  have hm := (normal_labels hν hi).immersion hD.positive he
  obtain ⟨ho,hs⟩ := LabelFlow.translated_support hD.positive ν.bijective he
  have hs' : ⇑(Embedding.support (labeled D ν)) = fun u => D.s u.val := by
    funext u
    rw [hs,inner_zero_left,add_zero]
  have hinj : Function.Injective (labeled D ν) := hD.embedded.injective.comp ν.injective
  have hp : Prescribed k (Embedding.support (labeled D ν)) (fun u => φ u.val) := by
    rw [hs']
    exact prescribed_of_solution hD.positive hD.density
  refine ⟨⟨hinj,hm,fun y => ⟨ν y,ho y⟩,fun u => ?_⟩,
    (labeled D ν).continuous.isClosedEmbedding hinj,
    ⟨ho,fun u => ?_,fun y w h => immersed_tangent hm (ho y) w h⟩,?_,hp⟩
  · obtain ⟨r,hr,_⟩ := hp u
    exact ⟨r,hr⟩
  · rw [hs']
    exact add_pos (D.positive u) (D.positive (-u))
  · rw [← hD.boundary]
    exact ν.surjective.range_comp D.embedding

end ChristoffelMinkowski.Spherical
