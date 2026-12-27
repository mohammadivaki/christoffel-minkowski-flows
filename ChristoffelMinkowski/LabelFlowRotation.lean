module

public import ChristoffelMinkowski.LabelFlowCircle
public import ChristoffelMinkowski.ShortDensity

/-!
# Orthogonal changes of the normal direction

The state of a support function on the sphere depends only on its
restriction. Under an orthogonal change of variables, the endomorphism
of principal radii transforms by conjugation. We compute the density
in the transported frame.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.LabelFlow
open Spherical Spherical.Newton Homotopy Short

variable {n : ℕ} {u : Directions n} {f g : Ambient n → ℝ}

theorem projected_form (f : Ambient n → ℝ) (x v w : Ambient n) :
    ⟪v,(state f x).2.2 w⟫ = Newton.form f x (Newton.project x v) (Newton.project x w) := by
  have hp (z : Ambient n) : ⟪v,Newton.project x z⟫ = ⟪Newton.project x v,z⟫ := by
    rw [Newton.project,Newton.project,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm x v,mul_comm]
  rw [state,show (x,f x,shape x (jet f x)).2.2 = shape x (jet f x) from rfl,shape_jet,
    ambientR,hp,inner_add_right,raise_inner,real_inner_smul_right]
  rfl

theorem state_congr (hf : ContDiffAt ℝ 2 f u.val) (hg : ContDiffAt ℝ 2 g u.val)
    (he : ∀ v : Directions n, f v.val = g v.val) :
    state f u.val = state g u.val := by
  refine Prod.ext rfl (Prod.ext (he u) ?_)
  ext1 w
  apply ext_inner_left ℝ
  intro v
  rw [projected_form,projected_form]
  exact form_congr hf hg he (project_normal (norm_eq_of_mem_sphere u) _)
    (project_normal (norm_eq_of_mem_sphere u) _)

theorem density_congr (hf : ContDiffAt ℝ 2 f u.val) (hg : ContDiffAt ℝ 2 g u.val)
    (he : ∀ v : Directions n, f v.val = g v.val) (k : ℕ) :
    Newton.density k f u = Newton.density k g u := by
  rw [← polynomial_state,← polynomial_state,state_congr hf hg he]

variable (Q : Ambient n ≃ₗᵢ[ℝ] Ambient n)

theorem second_rotate (f : Ambient n → ℝ) (x v w : Ambient n) :
    fderiv ℝ (fderiv ℝ (f ∘ Q)) x v w = fderiv ℝ (fderiv ℝ f) (Q x) (Q v) (Q w) := by
  have hh := Q.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (x := x) (mem_univ _) 2
  rw [preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at hh
  have he := congrArg (fun L : Ambient n [×2]→L[ℝ] ℝ => L ![v,w]) hh
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply]
    using! he

theorem form_rotate (f : Ambient n → ℝ) (x v w : Ambient n) :
    Newton.form (f ∘ Q) x v w = Newton.form f (Q x) (Q v) (Q w) := by
  have hd : fderiv ℝ (f ∘ Q) x x = fderiv ℝ f (Q x) (Q x) := by
    change fderiv ℝ (f ∘ Q.toContinuousLinearEquiv) x x = _
    rw [ContinuousLinearEquiv.comp_right_fderiv]
    rfl
  rw [Newton.form,Newton.form,hd,second_rotate,Q.inner_map_map]
  rfl

theorem state_rotate (f : Ambient n → ℝ) (x : Ambient n) :
    state (f ∘ Q) x = (x,f (Q x),Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((state f (Q x)).2.2).comp Q.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext1 w
  apply ext_inner_left ℝ
  intro v
  have hp (v) : Q (Newton.project x v) = Newton.project (Q x) (Q v) := by
    rw [Newton.project,Newton.project,map_sub,map_smul,Q.inner_map_map]
  change ⟪v,(state (f ∘ Q) x).2.2 w⟫ = ⟪v,Q.symm ((state f (Q x)).2.2 (Q w))⟫
  rw [← Q.inner_map_map v (Q.symm _),Q.apply_symm_apply,projected_form,
    projected_form,form_rotate,hp,hp]

theorem density_rotate (k : ℕ) (f : Ambient n → ℝ) (u : Directions n) :
    Newton.density k (f ∘ Q) u =
      Newton.density k f ⟨Q u.val,by simp⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨a,ha,_⟩ := Newton.principal_form (s := fun _ => 1)
      (fun _ => contDiffAt_const) (principal_constant u zero_lt_one)
    let y : Directions n := ⟨Q u.val,by simp⟩
    have hy : Frame y.val (fun i => Q (a i)) := ha.map Q
    rw [ha.density_eq,hy.density_eq]
    simp only [form_rotate]
    rfl

end ChristoffelMinkowski.LabelFlow
