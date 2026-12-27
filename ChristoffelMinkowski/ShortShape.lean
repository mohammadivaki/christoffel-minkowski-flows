module

public import ChristoffelMinkowski.ShortJets
public import ChristoffelMinkowski.NewtonDensity
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The support function and its matrix of radii

At a unit vector x we store the value of the support function and the
operator on the ambient space that agrees with the matrix of radii on
the tangent space and vanishes on the radial line.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton

variable {n : ℕ}

abbrev Endomorphism (n : ℕ) := Ambient n →L[ℝ] Ambient n
abbrev State (n : ℕ) := Ambient n × ℝ × Endomorphism n

def projection (x : Ambient n) : Endomorphism n :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ x).smulRight x

theorem projection_apply (x v : Ambient n) : projection x v = Newton.project x v := rfl

def raiseL (n : ℕ) : Dual n →L[ℝ] Ambient n :=
  ∑ i, (ContinuousLinearMap.apply ℝ ℝ (axes n i)).smulRight (axes n i)

theorem raiseL_apply (L : Dual n) : raiseL n L = Newton.raise L := by
  simp only [raiseL,sum_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.apply_apply,
    Newton.raise]

def shape (x : Ambient n) (d : Derivatives n) : Endomorphism n :=
  (projection x).comp ((((raiseL n).comp d.2.2) +
      (d.1 - d.2.1 x) • ContinuousLinearMap.id ℝ _).comp (projection x))

theorem shape_apply (x : Ambient n) (d : Derivatives n) (v : Ambient n) :
    shape x d v = Newton.project x (Newton.raise (d.2.2 (Newton.project x v)) +
      (d.1 - d.2.1 x) • Newton.project x v) := by
  simp only [shape,ContinuousLinearMap.comp_apply,projection_apply,add_apply,
    raiseL_apply,smul_apply,ContinuousLinearMap.id_apply]

theorem shape_jet (s : Ambient n → ℝ) (x v : Ambient n) :
    shape x (jet s x) v = ambientR s x v := shape_apply _ _ _

set_option synthInstance.maxSize 512

local instance derivativesGroup : NormedAddCommGroup (Derivatives n) := inferInstance
local instance derivativesSpace : NormedSpace ℝ (Derivatives n) := inferInstance

local instance bilinearGroup : NormedAddCommGroup (Bilinear n) := inferInstance
local instance bilinearSpace : NormedSpace ℝ (Bilinear n) := inferInstance
local instance dualGroup : NormedAddCommGroup (Dual n) := inferInstance
local instance dualSpace : NormedSpace ℝ (Dual n) := inferInstance
local instance derivativesFinite : FiniteDimensional ℝ (Derivatives n) := inferInstance

def shapeL (x : Ambient n) : Derivatives n →L[ℝ] Endomorphism n :=
  LinearMap.toContinuousLinearMap
    { toFun := shape x
      map_add' := by
        intro a b
        ext1 v
        simp only [shape,ContinuousLinearMap.comp_apply,Prod.fst_add,Prod.snd_add,add_apply,
          smul_apply,ContinuousLinearMap.id_apply,map_add]
        rw [add_sub_add_comm,add_smul,map_add]
        abel
      map_smul' := by
        intro c a
        ext1 v
        simp only [shape,ContinuousLinearMap.comp_apply,Prod.smul_fst,Prod.smul_snd,
          smul_apply,add_apply,ContinuousLinearMap.id_apply,RingHom.id_apply,map_smul]
        rw [← smul_sub,smul_assoc,← smul_add,map_smul] }

def embed (x : Ambient n) : Derivatives n →L[ℝ] State n :=
  (0 : Derivatives n →L[ℝ] Ambient n).prod
    ((ContinuousLinearMap.fst ℝ ℝ (Dual n × Bilinear n)).prod (shapeL x))

theorem embed_apply (x : Ambient n) (d : Derivatives n) :
    embed x d = (0,d.1,shape x d) := rfl

def variation (s : Ambient n → ℝ) (x : Ambient n) := embed x (jet s x)
def state (s : Ambient n → ℝ) (x : Ambient n) : State n := (x,s x,shape x (jet s x))

theorem variation_eq (s : Ambient n → ℝ) (x : Ambient n) :
    variation s x = (0,s x,shape x (jet s x)) := rfl

theorem state_eq (s : Ambient n → ℝ) (x : Ambient n) :
    state s x = (x,0,0) + variation s x := by simp [variation_eq,state]

theorem shape_smooth (n : ℕ) : ContDiff ℝ ∞ (shapeL (n := n)) := by
  apply contDiff_clm_apply_iff.mpr
  intro d
  apply contDiff_clm_apply_iff.mpr
  intro v
  change ContDiff ℝ ∞ (fun x => shape x d v)
  have hp : ContDiff ℝ ∞ (fun x : Ambient n => projection x) := by
    apply contDiff_clm_apply_iff.mpr
    intro w
    simp only [projection_apply,Newton.project]
    exact contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)
  simp only [shape,ContinuousLinearMap.comp_apply,add_apply,smul_apply,
    ContinuousLinearMap.id_apply]
  fun_prop

theorem embed_smooth (n : ℕ) : ContDiff ℝ ∞ (embed (n := n)) := by
  apply contDiff_clm_apply_iff.mpr
  intro d
  exact contDiff_const.prodMk (contDiff_const.prodMk
    ((shape_smooth n).clm_apply contDiff_const))


variable {f g : Ambient n → ℝ} {x : Ambient n}

theorem jet_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    jet (fun y => f y + g y) x = jet f x + jet g x := by
  have he : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y + fderiv ℝ g y) := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y hy hy'
    exact fderiv_fun_add (hy.differentiableAt (by decide)) (hy'.differentiableAt (by decide))
  rw [jet,he.fderiv_eq,he.self_of_nhds,fderiv_fun_add
    ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    ((hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)]
  rfl

theorem jet_smul (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    jet (fun y => c * f y) x = c • jet f x := by
  have he : fderiv ℝ (fun y => c * f y) =ᶠ[𝓝 x] (fun y => c • fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact fderiv_const_mul (hy.differentiableAt (by decide)) _
  rw [jet,he.fderiv_eq,he.self_of_nhds,fderiv_fun_const_smul
    ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)]
  rfl

theorem variation_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    variation (fun y => f y + g y) x = variation f x + variation g x := by
  rw [variation,jet_add hf hg,map_add]
  rfl

theorem variation_smul (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    variation (fun y => c * f y) x = c • variation f x := by
  rw [variation,jet_smul hf,map_smul]
  rfl

theorem state_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    state (fun y => f y + g y) x = state f x + variation g x := by
  rw [state_eq,state_eq f,variation_add hf hg,add_assoc]

theorem state_form (s : Ambient n → ℝ) (x v w : Ambient n)
    (hv : ⟪x,v⟫ = 0) (hw : ⟪x,w⟫ = 0) :
    ⟪v,(state s x).2.2 w⟫ = Newton.form s x v w := by
  have h : ⟪v,x⟫ = 0 := (real_inner_comm _ _).trans hv
  simp only [state,shape_jet,ambientR,Newton.project,hw,inner_sub_right,inner_add_right,
    real_inner_smul_right,h,zero_smul,sub_zero,mul_zero,
    raise_inner,Newton.form]

end ChristoffelMinkowski.Short

