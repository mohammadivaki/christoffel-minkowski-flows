module

public import ChristoffelMinkowski.ZhangBasic

/-!
# Differentiating a support function on rays

For a degree-one extension the differential is constant on each ray,
and its Hessian is homogeneous of degree $-1$. These identities require
only two derivatives off the origin.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n : ℕ} {α lam Lam M L : ℝ} {g : Ambient n → ℝ} {A : Directions n → Mat n}

namespace Regular

variable {x : Ambient n} {a : ℝ} (hg : Regular g)
include hg

theorem fderiv_smul (hx : x ≠ 0) (ha : 0 < a) :
    fderiv ℝ g (a • x) = fderiv ℝ g x := by
  have hd := ((hg.c2 _ (smul_ne_zero ha.ne' hx)).differentiableAt two_ne_zero).hasFDerivAt.comp
    (f := fun z => a • z) x ((hasFDerivAt_id x).const_smul a)
  have he : g ∘ (fun z => a • z) =ᶠ[𝓝 x] a • g := Eventually.of_forall (hg.hom a ha.le)
  have h₁ := ((hg.c2 x hx).differentiableAt two_ne_zero).hasFDerivAt.const_smul a
  have hh := hd.unique (h₁.congr_of_eventuallyEq he)
  ext w
  apply mul_left_cancel₀ ha.ne'
  simpa using DFunLike.congr_fun hh w

theorem fderiv₂_smul (hx : x ≠ 0) (ha : 0 < a) :
    fderiv ℝ (fderiv ℝ g) (a • x) = a⁻¹ • fderiv ℝ (fderiv ℝ g) x := by
  have h₁ := (((hg.c2 _ (smul_ne_zero ha.ne' hx)).fderiv_right (m := 1)
    le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun z => a • z) x
      ((hasFDerivAt_id x).const_smul a)
  have h₂ := (((hg.c2 x hx).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt
  have he : fderiv ℝ g ∘ (fun z => a • z) =ᶠ[𝓝 x] fderiv ℝ g :=
    (eventually_ne_nhds hx).mono fun _ hz => hg.fderiv_smul hz ha
  have hh := h₁.unique (h₂.congr_of_eventuallyEq he)
  rw [← hh]
  ext v w
  simp [ha.ne']

theorem hessianMatrix_smul (hx : x ≠ 0) (ha : 0 < a) :
    hessianMatrix g (a • x) = a⁻¹ • hessianMatrix g x := by
  ext i j
  rw [hessianMatrix_apply, hg.fderiv₂_smul hx ha, Matrix.smul_apply, hessianMatrix_apply]
  rfl

theorem euler (hx : x ≠ 0) : fderiv ℝ g x x = g x := by
  have hd : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have h₁ : HasFDerivAt g (fderiv ℝ g x) ((1 : ℝ) • x) := by
    simpa using ((hg.c2 x hx).differentiableAt two_ne_zero).hasFDerivAt
  have h₂ : HasDerivAt (fun r : ℝ => r * g x) (g x) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (g x)
  exact (h₁.comp_hasDerivAt 1 hd).unique
    (h₂.congr_of_eventuallyEq ((lt_mem_nhds zero_lt_one).mono fun r hr => hg.hom r hr.le x))

theorem radial_zero (hx : x ≠ 0) : fderiv ℝ (fderiv ℝ g) x x = 0 := by
  have hd : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have h₁ : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) ((1 : ℝ) • x) := by
    simpa using (((hg.c2 x hx).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt
  exact (h₁.comp_hasDerivAt 1 hd).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((lt_mem_nhds zero_lt_one).mono fun _ hr => hg.fderiv_smul hx hr))

end Regular
end ChristoffelMinkowski.Zhang

