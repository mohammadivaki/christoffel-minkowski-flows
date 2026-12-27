module

public import ChristoffelMinkowski.ZhangControl

/-!
# The bound for homogeneous functions and the restriction to even data
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

namespace Bound

variable {B : ℝ}

theorem nonneg (h : Bound α C f) : 0 ≤ C := h.hessian.nonneg

theorem mono (h : Bound α B f) (hBC : B ≤ C) : Bound α C f :=
  ⟨h.toRegular,fun u => (h.value u).trans hBC,fun u => (h.gradient u).trans hBC,
    h.hessian.mono hBC⟩

theorem zero (α : ℝ) (n : ℕ) : Bound α 0 (0 : Ambient n → ℝ) := by
  refine ⟨⟨by simp,by simp,fun x _ => contDiffAt_const⟩,by simp,?_,?_⟩
  · intro u
    simp
  have he (x : Ambient n) : hessianMatrix 0 x = 0 := by
    ext i j
    simp
  simp only [he]
  exact Control.zero _ _ _

theorem add (hf : Bound α B f) (hg : Bound α C g) : Bound α (B+C) (f+g) := by
  refine ⟨hf.toRegular.add hg.toRegular,fun u =>
    (norm_add_le _ _).trans (add_le_add (hf.value u) (hg.value u)),?_,?_⟩
  · intro u
    rw [fderiv_add (hf.diff u) (hg.diff u)]
    exact (norm_add_le _ _).trans (add_le_add (hf.gradient u) (hg.gradient u))
  simp only [hessian_add hf.toRegular hg.toRegular]
  exact hf.hessian.add hg.hessian

theorem smul (hf : Bound α B f) (a : ℝ) : Bound α (‖a‖ * B) (a • f) := by
  refine ⟨hf.toRegular.smul a,?_,?_,?_⟩
  · intro u
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hf.value u) (norm_nonneg _)
  · intro u
    rw [fderiv_const_smul (hf.diff u),norm_smul]
    exact mul_le_mul_of_nonneg_left (hf.gradient u) (norm_nonneg _)
  simp only [hessian_smul hf.toRegular]
  exact hf.hessian.smul a

theorem neg (hf : Bound α B f) : Bound α B (-f) := by simpa using hf.smul (-1)

theorem sub (hf : Bound α B f) (hg : Bound α C g) : Bound α (B+C) (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Bound

theorem Regular.eq_zero_of_sphere (hf : Regular f) (hz : ∀ u : Directions n, f u.val = 0) :
    f = 0 := by
  ext x
  by_cases hx : x = 0
  · subst x
    simpa using hf.hom 0 le_rfl 0
  have hu : Continuation.unit x ∈ sphere (0 : Ambient n) 1 := Continuation.unit_mem hx
  have hh := hf.hom ‖x‖ (norm_nonneg _) (Continuation.unit x)
  rw [Cone.norm_unit hx,hz ⟨_,hu⟩,mul_zero] at hh
  exact hh

theorem Regular.even_matrix (hf : Regular f) (u : Directions n) :
    hessianMatrix f (-u).val = hessianMatrix f u.val := by
  have hd {x : Ambient n} (hx : x ≠ 0) : fderiv ℝ f (-x) = -fderiv ℝ f x := by
    have hg := ((hf.c2 _ (neg_ne_zero.mpr hx)).differentiableAt two_ne_zero).hasFDerivAt.comp
      (f := fun z => -z) x (hasFDerivAt_id x).neg
    have he : f ∘ (fun z => -z) = f := funext hf.even
    rw [he] at hg
    ext y
    have hh := congrArg (fun L : Ambient n →L[ℝ] ℝ => L y) hg.fderiv
    simp at hh ⊢
    rw [hh,neg_neg]
  have he : fderiv ℝ f ∘ (fun z => -z) =ᶠ[𝓝 u.val] -fderiv ℝ f :=
    (eventually_ne_nhds (dir_ne u)).mono fun _ hz => hd hz
  have hg := (hf.dsnd (-u)).hasFDerivAt.comp (f := fun z => -z)
    u.val (hasFDerivAt_id u.val).neg
  have hh := hg.unique ((hf.dsnd u).hasFDerivAt.neg.congr_of_eventuallyEq he)
  ext i j
  simp only [hessianMatrix_apply]
  simpa using congrArg (fun L : Form n =>
    L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hh

theorem P_even (k : ℕ) (hf : Regular f) : Even (P k f) := by
  intro u
  rw [P,P,hf.even_matrix]

theorem D_even (k : ℕ) (hf : Regular f) (hg : Regular g) : Even (D k f g) := by
  intro u
  rw [D,D,hf.even_matrix,hg.even_matrix]

end ChristoffelMinkowski.Zhang
