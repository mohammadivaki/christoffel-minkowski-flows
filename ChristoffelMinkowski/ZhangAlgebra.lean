module

public import ChristoffelMinkowski.ZhangBasic

/-!
# Linear operations on homogeneous extensions
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

theorem dir_ne (u : Directions n) : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)

theorem Regular.at_dir (hf : Regular f) (u : Directions n) : ContDiffAt ℝ 2 f u.val :=
  hf.c2 _ (dir_ne u)

theorem Regular.diff (hf : Regular f) (u : Directions n) : DifferentiableAt ℝ f u.val :=
  (hf.at_dir u).differentiableAt (by simp)

theorem Regular.dsnd (hf : Regular f) (u : Directions n) :
    DifferentiableAt ℝ (fderiv ℝ f) u.val :=
  ((hf.at_dir u).fderiv_right (m := 1) le_rfl).differentiableAt (by simp)

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (f + g) where
  even x := by simp only [Pi.add_apply, hf.even, hg.even]
  hom a ha x := by simp only [Pi.add_apply, hf.hom a ha, hg.hom a ha, mul_add]
  c2 x hx := (hf.c2 x hx).add (hg.c2 x hx)

theorem Regular.smul (hf : Regular f) (a : ℝ) : Regular (a • f) where
  even x := by simp only [Pi.smul_apply, hf.even]
  hom b hb x := by simp only [Pi.smul_apply, smul_eq_mul, hf.hom b hb, mul_left_comm a b]
  c2 x hx := contDiffAt_const.smul (hf.c2 x hx)

theorem Regular.neg (hf : Regular f) : Regular (-f) := by simpa using hf.smul (-1)

theorem Regular.sub (hf : Regular f) (hg : Regular g) : Regular (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Regular.symmetric (hf : Regular f) {u : Directions n} :
    (hessianMatrix f u.val).IsSymm := hessianMatrix_isSymm (hf.at_dir u)

theorem second_add (hf : Regular f) (hg : Regular g) (u : Directions n) :
    fderiv ℝ (fderiv ℝ (f + g)) u.val =
      fderiv ℝ (fderiv ℝ f) u.val + fderiv ℝ (fderiv ℝ g) u.val := by
  have he : fderiv ℝ (f + g) =ᶠ[𝓝 u.val] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [eventually_ne_nhds (dir_ne u)] with x hx
    exact fderiv_add ((hf.c2 x hx).differentiableAt (by simp))
      ((hg.c2 x hx).differentiableAt (by simp))
  rw [he.fderiv_eq, fderiv_add (hf.dsnd u) (hg.dsnd u)]

theorem second_smul (hf : Regular f) (a : ℝ) (u : Directions n) :
    fderiv ℝ (fderiv ℝ (a • f)) u.val = a • fderiv ℝ (fderiv ℝ f) u.val := by
  have he : fderiv ℝ (a • f) =ᶠ[𝓝 u.val] a • fderiv ℝ f := by
    filter_upwards [eventually_ne_nhds (dir_ne u)] with x hx
    exact fderiv_const_smul ((hf.c2 x hx).differentiableAt (by simp)) a
  rw [he.fderiv_eq, fderiv_const_smul (hf.dsnd u)]

theorem hessian_add (hf : Regular f) (hg : Regular g) (u : Directions n) :
    hessianMatrix (f + g) u.val = hessianMatrix f u.val + hessianMatrix g u.val := by
  ext i j
  simp only [hessianMatrix_apply, second_add hf hg, Matrix.add_apply]
  rfl

theorem hessian_smul (hf : Regular f) (a : ℝ) (u : Directions n) :
    hessianMatrix (a • f) u.val = a • hessianMatrix f u.val := by
  ext i j
  simp only [hessianMatrix_apply, second_smul hf, Matrix.smul_apply]
  rfl

theorem hessian_sub (hf : Regular f) (hg : Regular g) (u : Directions n) :
    hessianMatrix (f - g) u.val = hessianMatrix f u.val - hessianMatrix g u.val := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, hessian_add hf (hg.smul _),hessian_smul hg,neg_one_smul,
    sub_eq_add_neg]

theorem D_add (k : ℕ) (f : Ambient n → ℝ) {v w : Ambient n → ℝ}
    (hv : Regular v) (hw : Regular w) : D k f (v+w) = D k f v + D k f w := by
  ext u
  rw [D,hessian_add hv hw,map_add]
  rfl

theorem D_smul (k : ℕ) (f : Ambient n → ℝ) (hg : Regular g) (a : ℝ) :
    D k f (a • g) = a • D k f g := by
  ext u
  rw [D,hessian_smul hg,map_smul]
  rfl

end ChristoffelMinkowski.Zhang
