module

public import ChristoffelMinkowski.NewtonDensity

/-!
# Translation and dilation of the area density

A linear function has zero support Hessian. Multiplying the support by
a real constant multiplies the support Hessian by the same constant.
In a fixed orthonormal frame, the Newton recursion then yields the
homogeneity of the density, without any condition on the signs or
multiplicities of the principal radii.
-/

public section
noncomputable section

open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

variable {n : ℕ}

theorem extend_add (s t : C(Directions n, ℝ)) (w : Ambient n) :
    extend (s + t) w = extend s w + extend t w := by
  obtain ⟨a, u, he⟩ := extend_eval w
  rw [he, he, he, add_apply, mul_add]

theorem extend_smul (a : ℝ) (s : C(Directions n, ℝ)) (w : Ambient n) :
    extend (a • s) w = a * extend s w := by
  obtain ⟨b, u, he⟩ := extend_eval w
  rw [he, he, smul_apply, smul_eq_mul, mul_left_comm]

theorem extend_linear (c w : Ambient n) : extend (linear n c) w = ⟪c, w⟫ := by
  by_cases hw : w = 0
  · simp [hw, extend]
  rw [extend, dite_eq_right hw]
  change ‖w‖ * ⟪c, ‖w‖⁻¹ • w⟫ = _
  rw [real_inner_smul_right, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hw)]

namespace Newton

variable {s : Ambient n → ℝ}

theorem form_linear (c w x y : Ambient n) : form (fun z => ⟪c, z⟫) w x y = 0 := by
  let L : Ambient n →L[ℝ] ℝ := innerSL ℝ c
  have he : fderiv ℝ (fun z => ⟪c, z⟫) = fun _ => L :=
    funext fun _ => L.fderiv
  rw [form, he, show L w = ⟪c, w⟫ from rfl, sub_self, zero_mul, add_zero]
  simp

theorem form_add_linear (hs : Smooth s) (c : Ambient n) (u : Directions n) (x y : Ambient n) :
    form (fun w => s w + ⟪c, w⟫) u.val x y = form s u.val x y := by
  have hl : Smooth (fun w => ⟪c, w⟫) := fun _ => contDiffAt_const.inner ℝ contDiffAt_id
  simpa only [one_mul, form_linear, add_zero] using form_affine hs hl u x y 1

theorem form_smul (hs : Smooth s) (a : ℝ) (u : Directions n) (x y : Ambient n) :
    form (fun w => a * s w) u.val x y = a * form s u.val x y := by
  have hz : Smooth (fun _ : Ambient n => (0 : ℝ)) := fun _ => contDiffAt_const
  have he : form (fun _ => 0) u.val x y = 0 := by simp [form]
  simpa only [zero_add, he] using form_affine hz hs u x y a

private theorem step_smul (a b : ℝ) (X Y : Mat n) (i j : Fin n) :
    step (a • X) (b • Y) i j = (a*b) * step X Y i j := by
  simp only [step, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem scalar_smul (k : ℕ) (a b : ℝ) (X Y : Mat n) :
    scalar k (a • X) (b • Y) = (a*b) * scalar k X Y := by
  simp only [scalar, step_smul, ← Finset.mul_sum, mul_div_assoc]

theorem tensor_smul (k : ℕ) (a : ℝ) (X : Mat n) :
    tensor k (a • X) = a^k • tensor k X := by
  induction k with
  | zero => simp [tensor]
  | succ k ih =>
    funext i j
    simp only [tensor, ih, scalar_smul, step_smul, Pi.smul_apply, smul_eq_mul,
      pow_succ, mul_sub, mul_ite, mul_zero]

/-- Translation invariance of the unnormalized degree k area density. -/
theorem density_add_linear (k : ℕ) (hs : Smooth s) (c : Ambient n) (u : Directions n) :
    density k (fun w => s w + ⟪c, w⟫) u = density k s u := by
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨e, he, _⟩ := principal_form smooth_one (principal_constant u zero_lt_one)
    rw [he.density_eq, he.density_eq]
    simp only [form_add_linear hs]

/-- Homogeneity of the unnormalized degree k area density. -/
theorem density_smul (k : ℕ) (hs : Smooth s) (a : ℝ) (u : Directions n) :
    density k (fun w => a * s w) u = a^k * density k s u := by
  cases k with
  | zero => simp [density]
  | succ k =>
    obtain ⟨e, he, _⟩ := principal_form smooth_one (principal_constant u zero_lt_one)
    let X : Mat n := fun i j => form s u.val (e i) (e j)
    have hX : (fun i j => form (fun w => a * s w) u.val (e i) (e j)) = a • X :=
      funext fun i => funext fun j => form_smul hs a u (e i) (e j)
    rw [he.density_eq, he.density_eq, hX, tensor_smul, scalar_smul, pow_succ]

variable {f : C(Directions n, ℝ)}

theorem density_extend_add_linear (k : ℕ) (hf : Smooth (extend f))
    (c : Ambient n) (u : Directions n) :
    density k (extend (f + linear n c)) u = density k (extend f) u := by
  rw [funext (extend_add f (linear n c)), funext (extend_linear c)]
  exact density_add_linear k hf c u

theorem density_extend_smul (k : ℕ) (hf : Smooth (extend f)) (a : ℝ) (u : Directions n) :
    density k (extend (a • f)) u = a^k * density k (extend f) u := by
  rw [funext (extend_smul a f)]
  exact density_smul k hf a u

end Newton

end ChristoffelMinkowski.Spherical
