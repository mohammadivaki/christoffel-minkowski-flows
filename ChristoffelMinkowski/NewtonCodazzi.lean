module

public import ChristoffelMinkowski.NewtonRecursion
public import ChristoffelMinkowski.MinkowskiIdentity
public import ChristoffelMinkowski.RadiusLimit
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Ring

/-!
# Codazzi and the Newton tensor on the sphere

The support Hessian and its covariant derivative are computed from
ambient derivatives. We evaluate the divergence in a frame parallel
to first order at the point, starting in a principal frame.
-/

@[expose] public section
noncomputable section

open InnerProductSpace Metric
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical.Newton

open WeakLimit
variable {n : ℕ} (f : Ambient n → ℝ) (u : Directions n)

/-- Smoothness near the sphere. -/
def Smooth : Prop := ∀ u : Directions n, ContDiffAt ℝ ∞ f u.val

def grad : Tangent u :=
  (toDual ℝ (Tangent u)).symm ((fderiv ℝ f u.val).comp (Tangent u).subtypeL)

def metric : Tangent u →L[ℝ] Tangent u →L[ℝ] ℝ := innerSL ℝ

def hess : Tangent u →L[ℝ] Tangent u →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ f) u.val).bilinearComp (Tangent u).subtypeL (Tangent u).subtypeL -
    fderiv ℝ f u.val u.val • metric u

theorem grad_apply (v : Tangent u) : ⟪grad f u, v⟫ = fderiv ℝ f u.val v.val := by
  rw [grad, toDual_symm_apply]
  rfl

theorem hess_apply (a b : Tangent u) :
    hess f u a b = fderiv ℝ (fderiv ℝ f) u.val a.val b.val - fderiv ℝ f u.val u.val * ⟪a,b⟫ :=
  rfl

variable {f u}

theorem hess_symm (hf : Smooth f) (a b : Tangent u) : hess f u a b = hess f u b a := by
  rw [hess_apply, hess_apply, (hf u).isSymmSndFDerivAt (by simp) a.val b.val, real_inner_comm]

theorem has_radius (hf : Smooth f) (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) :
    Homotopy.HasRadius u v ho (fun z => f z.val)
      (hess f u (tangent u v ho) (tangent u v ho) + f u.val) := by
  have hn : ‖tangent u v ho‖ = 1 := norm_eq_of_mem_sphere v
  rw [hess_apply, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  exact hasRadius_ambient u v ho (hf u)

variable (f) (x z a b : Ambient n)

/-- Ambient expression for the support Hessian on two tangent vectors. -/
def form : ℝ := fderiv ℝ (fderiv ℝ f) x b a + (f x - fderiv ℝ f x x) * ⟪a,b⟫

/-- Move a tangent vector in the direction z with zero covariant derivative.
Only the values and the derivatives at time zero are used. -/
def move (t : ℝ) : Ambient n := a + t • ((-⟪z,a⟫) • x)

/-- The three metric terms in the covariant derivative of the support Hessian. -/
def third : ℝ :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x z b a -
    ⟪z,b⟫ * fderiv ℝ (fderiv ℝ f) x x a -
    ⟪z,a⟫ * fderiv ℝ (fderiv ℝ f) x b x -
    ⟪a,b⟫ * fderiv ℝ (fderiv ℝ f) x z x

variable {f x z a b}

theorem codazzi (hf : ContDiffAt ℝ ∞ f x) (a b : Ambient n) :
    third f x b a a = third f x a a b := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  rw [third, third, hd.isSymmSndFDerivAt (by simp) b a, real_inner_comm a b]
  ring

@[simp] theorem move_zero (x z a : Ambient n) : move x z a 0 = a := by simp [move]

theorem move_deriv (x z a : Ambient n) :
    HasDerivAt (move x z a) ((-⟪z,a⟫) • x) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const ((-⟪z,a⟫) • x)).const_add a

theorem along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Ambient n → F} (hg : ContDiffAt ℝ ∞ g x) (z : Ambient n) :
    HasDerivAt (fun t : ℝ => g (x + t • z)) (fderiv ℝ g x z) 0 :=
  (hg.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt z

theorem form_deriv (hf : ContDiffAt ℝ ∞ f x) (z : Ambient n)
    (ha : ⟪x,a⟫ = 0) (hb : ⟪x,b⟫ = 0) :
    HasDerivAt (fun t : ℝ => form f (x + t • z) (move x z a t) (move x z b t))
      (third f x z a b) 0 := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  have hx : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add x
  have hQ := ((along he z).clm_apply (move_deriv x z b)).clm_apply (move_deriv x z a)
  have hR := (along hf z).sub ((along hd z).clm_apply hx)
  have hG := (move_deriv x z a).inner ℝ (move_deriv x z b)
  refine (hQ.add (hR.mul hG)).congr_deriv ?_
  have ha' : ⟪a,x⟫ = 0 := by rw [real_inner_comm, ha]
  simp only [move_zero, zero_smul, add_zero, map_smul, smul_apply, smul_eq_mul, add_apply,
    real_inner_smul_left, real_inner_smul_right, ha', hb, third]
  ring

theorem gradient_deriv (hf : Smooth f) (u : Directions n) (a b : Tangent u) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (u.val + t • a.val) (move u.val a.val b.val t))
      (hess f u a b) 0 := by
  refine ((along ((hf u).fderiv_right (m := ∞) (by simp)) a.val).clm_apply
    (move_deriv u.val a.val b.val)).congr_deriv ?_
  rw [move_zero, zero_smul, add_zero, map_smul, smul_eq_mul, hess_apply]
  change _ + -⟪a,b⟫ * _ = _
  ring

variable (B : Support (Ambient n) n) (u : Directions n)

def basis := (B.principal u).choose

theorem quadratic (v : Tangent u) :
    form B.s u.val v.val v.val = ∑ i, B.radii u i * ⟪basis B u i, v⟫ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv, form]
  let w := ‖v‖⁻¹ • v
  have hn : ‖w‖ = 1 := by rw [show w = _ from rfl, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let d : Directions n := ⟨w.val, by rw [mem_sphere, dist_zero_right]; exact hn⟩
  have ho : ⟪u.val, d.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
  have h := radius_unique (hasRadius_ambient u d ho (B.smooth u)) ((B.principal u).choose_spec d ho)
  have he : form B.s u.val w.val w.val = ∑ i, B.radii u i * ⟪basis B u i, w⟫ ^ 2 := by
    have hh : ⟪w.val, w.val⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, show ‖w.val‖ = 1 from hn, one_pow]
    rw [form, hh]
    refine Eq.trans ?_ h
    unfold radius
    change _ = fderiv ℝ (fderiv ℝ B.s) u.val w.val w.val - _ + _
    ring
  have hs : v = ‖v‖ • w := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm
  conv_lhs => rw [hs]
  calc
    _ = ‖v‖ ^ 2 * form B.s u.val w.val w.val := by
      simp only [form, Submodule.coe_smul_of_tower, map_smul, smul_apply, smul_eq_mul,
        real_inner_smul_left, real_inner_smul_right]
      ring
    _ = _ := by
      rw [he, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [hs, real_inner_smul_right]
      ring

theorem bilinear (a b : Tangent u) :
    form B.s u.val a.val b.val =
      ∑ i, B.radii u i * ⟪basis B u i, a⟫ * ⟪basis B u i, b⟫ := by
  have hp : form B.s u.val (a + b : Tangent u).val (a + b : Tangent u).val =
      form B.s u.val a.val a.val + form B.s u.val b.val b.val + 2 * form B.s u.val a.val b.val := by
    simp only [form, Submodule.coe_add, map_add, add_apply, inner_add_left, inner_add_right,
      (B.smooth u).isSymmSndFDerivAt (by simp) a.val b.val, real_inner_comm a.val b.val]
    ring
  rw [quadratic, quadratic, quadratic] at hp
  have he :
      ∑ i, B.radii u i * ⟪basis B u i, a + b⟫ ^ 2 =
      (∑ i, B.radii u i * ⟪basis B u i, a⟫ ^ 2) +
      (∑ i, B.radii u i * ⟪basis B u i, b⟫ ^ 2) +
      2 * ∑ i, B.radii u i * ⟪basis B u i, a⟫ * ⟪basis B u i, b⟫ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_add_right]; ring
  linarith

def direction (i : Fin n) : Ambient n := (basis B u i).val

theorem perpendicular (i : Fin n) : ⟪u.val, direction B u i⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (basis B u i).prop

/-- Components of the support Hessian in a moving frame along direction i. -/
def path (i : Fin n) (t : ℝ) : Mat n :=
  let z := direction B u i
  fun a b => form B.s (u.val + t • z)
    (move u.val z (direction B u a) t) (move u.val z (direction B u b) t)

def covariant (i : Fin n) : Mat n :=
  fun a b => third B.s u.val (direction B u i) (direction B u a) (direction B u b)

theorem path_zero (i : Fin n) : path B u i 0 = diag (B.radii u) := by
  funext a b
  simp only [path, zero_smul, add_zero, move_zero, direction]
  rw [bilinear]
  simp [OrthonormalBasis.inner_eq_ite, mul_ite, diag]
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

theorem path_deriv (i a b : Fin n) :
    HasDerivAt (fun t => path B u i t a b) (covariant B u i a b) 0 :=
  form_deriv (B.smooth u) _ (perpendicular B u a) (perpendicular B u b)

def dTensor (k : ℕ) (i : Fin n) : Mat n :=
  variation (B.radii u) (covariant B u i) k

/-- The actual Newton coefficients are divergence-free in the principal frame. -/
theorem sum_dTensor (k : ℕ) (j : Fin n) : ∑ i, dTensor B u k i i j = 0 :=
  divergence_free _ _ (fun _ _ => codazzi (B.smooth u) _ _) k j

def alongFlux (k : ℕ) (f g : Ambient n → ℝ) (i : Fin n) (t : ℝ) :=
  let z := direction B u i
  let p := u.val + t • z
  ∑ j, f p * tensor k (path B u i t) i j * fderiv ℝ g p (move u.val z (direction B u j) t)

/-- Divergence of the tangent field f Tₖ ∇g. -/
def fluxDiv (k : ℕ) (f g : Ambient n → ℝ) : ℝ :=
  ∑ i, deriv (alongFlux B u k f g i) 0

variable (k : ℕ) {g : Ambient n → ℝ}

theorem flux_deriv (hf : Smooth f) (hg : Smooth g) (i : Fin n) :
    deriv (alongFlux B u k f g i) 0 = ∑ j,
      (⟪grad f u, basis B u i⟫ * diag (coeff k (B.radii u)) i j * ⟪grad g u, basis B u j⟫ +
       f u.val * dTensor B u k i i j * ⟪grad g u, basis B u j⟫ +
       f u.val * diag (coeff k (B.radii u)) i j * hess g u (basis B u i) (basis B u j)) := by
  have ht (a b) := tensor_deriv (path_zero B u i) (path_deriv B u i) k a b
  apply HasDerivAt.deriv
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h := ((along (hf u) (direction B u i)).mul (ht i j)).mul
    (gradient_deriv hg u (basis B u i) (basis B u j))
  simp only [grad_apply, dTensor]
  simpa only [zero_smul, add_zero, Pi.mul_apply, path_zero, tensor_diag, move_zero,
    add_mul, direction] using! h

theorem flux_formula (hf : Smooth f) (hg : Smooth g) :
    fluxDiv B u k f g = ∑ i, ∑ j,
      (⟪grad f u, basis B u i⟫ * diag (coeff k (B.radii u)) i j * ⟪grad g u, basis B u j⟫ +
       f u.val * dTensor B u k i i j * ⟪grad g u, basis B u j⟫ +
       f u.val * diag (coeff k (B.radii u)) i j * hess g u (basis B u i) (basis B u j)) :=
  Finset.sum_congr rfl fun i _ => flux_deriv B u k hf hg i

end ChristoffelMinkowski.Spherical.Newton
