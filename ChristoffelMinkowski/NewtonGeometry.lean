module

public import ChristoffelMinkowski.NewtonCodazzi
public import ChristoffelMinkowski.UniquenessAFJ
public import ChristoffelMinkowski.NewtonData
import Mathlib.Tactic.Ring

/-!
# Newton tensors for the two uniqueness and rank arguments

The analytic input is Stokes' theorem on the sphere for the smooth
tangent fields f Tₖ ∇g. We construct the Newton tensor, its derivative,
the test spaces and the linearizations. The same construction works for
strictly convex and weakly convex supports.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical

namespace Newton
open WeakLimit Homotopy
variable {n k : ℕ} (B : Support (Ambient n) n)

/-- The divergence of f Tₖ ∇g is continuous and integrates to zero.
Here the divergence is the sum of ordinary derivatives of the components
of the field in frames parallel to first order. -/
def Stokes (n : ℕ) : Prop :=
  ∀ (B : Support (Ambient n) n) (k : ℕ) (f g : Ambient n → ℝ), Smooth f → Smooth g →
    Continuous (fun u => fluxDiv B u k f g) ∧ (∫ u, fluxDiv B u k f g ∂area n) = 0

def component (f : Ambient n → ℝ) (u : Directions n) (i : Fin n) : ℝ :=
  hess f u (basis B u i) (basis B u i) + f u.val

def operator (k : ℕ) (f : Ambient n → ℝ) (u : Directions n) : ℝ :=
  ∑ i, coeff k (B.radii u) i * component B f u i

variable {f g : Ambient n → ℝ}

theorem smooth_one : Smooth (fun _ : Ambient n => (1 : ℝ)) := fun _ => contDiffAt_const

theorem Smooth.cont (hf : Smooth f) : Continuous (fun u : Directions n => f u.val) :=
  continuous_iff_continuousAt.mpr fun u =>
    (hf u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt

theorem operator_eq (k : ℕ) (hf : Smooth f) (u : Directions n) :
    operator B k f u = fluxDiv B u k (fun _ => 1) f +
      (((n : ℝ) - k) * pk k (B.radii u)) * f u.val := by
  have hd : (∑ i, ∑ j, dTensor B u k i i j * ⟪grad f u, basis B u j⟫) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, sum_dTensor, zero_mul]
  have he : (∑ i, coeff k (B.radii u) i) = ((n : ℝ) - k) * pk k (B.radii u) := by
    simpa only [Pi.one_apply, mul_one, pk_derivative_one] using coeff_sum k (B.radii u) 1
  have hg (i) : ⟪grad (fun _ => 1) u, basis B u i⟫ = 0 := by rw [grad_apply]; simp
  rw [flux_formula B u k smooth_one hf, ← he]
  simp only [hg, zero_mul, zero_add, one_mul, Finset.sum_add_distrib, hd, operator,
    component, mul_add, diag, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul]

theorem operator_cont (h : Stokes n) (k : ℕ) (hf : Smooth f) :
    Continuous (operator B k f) := by
  rw [funext (operator_eq B k hf)]
  exact (h B k _ _ smooth_one hf).1.add
    ((continuous_const.mul ((continuous_pk k).comp B.continuous_radii)).mul hf.cont)

def unitDirection (u : Directions n) (i : Fin n) : Directions n :=
  ⟨direction B u i, by rw [Metric.mem_sphere, dist_zero_right]; exact (basis B u).norm_eq_one i⟩

theorem component_radius (hf : Smooth f) (u : Directions n) (i : Fin n) :
    HasRadius u (unitDirection B u i) (perpendicular B u i) (fun z => f z.val) (component B f u i) :=
  has_radius hf u (unitDirection B u i) (perpendicular B u i)

theorem operator_add (k : ℕ) (hf : Smooth f) (hg : Smooth g) :
    operator B k (f + g) = operator B k f + operator B k g := by
  have hfg : Smooth (f + g) := fun u => (hf u).add (hg u)
  funext u
  rw [Pi.add_apply, operator, operator, operator, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add]
  congr 1
  obtain ⟨d, hd, hdd⟩ := component_radius B hf u i
  obtain ⟨e, he, hee⟩ := component_radius B hg u i
  refine radius_unique (component_radius B hfg u i) ⟨fun t => d t + e t, ?_, ?_⟩
  · filter_upwards [hd, he] with t ht ht'
    exact ht.add ht'
  · exact (hdd.add hee).congr_deriv (by simp only [Pi.add_apply]; ring)

theorem operator_smul (k : ℕ) (c : ℝ) (hf : Smooth f) :
    operator B k (c • f) = c • operator B k f := by
  have hcf : Smooth (c • f) := fun u => contDiffAt_const.smul (hf u)
  funext u
  rw [Pi.smul_apply, smul_eq_mul, operator, operator, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := radius_unique (component_radius B hcf u i) (radius_scale c (component_radius B hf u i))
  rw [h, mul_left_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite collection of smooth test functions, closed under linear combinations. -/
structure Tests (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  F : E →ₗ[ℝ] (Ambient n → ℝ)
  smooth : ∀ x, Smooth (F x)

variable (Z : Tests n E)

def restriction : E →L[ℝ] C(Directions n, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨fun u => Z.F x u.val, (Z.smooth x).cont⟩
      map_add' := fun x y => ContinuousMap.ext fun u => by simp [map_add]
      map_smul' := fun c x => ContinuousMap.ext fun u => by simp [map_smul] }

variable (h : Stokes n) (k : ℕ)

def linearization : E →L[ℝ] C(Directions n, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨operator B k (Z.F x), operator_cont B h k (Z.smooth x)⟩
      map_add' := fun x y => ContinuousMap.ext fun u =>
        congrFun ((congrArg (operator B k) (Z.F.map_add x y)).trans
          (operator_add B k (Z.smooth x) (Z.smooth y))) u
      map_smul' := fun c x => ContinuousMap.ext fun u =>
        congrFun ((congrArg (operator B k) (Z.F.map_smul c x)).trans
          (operator_smul B k c (Z.smooth x))) u }

def data : NewtonTensor (restriction Z) (linearization B Z h k) where
  frame := basis B
  gradient y := grad (Z.F y)
  hessian y := hess (Z.F y)
  p u := diag (coeff k (B.radii u))
  dp u := dTensor B u k
  symmetric u i j := by
    by_cases he : i = j
    · subst j; rfl
    · simp [diag, he, Ne.symm he]
  divergence_free u := sum_dTensor B u k
  linearization z u := by
    change operator B k (Z.F z) u = _
    simp only [operator, component, diag, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rfl
  div y z := ⟨fun u => fluxDiv B u k (Z.F y) (Z.F z),
    (h B k _ _ (Z.smooth y) (Z.smooth z)).1⟩
  product_rule y z u := flux_formula B u k (Z.smooth y) (Z.smooth z)
  stokes y z := (h B k _ _ (Z.smooth y) (Z.smooth z)).2

theorem data_hess : (data B Z h k).SphericalHessian :=
  fun y u w ho => has_radius (Z.smooth y) u w ho

theorem data_frame : (data B Z h k).PrincipalFrame B :=
  fun u w ho => (B.principal u).choose_spec w ho

theorem data_off (u : Directions n) (i j : Fin n) (hne : i ≠ j) :
    (data B Z h k).p u i j = 0 := ite_eq_right hne

theorem data_diag (u : Directions n) (i : Fin n) :
    (data B Z h k).p u i i = fderiv ℝ (pk (k + 1)) (B.radii u) (Pi.single i 1) := by
  change diag (coeff k (B.radii u)) i i = _
  simp [diag, coeff_eq]

/-- For the Minkowski formula it suffices to vary the support function
by a multiple of itself and an additive constant. -/
def twoTests (B : Support (Ambient n) n) : Tests n (ℝ × ℝ) where
  F :=
    { toFun := fun x z => x.1 * B.s z + x.2
      map_add' := by intros; funext; simp; ring
      map_smul' := by intros; funext; simp; ring }
  smooth x u := (contDiffAt_const.mul (B.smooth u)).add contDiffAt_const

/-- For uniqueness, allow the second support as another test function. -/
def threeTests (B D : Support (Ambient n) n) : Tests n AFJ.Test where
  F :=
    { toFun := fun x z => x.1 * B.s z + x.2.1 * D.s z + x.2.2
      map_add' := by intros; funext; simp; ring
      map_smul' := by intros; funext; simp; ring }
  smooth x u := ((contDiffAt_const.mul (B.smooth u)).add
    (contDiffAt_const.mul (D.smooth u))).add contDiffAt_const

variable {k}

theorem Stokes.guanMa (h : Stokes n) : GuanMa.NewtonData n := by
  intro B _ l _
  let Y := twoTests B
  refine ⟨restriction Y, linearization B Y h l, data B Y h l, data_hess B Y h l,
    data_frame B Y h l, data_off B Y h l, data_diag B Y h l, ?_, ?_, ?_⟩
  · intro u
    change 1 * B.s u.val + 0 = _
    ring
  · intro u
    change 0 * B.s u.val + 1 = _
    ring
  · intro u a b
    exact hess_symm (Y.smooth (0, 1)) a b

theorem Stokes.afj_data (h : Stokes n) (hk : 0 < k) : AFJ.NewtonData n k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  intro B D _ _
  let Y := threeTests B D
  refine ⟨⟨restriction Y, linearization B Y h l, data B Y h l, data_hess B Y h l,
    data_frame B Y h l, data_off B Y h l, data_diag B Y h l, ?_, ?_, ?_, ?_⟩⟩
  · intro u
    change 1 * B.s u.val + 0 * D.s u.val + 0 = _
    ring
  · intro u
    change 0 * B.s u.val + 1 * D.s u.val + 0 = _
    ring
  · intro u
    change 0 * B.s u.val + 0 * D.s u.val + 1 = _
    ring
  · intro u a b
    exact hess_symm (Y.smooth AFJ.unit) a b

/-- Uniqueness up to translation for smooth strictly convex supports. -/
theorem Stokes.afj (h : Stokes n) (hk : 0 < k) (hkn : k ≤ n) : AFJ n k :=
  AFJ.of_newton hk hkn (h.afj_data (by decide)) (fun _ => h.afj_data hk)

/-- The Minkowski formula for weakly convex supports. -/
theorem Stokes.minkowski (h : Stokes n) : GuanMa.Minkowski n :=
  GuanMa.minkowski_of_newton h.guanMa

end Newton
end ChristoffelMinkowski.Spherical
