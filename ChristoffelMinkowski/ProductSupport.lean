module

public import ChristoffelMinkowski.ConeSupport
public import ChristoffelMinkowski.GuanMaSecond
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The family of equations in Lemma 7.1

The smooth interior estimate for a fixed equation can be used uniformly
in the parameters (τ,z). On the product of the annulus and a ball in the
parameter space we add the linear function with gradient (τ,z). This
leaves all nonzero eigenvalues of the Hessian unchanged. The additional
components of the gradient specify the right hand side of the equation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.ProductSupport
open Newton Continuation

abbrev Param (n : ℕ) := WithLp 2 (ℝ × Ambient n)
abbrev Product (n : ℕ) := WithLp 2 (Ambient n × Param n)
abbrev dim (n : ℕ) := Module.finrank ℝ (Product n)
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (dim n))

variable {n : ℕ}

def coords (n : ℕ) : Product n ≃ₗᵢ[ℝ] E n := (stdOrthonormalBasis ℝ (Product n)).repr

def split (n : ℕ) : E n ≃L[ℝ] Ambient n × Param n :=
  (coords n).symm.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv _ _ _ _)

def point (n : ℕ) : E n →L[ℝ] Ambient n :=
  (ContinuousLinearMap.fst ℝ _ _).comp (split n).toContinuousLinearMap

def parameter (n : ℕ) : E n →L[ℝ] Param n :=
  (ContinuousLinearMap.snd ℝ _ _).comp (split n).toContinuousLinearMap

def join (x : Ambient n) (a : Param n) : E n := (split n).symm (x,a)

def lift (n : ℕ) : Ambient n →L[ℝ] E n :=
  (split n).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

@[simp] theorem point_join (x : Ambient n) (a : Param n) : point n (join x a) = x :=
  congrArg Prod.fst ((split n).apply_symm_apply (x,a))

@[simp] theorem parameter_join (x : Ambient n) (a : Param n) : parameter n (join x a) = a :=
  congrArg Prod.snd ((split n).apply_symm_apply (x,a))

@[simp] theorem point_lift (x : Ambient n) : point n (lift n x) = x := point_join x 0

@[simp] theorem parameter_lift (x : Ambient n) : parameter n (lift n x) = 0 := parameter_join x 0

theorem inner_join (x : Ambient n) (a : Param n) (v : E n) :
    ⟪join x a,v⟫ = ⟪x,point n v⟫ + ⟪a,parameter n v⟫ := by
  change ⟪coords n (WithLp.toLp 2 (x,a)),v⟫ = _
  rw [LinearIsometryEquiv.inner_map_eq_flip,WithLp.prod_inner_apply]
  rfl

theorem inner_lift (x : Ambient n) (v : E n) :
    ⟪v,lift n x⟫ = ⟪point n v,x⟫ := by
  change ⟪v,join x 0⟫ = _
  rw [real_inner_comm, inner_join, inner_zero_left, add_zero, real_inner_comm]

theorem dim_pos (n : ℕ) : 0 < dim n := Module.finrank_pos

theorem le_dim (n : ℕ) : n ≤ dim n := by
  have hi : Function.Injective (lift n) := Function.LeftInverse.injective (g := point n) point_lift
  have h := (lift n).toLinearMap.finrank_le_finrank_of_injective hi
  simpa [Ambient, E] using (Nat.le_succ n).trans
    (show n+1 ≤ dim n by simpa [Ambient, E] using h)

variable (B : WeakLimit.Support (Ambient n) n) (a : Param n) {x : E n}

def linear : E n →L[ℝ] ℝ := ((toDual ℝ (Param n)) a).comp (parameter n)

def f (x : E n) := Cone.support B (point n x) + linear a x

@[simp] theorem restrict (w : Ambient n) : f B a (lift n w) = Cone.support B w := by
  simp [f,linear]

theorem smooth (hx : point n x ≠ 0) : ContDiffAt ℝ ∞ (f B a) x :=
  ((Cone.smooth B hx).comp x (point n).contDiff.contDiffAt).add
    (linear a).contDiff.contDiffAt

theorem derivative (hx : point n x ≠ 0) : fderiv ℝ (f B a) x =
    (fderiv ℝ (Cone.support B) (point n x)).comp (point n) + linear a :=
  (((Cone.smooth B hx).differentiableAt (by simp)).hasFDerivAt.comp x
    (point n).hasFDerivAt |>.add (linear a).hasFDerivAt).fderiv

theorem first (hs : B.Strict) (hx : point n x ≠ 0) :
    gradient (f B a) x = join (B.gauss (unit (point n x))) a := by
  apply ext_inner_right ℝ
  intro v
  rw [gradient, toDual_symm_apply, derivative B a hx, inner_join]
  simp only [add_apply,ContinuousLinearMap.comp_apply, Cone.first B hs hx]
  rfl

theorem second (hs : B.Strict) (hx : point n x ≠ 0) (v w : E n)
    (u : Directions n) (hu : unit (point n x) = u.val) :
    fderiv ℝ (fderiv ℝ (f B a)) x v w =
      ∑ i, (‖point n x‖⁻¹ * B.radii u i) * ⟪v, lift n (direction B u i)⟫ *
        ⟪w, lift n (direction B u i)⟫ := by
  have he : fderiv ℝ (f B a) =ᶠ[𝓝 x] fun y =>
      (fderiv ℝ (Cone.support B) (point n y)).comp (point n) + linear a :=
    ((point n).continuous.continuousAt.eventually_ne hx).mono fun _ h => derivative B a h
  have hd := (((Cone.smooth B hx).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp x (point n).hasFDerivAt
  have h := (hd.clm_comp (hasFDerivAt_const (point n) x)).add_const (linear a)
  rw [(h.congr_of_eventuallyEq he).fderiv]
  simp only [inner_lift,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply,ContinuousLinearMap.flip_apply,zero_apply,
    map_zero,zero_add]
  exact Cone.second B hs hx _ _ u hu

end ChristoffelMinkowski.Spherical.ProductSupport
