module

public import ChristoffelMinkowski.SphericalWindows
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The angular part of the linear operator in Lemma 6.4

The spatial operator acts on the speed and its time-dependent
scalar multiples. We extend differentiation linearly to all functions
in order to use the ambient function space. On every differentiable
germ the value is independent of the extension.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B t s p C R r : ℝ}
    {x y : E m}
open Spherical Continuation Continuation.Radial

variable {n : ℕ} {a b d T : ℝ} {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ}

open LowerSpeed

theorem derivative_exists (x : ℝ) :
    ∃ D : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ {f : ℝ → ℝ} {a : ℝ}, HasDerivAt f a x → D f = a := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | DifferentiableAt ℝ f x}
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := differentiableAt_const _
      smul_mem' := fun c _ hf => hf.const_smul c }
  let d : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => deriv f.val x
      map_add' := fun f g => (f.prop.hasDerivAt.add g.prop.hasDerivAt).deriv
      map_smul' := fun c f => (f.prop.hasDerivAt.const_smul c).deriv }
  obtain ⟨D,hD⟩ := d.exists_extend
  refine ⟨D,fun {f a} hf => ?_⟩
  let g : S := ⟨f,hf.differentiableAt⟩
  exact (DFunLike.congr_fun hD g).trans hf.deriv

def D : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) := LinearMap.pi fun x => (derivative_exists x).choose

theorem D_apply {f : ℝ → ℝ} (h : HasDerivAt f a t) : D f t = a :=
  (derivative_exists t).choose_spec h

def circleOp {u : Directions n} (J : RoundDerivatives V t u) (i : Fin n) :
    (Directions n → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f r := f (Homotopy.circle u (J.e i) (J.tangent i) r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem D_circle {u : Directions n} (J : RoundDerivatives V t u) (i : Fin n) :
    D (circleOp J i (V t)) 0 = J.grad i ∧ D (D (circleOp J i (V t))) 0 = J.hess i := by
  obtain ⟨d,h₀,hd,hd'⟩ := J.spatial i
  have he : D (circleOp J i (V t)) =ᶠ[𝓝 (0:ℝ)] d := hd.mono fun _ hr => D_apply hr
  exact ⟨he.self_of_nhds.trans h₀,D_apply (hd'.congr_of_eventuallyEq he)⟩

variable {k : ℕ} {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ}
    {P : Bounds} {G : Graph W z I} {u : Directions n}

def lowerCoeff (q : CoordinateChange k P G l L t u) (j : Fin n) :=
  q.C j - q.p.A.μ * q.R j - (q.p.A.μ * q.p.A.f - q.p.A.F) * q.N j

def functional (q : CoordinateChange k P G l L t u) : (Directions n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ i, q.A i * D (D (circleOp q.J i f)) 0) +
    ∑ i, lowerCoeff q i * D (circleOp q.J i f) 0
  map_add' _ _ := by
    simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_add,Finset.mul_sum,mul_left_comm c]

theorem functional_apply (q : CoordinateChange k P G l L t u) :
    functional q (G.F k t) = q.spatial := by
  simp only [functional,LinearMap.coe_mk,AddHom.coe_mk,(D_circle q.J _).1,
    (D_circle q.J _).2,lowerCoeff,CoordinateChange.spatial]

theorem spatial_operator {J : Set ℝ}
    (h : ∀ t ∈ J, ∀ u, Nonempty (CoordinateChange k P G l L t u)) :
    ∃ A : ℝ → (Directions n → ℝ) →ₗ[ℝ] (Directions n → ℝ),
      ∀ t ∈ J, ∀ u, ∃ q : CoordinateChange k P G l L t u, A t (G.F k t) u = q.spatial := by
  classical
  let q := fun t (ht : t ∈ J) u => Classical.choice (h t ht u)
  refine ⟨fun t => if ht : t ∈ J then LinearMap.pi (fun u => functional (q t ht u)) else 0,?_⟩
  intro t ht u
  simp only [dite_eq_left ht]
  exact ⟨q t ht u,functional_apply _⟩

end ChristoffelMinkowski.Parabolic
