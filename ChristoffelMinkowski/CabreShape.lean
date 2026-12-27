module

public import ChristoffelMinkowski.CabreEvaluation

/-!
# Shape operator of the homogeneous extension of the radius

In the transported orthonormal frame the shape operator is affine
in the ambient Hessian. The factor ‖p‖² compensates for the homogeneity
of the second derivatives.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular

open Spherical Pinching TauCeti.PDE ChristoffelMinkowski.Parabolic
open RadialSlice FirstOrder

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
    {u y : Directions n} {p q v X N : Ambient n} {P : Continuation.Bounds}
    {a b : Fin n → Ambient n} {I : Set ℝ} {l L U B C K H β : ℝ}


def input (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (y : Directions n)
    (a : Fin n → Ambient n) (p : Ambient n) (Q : Form n) : Input n :=
  ((y.val,a),(coords (radius W z t) (directionOf p).val,‖p‖),Q)

abbrev axes (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (y : Directions n)
    (a : Fin n → Ambient n) (p : Ambient n) :=
  transport y.val (outer W z t (directionOf p)) a

abbrev factor (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (p : Ambient n) :=
  angle W z t (directionOf p) * ‖p‖^2 / radius W z t (directionOf p).val ^ 2

def frozen (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (y : Directions n)
    (a : Fin n → Ambient n) (p : Ambient n) (Q : Form n) :=
  evaluate (input W z t y a p Q)

def shape (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (y : Directions n)
    (a : Fin n → Ambient n) (p : Ambient n) :=
  frozen W z t y a p (Hess W z t p)

theorem axes_frame (g : Geometry k φ P W z t) (ha : Newton.Frame y.val a)
    (hp : p ∈ patch y) : Newton.Frame (outer W z t (directionOf p)) (axes W z t y a p) :=
  transport_frame ha (norm_eq_of_mem_sphere _)
    (transport_denominator (g.regular.angle _) (norm_eq_of_mem_sphere _) (near hp))

theorem frozen_eq (g : Geometry k φ P W z t) (y : Directions n)
    (a : Fin n → Ambient n) (p : Ambient n) (Q : Form n) (i j : Fin n) :
    let b := axes W z t y a p
    let u := directionOf p
    frozen W z t y a p Q i j =
      angle W z t u / radius W z t u.val * (⟪b i,b j⟫ - ⟪u.val,b i⟫ * ⟪u.val,b j⟫)
      - factor W z t p * Q (b i) (b j) := by
  have hn : Shape.normal (coords (radius W z t) (directionOf p).val) =
      outer W z t (directionOf p) := Shape.normal_at g.regular _ g.radii
  simp only [frozen,evaluate,input,hn]
  rfl

theorem frozen_sub (g : Geometry k φ P W z t) (y : Directions n)
    (a : Fin n → Ambient n) (p : Ambient n) (Q : Form n) :
    frozen W z t y a p Q - shape W z t y a p =
      factor W z t p • (inFrame (axes W z t y a p) (Hess W z t p) -
        inFrame (axes W z t y a p) Q) := by
  funext i j
  simp only [shape,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,frozen_eq g,inFrame]
  ring

theorem form_eq (g : Geometry k φ P W z t) (ha : Newton.Frame y.val a) (hp : p ∈ patch y)
    (i j : Fin n) :
    let b := axes W z t y a p
    shape W z t y a p i j = UnitGradient.form (Signed.N W t)
      ((W t).X (label W z t (directionOf p))) (b i) (b j) := by
  have hb := axes_frame g ha hp
  dsimp only [shape]
  rw [frozen_eq g,form_at g.regular g.solves (hb.normal i) (hb.normal j)]
  rw [hess_scale g.regular hp]
  have h₁ := positive hp
  have h₂ := g.regular.positive (directionOf p)
  simp only [factor,Hess,smul_apply,smul_eq_mul]
  field_simp

theorem admissible (g : Geometry k φ P W z t) (ha : Newton.Frame y.val a) (hp : p ∈ patch y) :
    shape W z t y a p ∈ cone P.ε n ∧
    matrixSpeed k (shape W z t y a p) = speedF k W t (label W z t (directionOf p)) := by
  have hh : shape W z t y a p = fun i j => UnitGradient.form (Signed.N W t)
      ((W t).X (label W z t (directionOf p))) (axes W z t y a p i) (axes W z t y a p j) :=
    funext fun i => funext fun j => form_eq g ha hp i j
  rw [hh]
  obtain ⟨R,hR⟩ := form_principal g.solves _ (axes_frame g ha hp)
  exact ⟨⟨R,_,hR,fun i => inv_pos.mp ((g.solves.radii _).1 i),g.pinching _⟩,
    hR.matrix.speed_eq k⟩

end ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular
