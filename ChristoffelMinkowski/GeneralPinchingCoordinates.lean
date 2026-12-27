module

public import ChristoffelMinkowski.GeneralPinchingUniform
public import ChristoffelMinkowski.SpectralDecomposition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Principal frames for an arbitrary curvature speed

We use the same local variations as in the proof of Proposition 3.1.
Only the matrix speed and the anisotropy are now arbitrary functions.
The mixed Weingarten variation and both Hessian formulas follow by
differentiation, independently of the sign of the global multiplier.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Pinching

open Evolution

variable {n : ℕ} {X : Type*} {A : ℝ → X → Frame n} {t T ε δ : ℝ} {x : X} {i : Fin n}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {ν : X → E} {F : Entries n → ℝ}

/-- Normal derivatives at the chosen point and the identity commuting
the time and space derivatives of the normal. The spatial and temporal
curves contain the differential data of the Weingarten tensor. -/
structure GeneralCoordinates (A : ℝ → X → Frame n) (t : ℝ) (x : X)
    (F : Entries n → ℝ) (f : E → ℝ) (ν : X → E) where
  N : Normal (A t x) E
  C : Covariant (A t x)
  S : SpeedDerivatives (A t x) F
  speed : (A t x).F = F (h (A t x))
  normal : ν x = N.ν
  value : (A t x).f = f N.ν
  gradient : fderiv ℝ f N.ν = N.g
  hessian : fderiv ℝ (fderiv ℝ f) N.ν = N.Q
  D : ∀ j, SpatialCurve A t x C j
  e : Fin n → ℝ → Fin n → E
  initial : ∀ j, e j 0 = N.e
  weingarten : ∀ j, HasDerivAt (fun r => ν ((D j).c r)) (N.dν j) 0
  gauss : ∀ j m, HasDerivAt (fun r => e j r m) ((-h (A t x) m j) • N.ν) 0
  G : TemporalCurve A t x N
  commute : ∀ i, HasDerivAt (fun r => ∑ j, G.W r i j • G.e r j)
    (((A t x).κ i * N.gradSpeed i) • N.ν -
      ∑ j, ((A t x).μ * secondAnisotropy f ν D e i j - secondSpeed F D i j) • N.e j) t

/-- The frames of (1.8) furnish these data by forgetting the formula
for the quotient speed. -/
def Coordinates.general {k : ℕ} {z : X → E} (P : Coordinates k A t x f z ν) :
    GeneralCoordinates A t x P.F f ν :=
  ⟨P.N, P.C, P.S, P.speed, P.normal, P.value, P.gradient, P.hessian, P.D,
    P.e, P.initial, P.weingarten, P.gauss, P.G, P.commute⟩

namespace GeneralCoordinates

variable (P : GeneralCoordinates A t x F f ν)

theorem spatial (j : Fin n) :
    HasDerivAt (P.D j).W (fun a b => (A t x).T a b j) 0 := by
  rw [← (P.D j).gradient j]
  exact (P.D j).differential.self_of_nhds

include P in
theorem symmetric (p q m : Fin n) : (A t x).T p q m = (A t x).T q p m := by
  have hh := hasDerivAt_pi.mp (hasDerivAt_pi.mp (P.spatial m) p) q
  have hh' := hasDerivAt_pi.mp (hasDerivAt_pi.mp (P.spatial m) q) p
  apply hh.unique
  exact hh'.congr_of_eventuallyEq <| Eventually.of_forall fun r =>
    ((P.D m).spectral r).symmetric p q

theorem speed_hessian (i j : Fin n) : secondSpeed F P.D i j =
    (∑ l, (A t x).dF l * P.C.d₂ l l i j) + quadratic (A t x) i j := by
  refine P.S.hessian P.C (W := fun j => (P.D j).W) (U := fun i j => (P.D j).U i)
    (fun j => (P.D j).principal) (fun i j => (P.D j).gradient i) P.spatial
    (fun i j => (P.D j).hessian i) (fun i j => ?_) i j
  have hd : HasFDerivAt (fderiv ℝ F) P.S.D₂ ((P.D j).W 0) := by
    rw [(P.D j).principal]
    exact P.S.second
  exact ((hd.comp_hasDerivAt 0 (P.spatial j)).clm_apply
    ((P.D j).hessian i)).differentiableAt.hasDerivAt

private theorem normal_value (i j : Fin n) : normalField P.D P.e i j 0 = P.N.dν i := by
  simp only [normalField, (P.D j).principal, P.initial, h, ite_smul, zero_smul, sum_ite_eq,
    Finset.mem_univ, ite_true, Normal.dν]

private theorem normal_derivative (i j : Fin n) :
    HasDerivAt (normalField P.D P.e i j) (P.N.d₂ν i j) 0 :=
  P.N.normal_second i j (P.initial j) (P.D j).principal (P.gauss j)
    (fun m => hasDerivAt_pi.mp (hasDerivAt_pi.mp (P.spatial j) i) m)

set_option maxHeartbeats 600000 in
theorem anisotropy_hessian (hf : ContDiffAt ℝ 2 f (ν x)) :
    P.N.HessianRule (secondAnisotropy f ν P.D P.e) := by
  rw [P.normal] at hf
  have hQ : HasFDerivAt (fderiv ℝ f) P.N.Q P.N.ν := by
    rw [← P.hessian]
    exact ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hs (a b) : P.N.Q a b = P.N.Q b a := by
    rw [← P.hessian]
    exact hf.isSymmSndFDerivAt (by simp) a b
  intro i j
  have hn : ν ((P.D j).c 0) = P.N.ν := by rw [(P.D j).center, P.normal]
  have hd : HasFDerivAt (fderiv ℝ f) P.N.Q (ν ((P.D j).c 0)) := by rw [hn]; exact hQ
  have h := (hd.comp_hasDerivAt 0 (P.weingarten j)).clm_apply (P.normal_derivative i j)
  change deriv (fun r => (fderiv ℝ f ∘ (fun r => ν ((P.D j).c r))) r
    (normalField P.D P.e i j r)) 0 = _
  rw [h.deriv, P.normal_value, Function.comp_apply, hn, P.gradient, hs (P.N.dν j) (P.N.dν i)]

def evolution (hf : ContDiffAt ℝ 2 f (ν x)) : TensorEvolution A t x E where
  N := P.N
  C := P.C
  G := P.G
  D := P.D
  B := secondSpeed F P.D
  b := secondAnisotropy f ν P.D P.e
  variation := P.N.variation P.G.initial P.G.principal P.G.velocity P.G.differential P.commute
  speed_hessian := P.speed_hessian
  anisotropy_hessian := P.anisotropy_hessian hf

end GeneralCoordinates
end ChristoffelMinkowski.Pinching

