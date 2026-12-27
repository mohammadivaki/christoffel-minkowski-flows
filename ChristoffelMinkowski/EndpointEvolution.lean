module

public import ChristoffelMinkowski.EndpointEvolutionMixed

/-!
# Lemma 2.1 on the entire interval of existence

We choose principal coordinates at the given time and hold the labels
fixed when differentiating in time. We take right derivatives at time
zero. The evolution equations are independent of values at negative times.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation Pinching Evolution Motion

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {T t : ℝ} {y : Directions n}

namespace Endpoint

namespace Spatial

variable (G : Spatial k φ W t y)

/-- Components of the spherical gradient and Hessian of the anisotropy
in the principal frame, using the degree zero extension of f. -/
def grad (i : Fin n) :=
  fderiv ℝ (normalRoot k φ) (normal W t y) (G.a i)

def hess (i j : Fin n) :=
  fderiv ℝ (fderiv ℝ (normalRoot k φ)) (normal W t y) (G.a i) (G.a j)

def heightHessian (z : Ambient n) (i j : Fin n) := deriv (G.dHeight z i j) 0

def gradSpeed (i : Fin n) := G.A.μ * (G.A.κ i * G.grad i) - gradF G.A i

def metric (s : ℝ) (i j : Fin n) := ⟪G.coord s i,G.coord s j⟫

variable (hd : Newton.Smooth (normalRoot k φ)) (hw : Time k φ W t)

theorem gradSpeed_eq (i : Fin n) : G.gradSpeed i = (G.N hd hw).gradSpeed i := by
  rw [Normal.gradSpeed, Normal.dν, map_smul, smul_eq_mul]
  rfl

theorem heightHessian_eq (z : Ambient n) :
    G.heightHessian z = (G.N hd hw).supportHessian ((W t).X y - z) :=
  funext fun i => funext fun j => (G.height_second hd hw z i j).deriv

include hw in
theorem euler (hk : 0 < k) (hkn : k ≤ n) : Euler G.A :=
  euler_of_curvatureSpeed G.A hk hkn (G.positive hw) rfl (fun _ => rfl)

include hd hw in
theorem support_time (z : Ambient n) :
    HasDerivWithinAt (fun s => height W z s y)
      (G.A.μ * G.A.f - G.A.F - ∑ m, G.gradSpeed m * ⟪(W t).X y - z,G.a m⟫) (Ici 0) t := by
  simp_rw [G.gradSpeed_eq hd hw]
  apply hw.right ((G.N hd hw).support_time (hw.extension y)
    ((position hw.solves y).sub_const z) (G.velocity_normal hd hw))
  filter_upwards [hw.same y] with s hs
  exact congrArg (fun u => ⟪(W s).X y - z,u⟫) hs

include hd hw in
/-- Equation (2.2), with no restriction on the fixed center. -/
theorem support (hk : 0 < k) (hkn : k ≤ n) (z : Ambient n) :
    L G.A (derivWithin (fun s => height W z s y) (Ici 0) t) (G.heightHessian z) =
      traceSquare G.A * height W z t y - 2 * G.A.F +
      G.A.μ * (G.A.f - ∑ m, ⟪(W t).X y - z,G.a m⟫ * G.grad m * G.A.κ m) := by
  have hh := (G.N hd hw).support G.C (G.euler hw hk hkn) (hw.extension y)
    ((position hw.solves y).sub_const z) (G.velocity_normal hd hw)
  rw [((G.N hd hw).support_time (hw.extension y)
    ((position hw.solves y).sub_const z) (G.velocity_normal hd hw)).deriv,
      hw.extension y] at hh
  rw [(G.support_time hd hw z).derivWithin (uniqueDiffOn_Ici 0 t hw.nonnegative),
    G.heightHessian_eq hd hw]
  simp_rw [G.gradSpeed_eq hd hw]
  exact hh

end Spatial

/-- All four evolution equations of Lemma 2.1 in the same frame.
Here H is the mixed Weingarten matrix in the moving coordinates.
We include the time derivatives of the normal and H from the proof
of (2.3) and (2.4). -/
structure Equations (G : Spatial k φ W t y) (M : Moving G) : Prop where
  normal_time : HasDerivWithinAt (fun s => normal W s y)
    (-(∑ m, G.gradSpeed m • G.a m)) (Ici 0) t
  metric : ∀ i j, HasDerivWithinAt (fun s => G.metric s i j)
    (2 * (G.A.μ * G.A.f - G.A.F) * h G.A i j) (Ici 0) t
  variation : ∀ i j, HasDerivWithinAt (fun s => M.H s i j)
    (-(G.A.μ * G.anisotropyHessian i j - G.speedHessian i j)
      - (G.A.μ * G.A.f - G.A.F) * h₂ G.A i j) (Ici 0) t
  weingarten : ∀ i j,
    L G.A (derivWithin (fun s => M.H s i j) (Ici 0) t) (G.C.d₂ i j) =
      traceSquare G.A * h G.A i j - G.A.μ * G.A.f * h₂ G.A i j +
      quadratic G.A i j - G.A.μ * (G.hess i j * G.A.κ i * G.A.κ j) -
      G.A.μ * (∑ m, G.grad m * G.A.T i j m)
  speed_time : HasDerivWithinAt (fun s => speedF k W s y)
    (∑ i, G.A.dF i * derivWithin (fun s => M.H s i i) (Ici 0) t) (Ici 0) t
  curvature : L G.A (derivWithin (fun s => speedF k W s y) (Ici 0) t) G.speedHessian =
      traceSquare G.A * G.A.F - G.A.μ * traceSquare G.A * G.A.f -
      G.A.μ * (∑ i, G.A.dF i * G.hess i i * (G.A.κ i)^2) -
      G.A.μ * (∑ m, gradF G.A m * G.grad m)
  support_time : ∀ z, HasDerivWithinAt (fun s => height W z s y)
    (G.A.μ * G.A.f - G.A.F - ∑ m, G.gradSpeed m * ⟪(W t).X y - z,G.a m⟫) (Ici 0) t
  support : ∀ z, L G.A (derivWithin (fun s => height W z s y) (Ici 0) t) (G.heightHessian z) =
      traceSquare G.A * height W z t y - 2 * G.A.F +
      G.A.μ * (G.A.f - ∑ m, ⟪(W t).X y - z,G.a m⟫ * G.grad m * G.A.κ m)

/-- The identities hold for every compatible principal frame and every
differentiable extension of the geometric matrix. -/
theorem equations (hk : 0 < k) (hkn : k ≤ n) (hd : Newton.Smooth (normalRoot k φ))
    (hw : Time k φ W t) (G : Spatial k φ W t y) (M : Moving G) : Equations G M := by
  have hv := M.variation hd hw
  have hh := G.anisotropy_hessian hd hw
  have he (i j) : derivWithin (fun s => M.H s i j) (Ici 0) t = M.dt i j :=
    (M.entries i j).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t hw.nonnegative)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, G.support_time hd hw, G.support hd hw hk hkn⟩
  · simp_rw [G.gradSpeed_eq hd hw]
    exact hw.right (G.velocity_normal hd hw) (hw.same y)
  · intro i j
    exact ((G.N hd hw).metric G.initial_coord (G.velocity hd hw) i j).hasDerivWithinAt
  · intro i j
    rw [← hv i j]
    exact (M.entries i j).hasDerivWithinAt
  · intro i j
    rw [he]
    exact (G.N hd hw).weingarten G.C (G.euler hw hk hkn) hv (G.speed_hessian hw) hh i j
  · simp_rw [he]
    exact M.speed_time hw
  · exact (G.N hd hw).curvature G.C hv hh
      ((M.speed_time hw).derivWithin (uniqueDiffOn_Ici 0 t hw.nonnegative))

end Endpoint

/-- Lemma 2.1, including the initial time. For every time and every
label, the equations for the metric, the mixed Weingarten tensor,
F and the support relative to any fixed center hold in the same frame. -/
theorem lemma_2_1_of_smooth_root (hk : 0 < k) (hkn : k ≤ n) (hd : Newton.Smooth (normalRoot k φ))
    (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ico 0 T) (y : Directions n) :
    ∃ (G : Endpoint.Spatial k φ W t y) (M : Endpoint.Moving G), Endpoint.Equations G M := by
  have h := Endpoint.Time.of_interval hw ht
  obtain ⟨G⟩ := Endpoint.spatial_exists h.solves y
  obtain ⟨M⟩ := Endpoint.moving_exists G h
  exact ⟨G,M,Endpoint.equations hk hkn hd h G M⟩

/-- Specialization of Lemma 2.1 to the prescribed data of Theorem 1.1. -/
theorem lemma_2_1 (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ico 0 T) (y : Directions n) :
    ∃ (G : Endpoint.Spatial k φ W t y) (M : Endpoint.Moving G), Endpoint.Equations G M :=
  lemma_2_1_of_smooth_root hk hkn (normalRoot_smooth hd) hw ht y

/-- At time zero all time derivatives in Lemma 2.1 are right derivatives. -/
theorem lemma_2_1_initial (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hT : 0 < T)
    (hw : SolvesOn k φ W 0 T) (y : Directions n) :
    ∃ (G : Endpoint.Spatial k φ W 0 y) (M : Endpoint.Moving G), Endpoint.Equations G M :=
  lemma_2_1 hk hkn hd hw ⟨le_rfl,hT⟩ y

end ChristoffelMinkowski.Spherical
