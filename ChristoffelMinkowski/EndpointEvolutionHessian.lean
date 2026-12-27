module

public import ChristoffelMinkowski.EndpointEvolutionMotion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The scalar Hessians in Lemma 2.1

Along each geodesic we differentiate the speed, the anisotropy and the
support in the directions of a parallel frame. Differentiating once more
along the geodesic yields the covariant Hessians at the base point.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Endpoint.Spatial
open Continuation Pinching Evolution Motion

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {y : Directions n}
    (G : Spatial k φ W t y) (hd : Newton.Smooth (normalRoot k φ))
    (hw : Time k φ W t)

local notation "N₀" => G.N hd hw

def dSpeed (i j : Fin n) (r : ℝ) :=
  fderiv ℝ (matrixSpeed k) ((G.D j).W r) ((G.D j).U i r)

def dAnisotropy (i j : Fin n) (r : ℝ) :=
  fderiv ℝ (normalRoot k φ) (normal W t ((G.D j).c r)) (normalField G.D G.e i j r)

def dHeight (z : Ambient n) (i j : Fin n) (r : ℝ) :=
  ⟪G.e j r i, normal W t ((G.D j).c r)⟫ +
  ⟪(W t).X ((G.D j).c r) - z, normalField G.D G.e i j r⟫

def speedHessian (i j : Fin n) := deriv (G.dSpeed i j) 0

def anisotropyHessian (i j : Fin n) := deriv (G.dAnisotropy i j) 0

theorem spatial (j : Fin n) :
    HasDerivAt (G.D j).W (fun a b => G.A.T a b j) 0 := by
  rw [← (G.D j).gradient j]
  exact (G.D j).differential.self_of_nhds

include hw in
theorem matrix_smooth (j : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    DifferentiableAt ℝ (matrixSpeed k) ((G.D j).W r) := by
  have h₀ : ContDiffAt ℝ 1 (matrixSpeed k) ((G.D j).W 0) := by
    rw [(G.D j).principal]
    exact (matrixSpeed_smooth k (G.positive hw)).of_le (by simp)
  filter_upwards [(G.spatial j).continuousAt.eventually (h₀.eventually (by simp))] with r hr
  exact hr.differentiableAt one_ne_zero

include hw in
theorem speed_first (i : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    HasDerivAt (fun s => speedF k W t ((G.D i).c s)) (G.dSpeed i i r) r := by
  filter_upwards [(G.D i).differential, G.matrix_smooth hw i] with r hr hf
  refine (hf.hasFDerivAt.comp_hasDerivAt r hr).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  exact ((G.D i).spectral s).principal.speed_eq k |>.symm

include hw in
theorem speed_zero (i j : Fin n) : G.dSpeed i j 0 = gradF G.A i := by
  rw [dSpeed, (G.D j).principal, (G.D j).gradient, (G.S hw).first.fderiv, (G.S hw).diagonal]
  rfl

include hw in
theorem speed_second (i j : Fin n) :
    HasDerivAt (G.dSpeed i j) (G.speedHessian i j) 0 := by
  have hf : HasFDerivAt (fderiv ℝ (matrixSpeed k)) (G.S hw).D₂ ((G.D j).W 0) := by
    rw [(G.D j).principal]
    exact (G.S hw).second
  exact ((hf.comp_hasDerivAt 0 (G.spatial j)).clm_apply
    ((G.D j).hessian i)).differentiableAt.hasDerivAt

include hw in
theorem speed_hessian (i j : Fin n) : G.speedHessian i j =
    (∑ l, G.A.dF l * G.C.d₂ l l i j) + quadratic G.A i j :=
  (G.S hw).hessian G.C (W := fun j => (G.D j).W) (U := fun i j => (G.D j).U i)
    (fun j => (G.D j).principal) (fun i j => (G.D j).gradient i) G.spatial
    (fun i j => (G.D j).hessian i) (G.speed_second hw) i j

include hd in
theorem anisotropy_first (i : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    HasDerivAt (fun s => normalRoot k φ (normal W t ((G.D i).c s))) (G.dAnisotropy i i r) r := by
  filter_upwards [G.weingarten i] with r hr
  exact ((hd ((W t).ν ((G.D i).c r))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt r hr

include hd hw in
theorem anisotropy_second (i j : Fin n) :
    HasDerivAt (G.dAnisotropy i j) (G.anisotropyHessian i j) 0 := by
  have hf : DifferentiableAt ℝ (fderiv ℝ (normalRoot k φ)) (normalCurve W (G.D j).c t 0) :=
    ((hd ((W t).ν ((G.D j).c 0))).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)
  exact ((hf.hasFDerivAt.comp_hasDerivAt 0 (G.normal_vector hd hw j)).clm_apply
    (G.normal_second hd hw i j)).differentiableAt.hasDerivAt

theorem anisotropy_hessian : (N₀).HessianRule G.anisotropyHessian := by
  have hf := hd ((W t).ν y)
  exact (N₀).hessianRule_of_derivatives (f := normalRoot k φ)
    (ν := fun j => normalCurve W (G.D j).c t) (v := normalField G.D G.e)
    (fun j => by rw [normalCurve,(G.D j).center]; rfl)
    (G.normal_value hd hw) (G.normal_vector hd hw) (G.normal_second hd hw)
    (hf.differentiableAt (by simp)).hasFDerivAt
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    (fun a b => hf.isSymmSndFDerivAt (by simp) a b) (G.anisotropy_second hd hw)

theorem height_first (z : Ambient n) (i : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    HasDerivAt (fun s => height W z t ((G.D i).c s)) (G.dHeight z i i r) r := by
  filter_upwards [G.geodesic i, G.weingarten i] with r hr hs
  exact ((hr.sub_const z).inner ℝ hs).congr_deriv (add_comm _ _)

theorem height_zero (z : Ambient n) (i j : Fin n) :
    G.dHeight z i j 0 = G.A.κ i * ⟪(W t).X y - z,(N₀).e i⟫ := by
  have hn : normal W t y = (N₀).ν := rfl
  have he : G.a = (N₀).e := rfl
  rw [dHeight, G.initial, (G.D j).center, G.normal_value hd hw, hn, he, Normal.support_gradient]

theorem height_second (z : Ambient n) (i j : Fin n) :
    HasDerivAt (G.dHeight z i j) ((N₀).supportHessian ((W t).X y - z) i j) 0 := by
  have hr := (N₀).support_second (z := fun r => (W t).X ((G.D j).c r) - z)
    (ν := fun r => normal W t ((G.D j).c r)) (e := fun r => G.e j r i)
    (v := normalField G.D G.e i j) i j (by rw [(G.D j).center]; rfl)
    (by rw [G.initial]; rfl) (G.normal_value hd hw i j) ((G.tangent j).sub_const z)
    (G.gauss j i) (G.normal_vector hd hw j) (G.normal_second hd hw i j)
  simpa only [(G.D j).center] using! hr

include hd hw in
/-- Near the base point of the jth geodesic, a single transverse curve
in direction i realizes all three directional derivatives. -/
theorem transverse_derivatives (i j : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    ∃ c : ℝ → Directions n, c 0 = (G.D j).c r ∧
      ContDiffAt ℝ 2 (positionCurve W c).uncurry (t,0) ∧
      HasDerivAt (positionCurve W c t) (G.e j r i) 0 ∧
      HasDerivAt (normalCurve W c t) (normalField G.D G.e i j r) 0 ∧
      HasDerivAt (fun q => speedF k W t (c q)) (G.dSpeed i j r) 0 ∧
      HasDerivAt (fun q => normalRoot k φ (normal W t (c q))) (G.dAnisotropy i j r) 0 ∧
      ∀ z, HasDerivAt (fun q => height W z t (c q)) (G.dHeight z i j r) 0 := by
  filter_upwards [G.transverse i j, G.matrix_smooth hw j] with r hr hF
  obtain ⟨c,H,hc,hH,hX,hv,hV,hU,hp⟩ := hr
  refine ⟨c,hc,hX,hv,hV,?_,?_,?_⟩
  · have hh : DifferentiableAt ℝ (matrixSpeed k) (H 0) := by rw [hH]; exact hF
    have hu := hh.hasFDerivAt.comp_hasDerivAt 0 hU
    rw [hH] at hu
    exact hu.congr_of_eventuallyEq (hp.mono fun _ h => (h.speed_eq k).symm)
  · have hn : DifferentiableAt ℝ (normalRoot k φ) (normalCurve W c t 0) :=
      (hd ((W t).ν (c 0))).differentiableAt (by simp)
    have hu := hn.hasFDerivAt.comp_hasDerivAt 0 hV
    simpa only [normalCurve,hc] using! hu
  · intro z
    apply ((hv.sub_const z).inner ℝ hV).congr_deriv
    rw [add_comm]
    simp only [dHeight,normalCurve,positionCurve,hc]

include hd hw in
/-- Pair the time derivative of the normal with a parallel tangent vector
and use the transverse derivative of the velocity. -/
theorem velocity_pairing (i j : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    ⟪normalTime W t ((G.D j).c r), G.e j r i⟫ =
      -(G.A.μ * G.dAnisotropy i j r - G.dSpeed i j r) := by
  filter_upwards [G.transverse_derivatives hd hw i j] with r hr
  obtain ⟨c,hc,hX,hv,hV,hF,hf,_⟩ := hr
  have hs : HasDerivAt (fun q => signed k φ W t (c q))
      (G.A.μ * G.dAnisotropy i j r - G.dSpeed i j r) 0 :=
    (hf.const_mul G.A.μ).sub hF
  have hg := hw.normal_gradient hX hv hV hs
  rwa [hc] at hg

end ChristoffelMinkowski.Spherical.Endpoint.Spatial
