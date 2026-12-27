module

public import ChristoffelMinkowski.EndpointEvolutionHessian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-!
# Commutation of the time and space derivatives of the normal

We compute the components of the mixed derivative by differentiating
the unit normal identity and the tangential gradient of the velocity.
Symmetry of the second fundamental form for nonnegative times suffices
to interchange the two tangent indices.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Endpoint
open Continuation Pinching Evolution Motion

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {y : Directions n}
    (hd : Newton.Smooth (normalRoot k φ)) (hw : Time k φ W t)

namespace Spatial

variable (G : Spatial k φ W t y)

local notation "N₀" => G.N hd hw

theorem normal_component (i : Fin n) {V : Ambient n}
    (hV : HasDerivAt (fun r => normalTime W t ((G.D i).c r)) V 0) :
    ⟪V,(N₀).ν⟫ = G.A.κ i * (N₀).gradSpeed i := by
  have hz : HasDerivAt (fun r => ⟪normalTime W t ((G.D i).c r),
      normalCurve W (G.D i).c t r⟫) 0 0 :=
    (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => hw.perpendicular _)
  have he := (hV.inner ℝ (G.normal_vector hd hw i)).unique hz
  simp only [normalCurve, (G.D i).center, Normal.dν, real_inner_smul_right,
    G.velocity_at hd hw i] at he
  change ⟪V,normal W t y⟫ = _
  linarith

theorem tangent_component (i j : Fin n) {V : Ambient n}
    (hV : HasDerivAt (fun r => normalTime W t ((G.D j).c r)) V 0) :
    ⟪V,(N₀).e i⟫ = -(G.A.μ * G.anisotropyHessian i j - G.speedHessian i j) := by
  have hc := (((G.anisotropy_second hd hw i j).const_mul G.A.μ).sub
    (G.speed_second hw i j)).neg
  have he := (hV.inner ℝ (G.gauss j i)).unique <|
    hc.congr_of_eventuallyEq (G.velocity_pairing hd hw i j)
  simpa only [(G.D j).center,G.initial,real_inner_smul_right,hw.perpendicular,
    mul_zero,zero_add,add_zero] using! he

end Spatial

namespace Moving

variable {G : Spatial k φ W t y} (M : Moving G)

local notation "N₀" => G.N hd hw

def mixedNormal (i : Fin n) (s : ℝ) := ∑ m, M.H s i m • G.coord s m

def dt (i j : Fin n) := deriv (fun s => M.H s i j) t

theorem entries (i j : Fin n) : HasDerivAt (fun s => M.H s i j) (M.dt i j) t :=
  (M.differentiable i j).hasDerivAt

theorem initial_mixed (i : Fin n) : M.mixedNormal i t = (N₀).dν i := by
  simp only [mixedNormal, M.principal, G.initial_coord, h, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Normal.dν]
  rfl

include hw in
theorem interchange (i : Fin n) : ∃ V,
    HasDerivAt (M.mixedNormal i) V t ∧
    HasDerivAt (fun r => normalTime W t ((G.D i).c r)) V 0 := by
  obtain ⟨V,hV,hV'⟩ := G.mixed hw i
  have hdiff : DifferentiableAt ℝ (M.mixedNormal i) t := by
    refine DifferentiableAt.fun_sum fun j _ => (M.differentiable i j).smul ?_
    obtain ⟨_,h,_⟩ := Motion.mixed (G.embedding j)
    exact h.differentiableAt
  have he : M.mixedNormal i =ᶠ[𝓝[Ici 0] t] (fun s => G.shape s i) := by
    filter_upwards [M.geometric, G.differential hw i] with s h₁ h₂
    exact (h₁.2 i).unique h₂.2.2
  exact ⟨V,hdiff.hasDerivAt.congr_deriv (hw.agree hdiff.hasDerivAt hV he),hV'⟩

include hd hw in
theorem paired (i j : Fin n) {V U : Ambient n}
    (hV : HasDerivAt (M.mixedNormal i) V t) (hU : HasDerivAt (M.mixedNormal j) U t) :
    ⟪V,G.a j⟫ = ⟪U,G.a i⟫ := by
  have hh : (fun s => ⟪M.mixedNormal i s, G.coord s j⟫) =ᶠ[𝓝[Ici 0] t]
      fun s => ⟪M.mixedNormal j s,G.coord s i⟫ :=
    M.geometric.mono fun _ hs => hs.1.symmetric i j
  have he := hw.agree (hV.inner ℝ (G.velocity hd hw j))
    (hU.inner ℝ (G.velocity hd hw i)) hh
  have hz (a) : ⟪(N₀).dν a, (N₀).ν⟫ = 0 := by
    rw [real_inner_comm, Normal.dν, real_inner_smul_right, Normal.tangent, mul_zero]
  simp only [M.initial_mixed hd hw, G.initial_coord, inner_add_right, real_inner_smul_right, hz,
    mul_zero, zero_add, real_inner_comm ((N₀).dν i) ((N₀).dν j)] at he
  linarith

private theorem expand {B : Pinching.Frame n} (N : Normal B (Ambient n)) (v : Ambient n) :
    v = ⟪v,N.ν⟫ • N.ν + ∑ j, ⟪v,N.e j⟫ • N.e j := by
  have hv : ⟪N.ν,v - ⟪v,N.ν⟫ • N.ν⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,N.unit,mul_one,real_inner_comm,sub_self]
  have he := TemporalBasis.expand N.unit N.tangent N.orthogonal hv
  simp only [inner_sub_left,real_inner_smul_left,N.tangent,mul_zero,sub_zero] at he
  exact (sub_eq_iff_eq_add'.mp he)

theorem commute (i : Fin n) : HasDerivAt (M.mixedNormal i)
    ((G.A.κ i * (N₀).gradSpeed i) • (N₀).ν -
      ∑ j, (G.A.μ * G.anisotropyHessian i j - G.speedHessian i j) • (N₀).e j) t := by
  obtain ⟨V,hV,hV'⟩ := M.interchange hw i
  apply hV.congr_deriv
  have hh (j) : ⟪V,(N₀).e j⟫ = -(G.A.μ * G.anisotropyHessian i j - G.speedHessian i j) := by
    obtain ⟨U,hU,hU'⟩ := M.interchange hw j
    exact (M.paired hd hw _ _ hV hU).trans (G.tangent_component hd hw i j hU')
  refine (expand (N₀) V).trans ?_
  simp only [G.normal_component hd hw _ hV', hh, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

include hd hw in
/-- Equation (2.3) at any time, including the initial time. -/
theorem variation :
    Variation G.A M.dt G.speedHessian G.anisotropyHessian :=
  (N₀).variation G.initial_coord M.principal (G.velocity hd hw) M.entries (M.commute hd hw)

include hw in
theorem speed_time : HasDerivWithinAt (fun s => speedF k W s y)
    (∑ i, G.A.dF i * M.dt i i) (Ici 0) t := by
  have h : HasDerivAt M.H M.dt t := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (M.entries i)
  apply hw.right ((G.S hw).time M.principal h)
  exact M.geometric.mono fun _ hs => (hs.1.principal.speed_eq k).symm

end Moving

end ChristoffelMinkowski.Spherical.Endpoint
