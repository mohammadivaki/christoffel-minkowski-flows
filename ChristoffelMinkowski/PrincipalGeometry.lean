module

public import ChristoffelMinkowski.MovingFrame
public import ChristoffelMinkowski.SpatialData
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-!
# Principal coordinates along the embedding

The local data specify the principal frame, the covariant derivatives
of the second fundamental form, and parameter curves. The speed and
both of its matrix derivatives come from (1.8). The equation of motion
determines the time derivative of each coordinate vector.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation Pinching Evolution Motion

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {T t : ℝ} {y : Directions n}

structure PrincipalFields (n : ℕ) where
  e : ℝ → Directions n → Fin n → Ambient n
  T : ℝ → Directions n → Fin n → Fin n → Fin n → ℝ

namespace PrincipalFields

def frame (P : PrincipalFields n) (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n)
    (t : ℝ) (y : Directions n) : Frame n :=
  principalFrame k ((W t).κ y) (multiplierAt k φ W t) (normalRoot k φ (normal W t y))
    (fun i => fderiv ℝ (fderiv ℝ (normalRoot k φ)) (normal W t y) (P.e t y i) (P.e t y i))
    (P.T t y)

/-- Along each geodesic, a transverse parameter curve realizes the
corresponding first derivative of the shape operator. -/
def Transverse (W : ℝ → Slice n) (t : ℝ) (z : Directions n)
    (v w : Ambient n) (M U : Entries n) : Prop :=
  ∃ (c : ℝ → Directions n) (H : ℝ → Entries n),
    c 0 = z ∧ H 0 = M ∧ ContDiffAt ℝ 2 (positionCurve W c).uncurry (t,0) ∧
    HasDerivAt (positionCurve W c t) v 0 ∧ HasDerivAt (normalCurve W c t) w 0 ∧
    HasDerivAt H U 0 ∧ ∀ᶠ r in 𝓝 (0 : ℝ), PrincipalMatrix ((W t).κ (c r)) (H r)

/-- Spatial curves carry parallel orthonormal frames. For the time
derivative we use the parameter curves with their labels held fixed. -/
structure Chart (P : PrincipalFields n) (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n)
    (t : ℝ) (y : Directions n) where
  orthogonal : ∀ i j, ⟪P.e t y i, P.e t y j⟫ = if i = j then 1 else 0
  C : Covariant (P.frame k φ W t y)
  D : ∀ j, SpatialCurve (P.frame k φ W) t y C j
  e : Fin n → ℝ → Fin n → Ambient n
  initial : ∀ j, e j 0 = P.e t y
  gauss : ∀ j i, HasDerivAt (fun r => e j r i)
    ((-h (P.frame k φ W t y) i j) • normal W t y) 0
  geodesic : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (positionCurve W (D i).c t) (e i r i) r
  weingarten : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ),
    HasDerivAt (normalCurve W (D i).c t) (normalField D e i i r) r
  transverse : ∀ i j, ∀ᶠ r in 𝓝 (0 : ℝ), Transverse W t ((D j).c r) (e j r i)
    (normalField D e i j r) ((D j).W r) ((D j).U i r)
  embedding : ∀ i, ContDiffAt ℝ 2 (positionCurve W (D i).c).uncurry (t,0)
  gaussMap : ∀ i, ContDiffAt ℝ 2 (normalCurve W (D i).c).uncurry (t,0)
  H : ℝ → Entries n
  principal : H t = h (P.frame k φ W t y)
  differentiable : ∀ i j, DifferentiableAt ℝ (fun s => H s i j) t
  moving : ∀ᶠ s in 𝓝 t,
    MovingBasis ((W s).κ y) (H s) (fun i => deriv (positionCurve W (D i).c s) 0) ∧
    ∀ i, HasDerivAt (normalCurve W (D i).c s)
      (∑ j, H s i j • deriv (positionCurve W (D j).c s) 0) 0

namespace Chart

variable {P : PrincipalFields n} (G : P.Chart k φ W t y)
    (hd : WeakLimit.StrictData (area n) k φ) (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T)

local notation "A" => P.frame k φ W t y

def basis (s : ℝ) (i : Fin n) := deriv (positionCurve W (G.D i).c s) 0

theorem tangent (i : Fin n) :
    HasDerivAt (positionCurve W (G.D i).c t) (P.e t y i) 0 := by
  simpa only [G.initial] using (G.geodesic i).self_of_nhds

theorem basis_initial : G.basis t = P.e t y := funext fun i => (G.tangent i).deriv

include hw ht in
theorem orthogonal_normal : ∀ᶠ s in 𝓝 t, ∀ i, ⟪normal W s y, G.basis s i⟫ = 0 := by
  refine eventually_all.mpr fun i => ?_
  have hs : ContDiffAt ℝ 1 (positionCurve W (G.D i).c).uncurry (t,0) :=
    (G.embedding i).of_le (by norm_num)
  have hnear : Tendsto (fun s : ℝ => (s,(0 : ℝ))) (𝓝 t) (𝓝 (t,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hnear.eventually (hs.eventually (by simp)), Ioo_mem_nhds ht.1 ht.2] with s hsm hst
  have hc : ContDiffAt ℝ 1 (positionCurve W (G.D i).c s) 0 :=
    hsm.comp (f := fun r => (s,r)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  simpa only [basis, (G.D i).center] using Motion.tangent (hw s (Ioo_subset_Ico_self hst))
    (c := (G.D i).c) (hc.differentiableAt one_ne_zero).hasDerivAt

include hw ht in
theorem positive (i : Fin n) : 0 < (A).κ i :=
  inv_pos.mp (((hw t (Ioo_subset_Ico_self ht)).radii y).1 i)

def N (G : P.Chart k φ W t y) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T) : Normal (A) (Ambient n) where
  ν := normal W t y
  e := P.e t y
  unit := by simp [normal]
  tangent := by
    have hh := (G.orthogonal_normal hw ht).self_of_nhds
    rwa [G.basis_initial] at hh
  orthogonal := G.orthogonal
  g := fderiv ℝ (normalRoot k φ) (normal W t y)
  Q := fderiv ℝ (fderiv ℝ (normalRoot k φ)) (normal W t y)
  radial := by
    refine radial_eq_zero ((normalRoot_smooth hd ((W t).ν y)).differentiableAt
      (by simp)).hasFDerivAt ?_
    intro r hr
    simp [normalRoot, norm_smul, smul_smul, Real.norm_eq_abs, abs_of_pos hr, hr.ne']
  diagonal := fun _ => rfl

local notation "N₀" => G.N hd hw ht

theorem normal_value (i j : Fin n) :
    normalField G.D G.e i j 0 = (N₀).dν i := by
  simp only [normalField, (G.D j).principal, G.initial, h, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Normal.dν]
  rfl

theorem normal_vector (i : Fin n) :
    HasDerivAt (normalCurve W (G.D i).c t) ((N₀).dν i) 0 := by
  rw [← G.normal_value hd hw ht i i]
  exact (G.weingarten i).self_of_nhds

def speedDerivatives (P : PrincipalFields n) (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T)
    (y : Directions n) : SpeedDerivatives (P.frame k φ W t y) (matrixSpeed k) :=
  matrixSpeed_derivatives k _ _ _ _ _ (positive (P := P) (y := y) hw ht)

theorem speed_gradient (i : Fin n) : HasDerivAt
    (fun r => signed k φ W t ((G.D i).c r)) ((N₀).gradSpeed i) 0 := by
  let S := speedDerivatives P hw ht y
  have hh : ∀ᶠ r in 𝓝 (0 : ℝ), PrincipalMatrix
      ((W t).κ ((G.D i).c r)) ((G.D i).W r) :=
    Eventually.of_forall fun r => ((G.D i).spectral r).principal
  have hf : DifferentiableAt ℝ (matrixSpeed k) ((G.D i).W 0) := by
    rw [(G.D i).principal]
    exact S.first.differentiableAt
  have h₁ := signed_derivative hd hh (G.D i).differential.self_of_nhds
    (G.normal_vector hd hw ht i) hf
  apply h₁.congr_deriv
  rw [(G.D i).center, (G.D i).principal, (G.D i).gradient, S.first.fderiv, S.diagonal]
  rfl

theorem velocity (i : Fin n) :
    HasDerivAt (fun s => G.basis s i)
      ((N₀).gradSpeed i • (N₀).ν + ((A).μ * (A).f - (A).F) • (N₀).dν i) t := by
  have hh := time_tangent (hw t (Ioo_subset_Ico_self ht)) (G.embedding i)
    (G.normal_vector hd hw ht i) (G.speed_gradient hd hw ht i)
  rw [(G.D i).center] at hh
  exact hh

def temporal (G : P.Chart k φ W t y) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T) :
    TemporalCurve (P.frame k φ W) t y (G.N hd hw ht) where
  e := G.basis
  W := G.H
  dt i j := deriv (fun s => G.H s i j) t
  initial := G.basis_initial
  principal := G.principal
  differential := fun i j => (G.differentiable i j).hasDerivAt
  velocity := G.velocity hd hw ht
  spectral := G.moving.mono fun _ hs => ⟨hs.1.trace, hs.1.components⟩

/-- Smoothness near the central parameter allows the order of the two
derivatives of the normal to be exchanged. -/
theorem normal_time_near (i : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    DifferentiableAt ℝ (fun s => normal W s ((G.D i).c r)) t := by
  have hn : ContDiffAt ℝ 1 (normalCurve W (G.D i).c).uncurry (t,0) :=
    (G.gaussMap i).of_le (by norm_num)
  have he : Tendsto (fun r : ℝ => (t,r)) (𝓝 0) (𝓝 (t,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [he.eventually (hn.eventually (by simp))] with r hr
  exact (hr.comp (f := fun s => (s,r)) t
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero

include G in
theorem differentiable_normal (hn : 0 < n) :
    DifferentiableAt ℝ (fun s => normal W s y) t := by
  let i : Fin n := ⟨0, hn⟩
  have hh := (G.normal_time_near i).self_of_nhds
  rwa [(G.D i).center] at hh

def normalVelocity (W : ℝ → Slice n) (t : ℝ) (y : Directions n) :=
  deriv (fun s => normal W s y) t

def mixedNormal (i : Fin n) (s : ℝ) := ∑ m, G.H s i m • G.basis s m

theorem interchange (i : Fin n) : ∃ V,
    HasDerivAt (G.mixedNormal i) V t ∧
    HasDerivAt (fun r => normalVelocity W t ((G.D i).c r)) V 0 := by
  obtain ⟨V,hV,hV'⟩ := Motion.mixed (G.gaussMap i)
  exact ⟨V,hV.congr_of_eventuallyEq (G.moving.mono fun s hs => (hs.2 i).deriv.symm),hV'⟩

theorem mixed_initial (i : Fin n) : G.mixedNormal i t = (N₀).dν i := by
  simp only [mixedNormal, G.principal, G.basis_initial, h, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Normal.dν]
  rfl

theorem perpendicular (i : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    ⟪normalVelocity W t ((G.D i).c r), normal W t ((G.D i).c r)⟫ = 0 := by
  filter_upwards [G.normal_time_near i] with r hr
  let z := (G.D i).c r
  have hh : HasDerivAt (fun s => ⟪normal W s z, normal W s z⟫) 0 t := by
    refine (hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq <| Eventually.of_forall fun s => ?_
    simp [normal]
  have he := (hr.hasDerivAt.inner ℝ hr.hasDerivAt).unique hh
  rw [real_inner_comm] at he
  unfold normalVelocity
  linarith

def component (i j : Fin n) (r : ℝ) :=
  multiplierAt k φ W t * fderiv ℝ (normalRoot k φ) (normal W t ((G.D j).c r))
    (normalField G.D G.e i j r) - fderiv ℝ (matrixSpeed k) ((G.D j).W r) ((G.D j).U i r)

include hd hw ht in
theorem velocity_pairing (i j : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    ⟪normalVelocity W t ((G.D j).c r), G.e j r i⟫ = -G.component i j r := by
  have h₀ : ContDiffAt ℝ 1 (matrixSpeed k) ((G.D j).W 0) := by
    rw [(G.D j).principal]
    exact (matrixSpeed_smooth k (positive (P := P) (y := y) hw ht)).of_le (by simp)
  have he := (G.D j).differential.self_of_nhds.continuousAt.eventually (h₀.eventually (by simp))
  filter_upwards [G.transverse i j, G.normal_time_near j, he] with r hr hn hF
  obtain ⟨c,H,hc,hH,hX,hv,hV,hU,hp⟩ := hr
  have hh : DifferentiableAt ℝ (matrixSpeed k) (H 0) := by
    rw [hH]; exact hF.differentiableAt one_ne_zero
  have hs := signed_derivative hd hp hU hV hh
  rw [← hc] at hn
  have hg := normal_gradient hw ht hX hn hv hV hs
  rw [hc, hH] at hg
  exact hg

theorem velocity_at (i : Fin n) : ⟪normalVelocity W t y, (N₀).e i⟫ = -(N₀).gradSpeed i := by
  have hn := (G.normal_time_near i).self_of_nhds
  have hh := normal_gradient hw ht (G.embedding i) hn (G.tangent i) (G.normal_vector hd hw ht i)
    (G.speed_gradient hd hw ht i)
  rw [(G.D i).center] at hh
  exact hh

theorem normal_derivative (i j : Fin n) :
    HasDerivAt (normalField G.D G.e i j) ((N₀).d₂ν i j) 0 := by
  apply (N₀).normal_second i j (G.initial j) (G.D j).principal (G.gauss j)
  intro m
  have he := hasDerivAt_pi.mp (hasDerivAt_pi.mp (G.D j).differential.self_of_nhds i) m
  rwa [(G.D j).gradient] at he

include hd hw ht in
theorem component_derivative (i j : Fin n) :
    HasDerivAt (G.component i j)
      ((A).μ * secondAnisotropy (normalRoot k φ) (normal W t) G.D G.e i j -
        secondSpeed (matrixSpeed k) G.D i j) 0 := by
  have hF : DifferentiableAt ℝ (fderiv ℝ (matrixSpeed k)) ((G.D j).W 0) := by
    rw [(G.D j).principal]
    exact (speedDerivatives P hw ht y).second.differentiableAt
  have hf : DifferentiableAt ℝ (fderiv ℝ (normalRoot k φ)) (normalCurve W (G.D j).c t 0) :=
    ((normalRoot_smooth hd ((W t).ν ((G.D j).c 0))).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)
  have hb := ((hf.hasFDerivAt.comp_hasDerivAt 0 (G.normal_vector hd hw ht j)).clm_apply
    (G.normal_derivative hd hw ht i j)).differentiableAt.hasDerivAt
  have hB := ((hF.hasFDerivAt.comp_hasDerivAt 0 (G.D j).differential.self_of_nhds).clm_apply
    ((G.D j).hessian i)).differentiableAt.hasDerivAt
  exact (hb.const_mul (A).μ).sub hB

end Chart
end PrincipalFields
end ChristoffelMinkowski.Spherical
