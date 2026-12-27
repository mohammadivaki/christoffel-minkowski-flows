module

public import ChristoffelMinkowski.PrincipalGeometry
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-!
# Commuting the normal derivatives in Lemma 2.1

Differentiate the tangency identity in time, then in a spatial direction.
The normal component follows from the unit-length constraint. Symmetry of
the second fundamental form in the moving basis interchanges the remaining
two indices.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical.PrincipalFields.Chart
open Continuation Pinching Evolution Motion

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {T t : ℝ} {y : Directions n}
    {P : PrincipalFields n} (G : P.Chart k φ W t y)
    (hd : WeakLimit.StrictData (area n) k φ) (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T)

local notation "A" => P.frame k φ W t y
local notation "N₀" => G.N hd hw ht

private theorem expand {B : Pinching.Frame n} (N : Normal B (Ambient n)) (v : Ambient n) :
    v = ⟪v,N.ν⟫ • N.ν + ∑ j, ⟪v,N.e j⟫ • N.e j := by
  let a : Fin (n+1) → Ambient n := Fin.cons N.ν N.e
  have ha : Orthonormal ℝ a := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    have hz (i) : ⟪N.e i,N.ν⟫ = 0 := by rw [real_inner_comm, N.tangent]
    have hn (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [a, Fin.cons_zero, Fin.cons_succ, N.unit, N.tangent, N.orthogonal, hz,
        Fin.succ_inj, ite_eq_right (Fin.succ_ne_zero _), ite_eq_right (hn _), ite_true]
  have hc : Fintype.card (Fin (n+1)) = Module.finrank ℝ (Ambient n) := by
    simp [Ambient]
  have h := (OrthonormalBasis.mk ha
    (ha.linearIndependent.span_eq_top_of_card_eq_finrank' hc).ge).sum_repr' v
  simpa only [OrthonormalBasis.coe_mk, Fin.sum_univ_succ, a, Fin.cons_zero, Fin.cons_succ,
    real_inner_comm v] using h.symm

theorem velocity_orthogonal (i : Fin n) : ⟪normalVelocity W t y, (N₀).ν⟫ = 0 := by
  have hh := (G.perpendicular i).self_of_nhds
  rw [(G.D i).center] at hh
  exact hh

theorem normal_component (i : Fin n) {V : Ambient n}
    (hV : HasDerivAt (fun r => normalVelocity W t ((G.D i).c r)) V 0) :
    ⟪V,(N₀).ν⟫ = (A).κ i * (N₀).gradSpeed i := by
  have hz : HasDerivAt (fun r => ⟪normalVelocity W t ((G.D i).c r),
      normalCurve W (G.D i).c t r⟫) 0 0 :=
    (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (G.perpendicular i)
  have he := (hV.inner ℝ (G.normal_vector hd hw ht i)).unique hz
  simp only [normalCurve, (G.D i).center, Normal.dν, real_inner_smul_right,
    G.velocity_at hd hw ht i] at he
  change ⟪V,normal W t y⟫ = _
  linarith

theorem tangent_component (i j : Fin n) {V : Ambient n}
    (hV : HasDerivAt (fun r => normalVelocity W t ((G.D j).c r)) V 0) :
    ⟪V,(N₀).e i⟫ = -((A).μ * secondAnisotropy (normalRoot k φ) (normal W t) G.D G.e i j -
      secondSpeed (matrixSpeed k) G.D i j) := by
  have he := (hV.inner ℝ (G.gauss j i)).unique <|
    (G.component_derivative hd hw ht i j).neg.congr_of_eventuallyEq
      (G.velocity_pairing hd hw ht i j)
  have hz : ⟪normalVelocity W t y, normal W t y⟫ = 0 := G.velocity_orthogonal hd hw ht j
  simpa only [(G.D j).center, G.initial, real_inner_smul_right, hz, mul_zero,
    zero_add, add_zero] using! he

theorem paired (i j : Fin n) {V U : Ambient n}
    (hV : HasDerivAt (G.mixedNormal i) V t) (hU : HasDerivAt (G.mixedNormal j) U t) :
    ⟪V,(N₀).e j⟫ = ⟪U,(N₀).e i⟫ := by
  have hh : (fun s => ⟪G.mixedNormal i s, G.basis s j⟫) =ᶠ[𝓝 t]
      fun s => ⟪G.mixedNormal j s, G.basis s i⟫ :=
    G.moving.mono fun _ hs => hs.1.symmetric i j
  have he := (hV.inner ℝ (G.velocity hd hw ht j)).unique
    ((hU.inner ℝ (G.velocity hd hw ht i)).congr_of_eventuallyEq hh)
  have hE : G.basis t = (N₀).e := G.basis_initial
  have hz (a) : ⟪(N₀).dν a, (N₀).ν⟫ = 0 := by
    rw [real_inner_comm, Normal.dν, real_inner_smul_right, Normal.tangent, mul_zero]
  simp only [G.mixed_initial hd hw ht, hE, inner_add_right, real_inner_smul_right, hz,
    mul_zero, zero_add, real_inner_comm ((N₀).dν i) ((N₀).dν j)] at he
  linarith

theorem commute (i : Fin n) : HasDerivAt (G.mixedNormal i)
    (((A).κ i * (N₀).gradSpeed i) • (N₀).ν -
      ∑ j, ((A).μ * secondAnisotropy (normalRoot k φ) (normal W t) G.D G.e i j -
        secondSpeed (matrixSpeed k) G.D i j) • (N₀).e j) t := by
  obtain ⟨V,hV,hV'⟩ := G.interchange i
  apply hV.congr_deriv
  have hh (j) : ⟪V,(N₀).e j⟫ = -((A).μ *
      secondAnisotropy (normalRoot k φ) (normal W t) G.D G.e i j -
        secondSpeed (matrixSpeed k) G.D i j) := by
    obtain ⟨U,hU,hU'⟩ := G.interchange j
    exact (G.paired hd hw ht _ _ hV hU).trans (G.tangent_component hd hw ht i j hU')
  refine (expand (N₀) V).trans ?_
  simp only [G.normal_component hd hw ht _ hV', hh, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

def coordinates : Coordinates k (P.frame k φ W) t y (normalRoot k φ)
    (W t).X (normal W t) := by
  exact {
    N := N₀
    C := G.C
    F := matrixSpeed k
    S := speedDerivatives P hw ht y
    speed := (matrixSpeed_spectral k (A) _ (spectral_diagonal _)).symm
    spectral := matrixSpeed_spectral k
    normal := rfl
    value := rfl
    gradient := rfl
    hessian := rfl
    D := G.D
    e := G.e
    initial := G.initial
    tangent := G.tangent
    weingarten := G.normal_vector hd hw ht
    gauss := G.gauss
    G := G.temporal hd hw ht
    commute := G.commute hd hw ht }

end Chart
open Continuation

/-- Local geometry along the solution, without speed, evolution,
maximum principle or pinching assumptions. -/
def Charts {n : ℕ} (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (T : ℝ) : Prop :=
  ∃ P : PrincipalFields n, ∀ t ∈ Ioo 0 T, ∀ y, Nonempty (P.Chart k φ W t y)

theorem Charts.spatial {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {T : ℝ}
    (h : Charts k φ W T) (hn : 0 < n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : SolvesOn k φ W 0 T) (t : ℝ) (ht : t ∈ Ioo 0 T) (y : Directions n) :
    Nonempty (SpatialData k φ W T t y) := by
  obtain ⟨P,hP⟩ := h
  let R : FiniteFrames k φ W T := {
    A := P.frame k φ W
    curvatures := fun _ _ _ _ => rfl
    multiplier_eq := fun _ _ _ => rfl
    coordinates := fun s hs z => (hP s hs z).map fun G => G.coordinates hd hw hs }
  obtain ⟨G⟩ := hP t ht y
  exact ⟨{
    R := R
    C := G.coordinates hd hw ht
    normal_differentiable := G.differentiable_normal hn
    tangent := G.orthogonal_normal hw ht
    spectrum := G.moving.mono fun _ hs => hs.1.principal.speed_eq k
    geodesic := G.geodesic
    weingarten := G.weingarten }⟩

end PrincipalFields
end ChristoffelMinkowski.Spherical
