module

public import ChristoffelMinkowski.EndpointEvolutionSpace
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The moving coordinate frame

We differentiate the position along the fixed label curves and do the
same for the smooth extension of the normal. On the given time interval
the resulting matrix represents the Weingarten operator.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Endpoint
open Continuation Pinching Evolution Motion

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {y : Directions n}

/-- To differentiate the normal velocity in space only the regularity of f
is needed. No convexity or moment condition on the datum enters here. -/
theorem derivative_of_signed {c : ℝ → Directions n} {V : Ambient n}
    (hd : Newton.Smooth (normalRoot k φ))
    {H : ℝ → Entries n} {U : Entries n}
    (hH : ∀ᶠ r in 𝓝 (0 : ℝ), PrincipalMatrix ((W t).κ (c r)) (H r))
    (hM : HasDerivAt H U 0) (hV : HasDerivAt (normalCurve W c t) V 0)
    (hf : DifferentiableAt ℝ (matrixSpeed k) (H 0)) :
    HasDerivAt (fun r => signed k φ W t (c r))
      (multiplierAt k φ W t * fderiv ℝ (normalRoot k φ) (normal W t (c 0)) V -
        fderiv ℝ (matrixSpeed k) (H 0) U) 0 := by
  have hn : DifferentiableAt ℝ (normalRoot k φ) (normalCurve W c t 0) :=
    (hd ((W t).ν (c 0))).differentiableAt (by simp)
  have hc := (hn.hasFDerivAt.comp_hasDerivAt 0 hV).const_mul (multiplierAt k φ W t)
  refine (hc.sub (hf.hasFDerivAt.comp_hasDerivAt 0 hM)).congr_of_eventuallyEq ?_
  filter_upwards [hH] with r hr
  simp only [Pi.sub_apply, signed, Function.comp_apply, hr.speed_eq, normalCurve]

namespace Spatial

variable (G : Spatial k φ W t y) (hd : Newton.Smooth (normalRoot k φ))
    (hw : Time k φ W t)

abbrev A := frame k φ W G.a t y

def coord (s : ℝ) (i : Fin n) := deriv (positionCurve W (G.D i).c s) 0

def shape (s : ℝ) (i : Fin n) := deriv (normalAlong W (G.D i).c s) 0

theorem tangent (i : Fin n) :
    HasDerivAt (positionCurve W (G.D i).c t) (G.a i) 0 := by
  simpa only [G.initial] using (G.geodesic i).self_of_nhds

theorem initial_coord : G.coord t = G.a := funext fun i => (G.tangent i).deriv

include hw in
theorem orthogonal_normal (i : Fin n) : ⟪normal W t y, G.a i⟫ = 0 := by
  rw [← hw.extension]
  exact G.basis.tangent i

include hw in
theorem positive (i : Fin n) : 0 < G.A.κ i := inv_pos.mp ((hw.solves.radii y).1 i)

def N (G : Spatial k φ W t y) (hd : Newton.Smooth (normalRoot k φ))
    (hw : Time k φ W t) : Normal G.A (Ambient n) where
  ν := normal W t y
  e := G.a
  unit := by simp [normal]
  tangent := G.orthogonal_normal hw
  orthogonal := G.basis.orthogonal
  g := fderiv ℝ (normalRoot k φ) (normal W t y)
  Q := fderiv ℝ (fderiv ℝ (normalRoot k φ)) (normal W t y)
  radial := by
    refine radial_eq_zero ((hd ((W t).ν y)).differentiableAt
      (by simp)).hasFDerivAt ?_
    intro r hr
    simp [normalRoot, norm_smul, smul_smul, Real.norm_eq_abs, abs_of_pos hr, hr.ne']
  diagonal := fun _ => rfl

local notation "N₀" => G.N hd hw

theorem normal_value (i j : Fin n) :
    normalField G.D G.e i j 0 = (N₀).dν i := by
  simp only [normalField, (G.D j).principal, G.initial, h, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Normal.dν]
  rfl

theorem normal_vector (i : Fin n) :
    HasDerivAt (normalCurve W (G.D i).c t) ((N₀).dν i) 0 := by
  rw [← G.normal_value hd hw i i]
  exact (G.weingarten i).self_of_nhds

theorem normal_second (i j : Fin n) :
    HasDerivAt (normalField G.D G.e i j) ((N₀).d₂ν i j) 0 := by
  apply (N₀).normal_second i j (G.initial j) (G.D j).principal (G.gauss j)
  intro m
  have he := hasDerivAt_pi.mp (hasDerivAt_pi.mp (G.D j).differential.self_of_nhds i) m
  rwa [(G.D j).gradient] at he

def S (G : Spatial k φ W t y) (hw : Time k φ W t) :
    SpeedDerivatives G.A (matrixSpeed k) :=
  matrixSpeed_derivatives k _ _ _ _ _ (G.positive hw)

theorem speed_gradient (i : Fin n) : HasDerivAt
    (fun r => signed k φ W t ((G.D i).c r)) ((N₀).gradSpeed i) 0 := by
  have hh : ∀ᶠ r in 𝓝 (0 : ℝ), PrincipalMatrix
      ((W t).κ ((G.D i).c r)) ((G.D i).W r) :=
    Eventually.of_forall fun r => ((G.D i).spectral r).principal
  have hf : DifferentiableAt ℝ (matrixSpeed k) ((G.D i).W 0) := by
    rw [(G.D i).principal]
    exact (G.S hw).first.differentiableAt
  have h₁ := derivative_of_signed hd hh (G.D i).differential.self_of_nhds
    (G.normal_vector hd hw i) hf
  apply h₁.congr_deriv
  rw [(G.D i).center, (G.D i).principal, (G.D i).gradient, (G.S hw).first.fderiv, (G.S hw).diagonal]
  rfl

theorem velocity (i : Fin n) :
    HasDerivAt (fun s => G.coord s i)
      ((N₀).gradSpeed i • (N₀).ν + (G.A.μ * G.A.f - G.A.F) • (N₀).dν i) t := by
  have hh := time_tangent hw.solves (G.embedding i)
    (G.normal_vector hd hw i) (G.speed_gradient hd hw i)
  rw [(G.D i).center] at hh
  exact hh

theorem velocity_at (i : Fin n) : ⟪normalTime W t y, (N₀).e i⟫ = -(N₀).gradSpeed i := by
  have hh := hw.normal_gradient (G.embedding i) (G.tangent i) (G.normal_vector hd hw i)
    (G.speed_gradient hd hw i)
  rw [(G.D i).center] at hh
  exact hh

theorem velocity_normal :
    HasDerivAt (fun s => normalExt W s y) (-(∑ m, (N₀).gradSpeed m • (N₀).e m)) t := by
  apply (hw.normal_deriv y).congr_deriv
  have he : normalTime W t y = ∑ m, ⟪normalTime W t y,(N₀).e m⟫ • (N₀).e m :=
    TemporalBasis.expand (N₀).unit (N₀).tangent (N₀).orthogonal
      (by rw [real_inner_comm]; exact hw.perpendicular y)
  simpa only [G.velocity_at hd hw,neg_smul,Finset.sum_neg_distrib] using he

include hw in
theorem mixed (i : Fin n) : ∃ v, HasDerivAt (fun s => G.shape s i) v t ∧
    HasDerivAt (fun r => normalTime W t ((G.D i).c r)) v 0 :=
  Motion.mixed (hw.smooth_along (G.embedding i))

include hw in
theorem differential (i : Fin n) : ∀ᶠ s in 𝓝[Ici 0] t,
    ⟪normal W s y,G.coord s i⟫ = 0 ∧
    G.shape s i = fderiv ℝ (Signed.N W s) ((W s).X y) (G.coord s i) ∧
    HasDerivAt (normalCurve W (G.D i).c s) (G.shape s i) 0 := by
  have hc : ContDiffAt ℝ 1 (positionCurve W (G.D i).c).uncurry (t,0) :=
    (G.embedding i).of_le (by norm_num)
  have he : Tendsto (fun s : ℝ => (s,(0 : ℝ))) (𝓝 t) (𝓝 (t,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hw.near,hw.tangent_near (G.embedding i),
    eventually_nhdsWithin_of_eventually_nhds (he.eventually (hc.eventually (by simp)))]
    with s hs htan hX
  have hx : ContDiffAt ℝ 1 (positionCurve W (G.D i).c s) 0 :=
    hX.comp (f := fun r => (s,r)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hd := (hx.differentiableAt one_ne_zero).hasDerivAt
  have hn : ContDiffAt ℝ ∞ (Signed.N W s) ((W s).X y) :=
    (Signed.smooth_N hs y).comp (f := fun x => (s,x)) _ (contDiffAt_const.prodMk contDiffAt_id)
  have hy : positionCurve W (G.D i).c s 0 = (W s).X y := by rw [positionCurve,(G.D i).center]
  have hb : HasDerivAt (normalAlong W (G.D i).c s)
      (fderiv ℝ (Signed.N W s) ((W s).X y) (G.coord s i)) 0 :=
    (hn.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hy.symm
  rw [(G.D i).center] at htan
  exact ⟨htan, hb.deriv, hb.differentiableAt.hasDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun r => (Signed.on_surface hs ((G.D i).c r)).2.symm)⟩

end Spatial

/-- The extension H is differentiable at t. On the original interval
it is the matrix of the derivative of the normal in the moving frame. -/
structure Moving (G : Spatial k φ W t y) where
  H : ℝ → Entries n
  principal : H t = h G.A
  differentiable : ∀ i j, DifferentiableAt ℝ (fun s => H s i j) t
  geometric : ∀ᶠ s in 𝓝[Ici 0] t, MovingBasis ((W s).κ y) (H s) (G.coord s) ∧
    ∀ i, HasDerivAt (normalCurve W (G.D i).c s) (∑ j, H s i j • G.coord s j) 0

theorem moving_exists (G : Spatial k φ W t y) (hw : Time k φ W t) :
    Nonempty (Moving G) := by
  have hb (i) : DifferentiableAt ℝ (fun s => G.coord s i) t := by
    obtain ⟨_,h,_⟩ := Motion.mixed (G.embedding i)
    exact h.differentiableAt
  have hv (i) : DifferentiableAt ℝ (fun s => G.shape s i) t := by
    obtain ⟨_,h,_⟩ := G.mixed hw i
    exact h.differentiableAt
  have hh := eventually_all.mpr fun i => G.differential hw i
  have h₀ (i) : G.shape t i = (W t).κ y i • G.coord t i := by
    rw [((hh.self_of_nhdsWithin hw.nonnegative) i).2.1, G.initial_coord, G.basis.eigen]
  obtain ⟨H,hH,hd,hm⟩ := temporal_matrix (κ := fun s => (W s).κ y)
    (u := fun s => normal W s y) (L := fun s => fderiv ℝ (Signed.N W s) ((W s).X y))
    hb hv (by rw [G.initial_coord]; exact G.basis.orthogonal) h₀ (by
      filter_upwards [hh,hw.near] with s hs h'
      obtain ⟨a,htan,ho,heig⟩ := Signed.eigenframe h' y
      rw [(Signed.on_surface h' y).2] at htan
      exact ⟨by simp [normal],fun i => (hs i).1,fun i => (hs i).2.1,a,htan,ho,heig⟩)
  refine ⟨H,hH,hd,?_⟩
  filter_upwards [hh,hm] with s hs hs'
  exact ⟨hs'.1, fun i => (hs i).2.2.congr_deriv (hs'.2 i)⟩

end ChristoffelMinkowski.Spherical.Endpoint
