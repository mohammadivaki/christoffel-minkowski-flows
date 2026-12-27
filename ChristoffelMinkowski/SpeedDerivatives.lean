module

public import ChristoffelMinkowski.RayDerivatives
public import ChristoffelMinkowski.SpacePath

/-!
# Time and space derivatives of the radial speed in (6.2)

Differentiate the speed at a fixed material label in time, and then along
each principal geodesic on the hypersurface at fixed time. The two
identities use only the speed equation and the Gauss formula.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.Speed
open Spherical Evolution Pinching

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {P : Bounds} {t : ℝ}
  {z : Ambient n} {u : Directions n} {I : Set ℝ}

theorem graph_time (hkn : k ≤ n) (hw : ∀ᶠ s in 𝓝 t, SolvesAt k φ W s)
    (h : Regular W z t) (hI : ∀ s ∈ I, Regular W z s) (u : Directions n) :
    HasDerivAt (fun r => (graph hI).F k r u) (Space.dt (U k W z) t u.val) t := by
  apply (Space.has_dt ((smooth hkn hw.self_of_nhds h u).differentiableAt (by simp))).congr_of_eventuallyEq
  filter_upwards [hw,nearby hw h] with s h₁ h₂
  exact (value hkn h₁ h₂ u).symm

theorem material (hkn : k ≤ n) (hw : ∀ᶠ s in 𝓝 t, SolvesAt k φ W s)
    (h : Regular W z t) (p : PointData k P W t (label W z t u)) :
    (∑ i, p.A.dF i * p.dt i i) = Space.dt (U k W z) t u.val +
      (p.A.μ * p.A.f - p.A.F) * ((radius W z t u.val)⁻¹ * fderiv ℝ (U k W z t) u.val p.N.ν) := by
  let r := radius W z t u.val
  let x := fun s => (W s).X (label W z t u) - z
  let v := (p.A.μ * p.A.f - p.A.F) • p.N.ν
  have hx : x t = r • u.val := by simp [x,r,h.radial]
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hn : x t ≠ 0 := hx.symm ▸ smul_ne_zero (h.positive u).ne' hu
  have hd := (smooth_off_zero hkn hw.self_of_nhds h hn).differentiableAt (by simp)
  have hc : HasDerivAt (fun s => U k W z s (x s))
      (fderiv ℝ (U k W z).uncurry (t,x t) (1,v)) t :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,x s)) t
      ((hasDerivAt_id' t).prodMk (p.position_time.sub_const z))
  have he : (fun s => speedF k W s (label W z t u)) =ᶠ[𝓝 t] fun s => U k W z s (x s) :=
    (hw.and (nearby hw h)).mono fun _ hs => (along hkn hs.1 hs.2 _).symm
  have htt : Space.dt (U k W z) t (x t) = Space.dt (U k W z) t u.val := by
    refine (Space.has_dt hd).unique
      ((Space.has_dt ((smooth hkn hw.self_of_nhds h u).differentiableAt (by simp))).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun s => by dsimp only; rw [hx,scale _ _ _ _ _ (h.positive u)]
  rw [p.time.unique (hc.congr_of_eventuallyEq he),
    show (1,v) = ((1,0) : ℝ × Ambient n) + (0,v) by simp, map_add, ← Space.has_dx hd]
  change Space.dt _ _ _ + fderiv ℝ (U k W z t) (x t) v = _
  rw [htt,hx,(onRays hkn hw.self_of_nhds h).first hu (h.positive u)]
  simp [v]

theorem principal (hkn : k ≤ n) (hw : SolvesAt k φ W t) (h : Regular W z t)
    {p : PointData k P W t (label W z t u)} (hp : SpatialData.Compatible φ p) (i : Fin n) :
    gradF p.A i = (radius W z t u.val)⁻¹ * fderiv ℝ (U k W z t) u.val (p.N.e i) ∧
    p.B i i = (radius W z t u.val)⁻¹ ^ 2 *
      fderiv ℝ (fderiv ℝ (U k W z t)) u.val (p.N.e i) (p.N.e i) -
      p.A.κ i * ((radius W z t u.val)⁻¹ * fderiv ℝ (U k W z t) u.val p.N.ν) := by
  obtain ⟨c,v,d,hc,dc,hv,dv,df,hg,dd⟩ := hp.2 i
  let x (s) := (W t).X (c s) - z
  have hx : x 0 = radius W z t u.val • u.val := by simp [x,hc,h.radial]
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hn : x 0 ≠ 0 := hx.symm ▸ smul_ne_zero (h.positive u).ne' hu
  have dx : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt x (v r) r := dc.mono fun _ hr => hr.sub_const z
  have hr := onRays hkn hw h
  have he : d =ᶠ[𝓝 (0:ℝ)] fun s => fderiv ℝ (U k W z t) (x s) (v s) := by
    filter_upwards [dx,df,dx.self_of_nhds.continuousAt.eventually (eventually_ne_nhds hn)]
      with s hs hs' hn'
    apply hs'.unique
    apply (((hr.smooth _ hn').differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hs).congr_of_eventuallyEq
    exact Eventually.of_forall fun a => (along hkn hw h (c a)).symm
  have h₂ := ((((hr.smooth _ hn).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 dx.self_of_nhds).clm_apply dv
  constructor
  · rw [← hg, he.self_of_nhds]
    simp only [hx,hv,hr.first hu (h.positive u),smul_apply,smul_eq_mul]
  · rw [dd.unique (h₂.congr_of_eventuallyEq he)]
    simp only [Function.comp_apply,hx,hv,hr.second hu (h.positive u),hr.first hu (h.positive u),map_smul,
      smul_apply,smul_eq_mul]
    ring

end ChristoffelMinkowski.Continuation.Radial.Speed
