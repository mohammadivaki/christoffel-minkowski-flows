module

public import ChristoffelMinkowski.ParallelCurve
public import ChristoffelMinkowski.ParameterInverse
public import ChristoffelMinkowski.PrincipalBasis
public import ChristoffelMinkowski.PrincipalGeometry
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lifting geodesics to the parameter sphere

A geodesic in the zero level set lifts by the inverse of the embedding.
Its labels are held fixed when the surface moves. Repeating the construction
at points on the geodesic provides the transverse curves for the derivative
of the shape operator.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical.DistanceTube
open Evolution Pinching UnitGradient Continuation Motion

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ}
    {y z : Directions n} {i : Fin n} {e : Fin n → Ambient n} {G : DistanceTube W t y}

def Surface (G : DistanceTube W t y) (z : Directions n) : Prop :=
  G.d t ((W t).X z) = 0 ∧ G.N t ((W t).X z) = normal W t z ∧
  ∃ a : Fin n → Ambient n, PrincipalBasis (G.N t) ((W t).X z) ((W t).κ z) a

structure Site (G : DistanceTube W t y) (z : Directions n) : Prop where
  gradient : UnitGradient (G.N t) ((W t).X z)
  distance : ∀ᶠ x in 𝓝 ((W t).X z),
    HasFDerivAt (G.d t) (innerSL ℝ (G.N t x)) x ∧ (G.d t x = 0 → ∃ p, (W t).X p = x)
  surface : ∀ᶠ p in 𝓝 z, G.Surface p

theorem site_near (G : DistanceTube W t y) : ∀ᶠ z in 𝓝 y, G.Site z := by
  have hc := (W t).X.continuous.tendsto y
  have hs : ∀ᶠ z in 𝓝 y, G.Surface z := by
    have hh : Tendsto (fun z => (t,z)) (𝓝 y) (𝓝 (t,y)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hh.eventually G.surface] with z hz
    obtain ⟨hd,hn,a,ht,ho,he⟩ := hz
    exact ⟨hd, hn, a, ⟨by rw [hn]; simp, ht, ho⟩, he⟩
  filter_upwards [hc.eventually G.gradient.near, hc.eventually G.distance.eventually_nhds,
    hs.eventually_nhds] with z hz hd hs
  refine ⟨hz, ?_, hs⟩
  filter_upwards [hd] with x hx
  exact ⟨by rw [← hx.1]; exact hx.2.1.hasFDerivAt, hx.2.2.2⟩

theorem site (G : DistanceTube W t y) : G.Site y := G.site_near.self_of_nhds

theorem position_smooth (hw : SolvesAt k φ W t) {c : ℝ → Directions n}
    (hc : ContDiffAt ℝ 2 (fun r => (c r).val) 0) :
    ContDiffAt ℝ 2 (positionCurve W c).uncurry (t,0) := by
  obtain ⟨Z,hZ,hs⟩ := hw.spacetime
  have h : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Z p.1 (c p.2).val) (t,0) :=
    ((hs (c 0)).of_le (m := 2) (by simp)).comp (f := fun p : ℝ × ℝ => (p.1,(c p.2).val)) (t,0)
      (contDiffAt_fst.prodMk (hc.comp (f := Prod.snd) (t,(0:ℝ)) contDiffAt_snd))
  apply h.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,(0:ℝ))).eventually hZ] with p hp
  exact (hp (c p.2)).symm

/-- A parallel frame together with a curve of original parameters. -/
structure Lift (G : DistanceTube W t y) (z₀ : Directions n) (e : Fin n → Ambient n) (i : Fin n)
    extends Parallel (G.N t) i ((W t).X z₀) e where
  c : ℝ → Directions n
  center : c 0 = z₀
  labels : ContDiffAt ℝ 2 (fun r => (c r).val) 0
  curve : ∀ᶠ r in 𝓝 (0 : ℝ), (W t).X (c r) = toParallel.z r

theorem lift_exists (hw : SolvesAt k φ W t) (hG : G.Site z)
    (he : TangentFrame (G.N t ((W t).X z)) e) (i : Fin n) : Nonempty (Lift G z e i) := by
  have : Nonempty (Directions n) := ⟨z⟩
  obtain ⟨L⟩ := hG.gradient.parallel_exists e i
  have hh := L.level hG.gradient he.tangent (d := G.d t) (hG.distance.mono fun _ hx => hx.1)
  let c := fun r => Function.invFun (W t).X (L.z r)
  have hc : ∀ᶠ r in 𝓝 (0 : ℝ), (W t).X (c r) = L.z r := by
    filter_upwards [hh,L.tends.eventually hG.distance] with r hr hs
    obtain ⟨p,hp⟩ := hs.2 (hr.trans hG.surface.self_of_nhds.1)
    unfold c
    rw [← hp, Function.leftInverse_invFun hw.injective]
  have ht : Tendsto c (𝓝 0) (𝓝 z) :=
    ((W t).X.continuous.isClosedEmbedding hw.injective).isInducing.tendsto_nhds_iff.mpr
      (L.tends.congr' (show L.z =ᶠ[𝓝 0] (W t).X ∘ c from EventuallyEq.symm hc))
  refine ⟨⟨L,c,hw.injective (hc.self_of_nhds.trans L.start),?_,hc⟩⟩
  obtain ⟨f,hf,heq⟩ := immersed_inverse hw.smooth hw.outward z
  rw [← L.start] at hf
  apply ((hf.of_le (by simp)).comp (f := L.z) 0 L.smooth).congr_of_eventuallyEq
  filter_upwards [hc,ht.eventually heq] with r hr hh
  exact hh.symm.trans (congrArg f hr)

namespace Lift

variable (L : G.Lift z e i) (hG : G.Site z) (he : TangentFrame (G.N t ((W t).X z)) e)

theorem tends_label : Tendsto L.c (𝓝 0) (𝓝 z) := by
  apply IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr
  simpa only [L.center, Function.comp_def] using L.labels.continuousAt.tendsto

include hG in
theorem normal_eq : normalCurve W L.c t =ᶠ[𝓝 0] (G.N t) ∘ L.z := by
  filter_upwards [L.curve, L.tends_label.eventually hG.surface] with r hr hs
  exact hs.2.1.symm.trans (congrArg (G.N t) hr)

include hG he in
theorem frames : ∀ᶠ r in 𝓝 (0 : ℝ), TangentFrame (G.N t (L.z r)) (L.v r) ∧
    ∃ a : Fin n → Ambient n, PrincipalBasis (G.N t) (L.z r) ((W t).κ (L.c r)) a := by
  filter_upwards [L.orthogonal_normal hG.gradient he.tangent,
    L.orthogonal hG.gradient he.tangent he.orthogonal, L.curve,
    L.tends_label.eventually hG.surface] with r h₁ h₂ hr hs
  have hh := hs.2.2
  rw [hr] at hh
  obtain ⟨a,ha⟩ := hh
  exact ⟨⟨ha.unit,h₁,h₂⟩,a,ha⟩

include hG he in
theorem weingarten : ∀ᶠ r in 𝓝 (0 : ℝ),
    HasDerivAt (normalCurve W L.c t) (∑ j, L.matrix r i j • L.v r j) r := by
  filter_upwards [L.frames hG he, L.tends.eventually hG.gradient.near,
    L.tangent, (L.normal_eq hG).eventually_nhds] with r hframe hn hr hnorm
  obtain ⟨hf,a,ha⟩ := hframe
  exact (((hn.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hr
    ).congr_deriv (ha.derivative_expansion hf i)).congr_of_eventuallyEq hnorm

include hG he in
theorem spectral {A : Directions n → Pinching.Frame n} (hA : ∀ q, (A q).κ = (W t).κ q) :
    ∀ᶠ r in 𝓝 (0 : ℝ), Spectral (A (L.c r)) (L.matrix r) := by
  filter_upwards [L.frames hG he] with r hr
  obtain ⟨hf,a,ha⟩ := hr
  exact ha.spectral (hA _) hf

include hG he in
theorem principal : ∀ᶠ r in 𝓝 (0 : ℝ), PrincipalMatrix ((W t).κ (L.c r)) (L.matrix r) := by
  let A := fun q => principalFrame 1 ((W t).κ q) 0 0 0 0
  exact (L.spectral (A := A) hG he (fun _ => rfl)).mono fun _ hs => hs.principal

include L hG he in
theorem realizes (hw : SolvesAt k φ W t) :
    PrincipalFields.Transverse W t z (e i) (∑ j, form (G.N t) ((W t).X z) (e i) (e j) • e j)
      (fun p q => form (G.N t) ((W t).X z) (e p) (e q))
      (fun p q => third (G.N t) ((W t).X z) (e p) (e q) (e i)) := by
  refine ⟨L.c,L.matrix,L.center,?_,position_smooth hw L.labels,?_,?_,?_,L.principal hG he⟩
  · funext p q
    rw [Parallel.matrix,L.start,L.initial]
  · have hh := L.tangent.self_of_nhds
    rw [L.initial] at hh
    exact hh.congr_of_eventuallyEq L.curve
  · simpa only [Parallel.matrix,L.start,L.initial] using (L.weingarten hG he).self_of_nhds
  · have hh := (L.first hG.gradient).self_of_nhds
    apply hh.congr_deriv
    funext p q
    rw [Parallel.variation,L.start,L.initial]

end Lift

variable {a : Fin n → Ambient n} (L : G.Lift y a i) (he : TangentFrame (G.N t ((W t).X y)) a)

include he in
theorem Lift.transverse (hw : SolvesAt k φ W t) (m : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    PrincipalFields.Transverse W t (L.c r) (L.v r m) (∑ j, L.matrix r m j • L.v r j)
      (L.matrix r) (L.variation m r) := by
  filter_upwards [L.frames G.site he,L.tends_label.eventually G.site_near,L.curve] with r hr hs hh
  have hf : TangentFrame (G.N t ((W t).X (L.c r))) (L.v r) := by rw [hh]; exact hr.1
  obtain ⟨D⟩ := lift_exists hw hs hf m
  have heq := D.realizes hs hf hw
  rw [hh] at heq
  exact heq

theorem Lift.smooth_normal (hw : SolvesAt k φ W t) :
    ContDiffAt ℝ 2 (normalCurve W L.c).uncurry (t,0) := by
  have hc := position_smooth hw L.labels
  have hs : ContDiffAt ℝ 2 G.N.uncurry (t,positionCurve W L.c t 0) := by
    rw [positionCurve,L.center]
    exact G.smooth.of_le (by simp)
  have he : Tendsto (fun p : ℝ × ℝ => (p.1,L.c p.2)) (𝓝 (t,0)) (𝓝 (t,y)) :=
    (continuous_fst.tendsto _).prodMk_nhds (L.tends_label.comp (continuous_snd.tendsto _))
  apply (hs.comp (f := fun p : ℝ × ℝ => (p.1,positionCurve W L.c p.1 p.2)) (t,0)
    (contDiffAt_fst.prodMk hc)).congr_of_eventuallyEq
  filter_upwards [he.eventually G.surface] with p hp
  exact hp.2.1.symm

end ChristoffelMinkowski.Spherical.DistanceTube
