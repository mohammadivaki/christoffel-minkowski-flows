module

public import ChristoffelMinkowski.EndpointEvolutionFrame

/-!
# Principal curves on a single time slice

The signed distance, the parallel frames and the transverse derivatives
are taken on the fixed surface at time t. We keep the original parameter
curves when we differentiate in time.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Endpoint
open Continuation Pinching Evolution Motion UnitGradient DistanceTube

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ}
    {y z : Directions n} {a : Fin n → Ambient n} {i : Fin n}

/-- Freeze only the surface on which the spatial frame is constructed. -/
def fixedTube (hw : SolvesAt k φ W t) (y : Directions n) :
    DistanceTube (fun _ => W t) t y where
  d := fun _ => Signed.d W t
  N := fun _ => Signed.N W t
  smooth := (Signed.smooth_N hw y).comp (f := fun p : ℝ × Ambient n => (t,p.2))
    (t,(W t).X y) (contDiffAt_const.prodMk contDiffAt_snd)
  distance := Signed.distance hw y
  surface := Eventually.of_forall fun p =>
    ⟨(Signed.on_surface hw p.2).1,(Signed.on_surface hw p.2).2,Signed.eigenframe hw p.2⟩

namespace Fixed
variable {G : DistanceTube (fun _ => W t) t y}

theorem lift (hw : SolvesAt k φ W t) (hG : G.Site z)
    (he : TangentFrame (G.N t ((W t).X z)) a) (i : Fin n) : Nonempty (Lift G z a i) := by
  have : Nonempty (Directions n) := ⟨z⟩
  obtain ⟨L⟩ := hG.gradient.parallel_exists a i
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

theorem realizes (hw : SolvesAt k φ W t) (hG : G.Site z)
    (he : TangentFrame (G.N t ((W t).X z)) a) (L : G.Lift z a i) :
    PrincipalFields.Transverse W t z (a i) (∑ j, form (G.N t) ((W t).X z) (a i) (a j) • a j)
      (fun p q => form (G.N t) ((W t).X z) (a p) (a q))
      (fun p q => third (G.N t) ((W t).X z) (a p) (a q) (a i)) := by
  refine ⟨L.c,L.matrix,L.center,?_,position_smooth hw L.labels,?_,?_,?_,L.principal hG he⟩
  · funext p q
    rw [Parallel.matrix,L.start,L.initial]
  · have hh := L.tangent.self_of_nhds
    rw [L.initial] at hh
    exact hh.congr_of_eventuallyEq L.curve
  · simpa only [Parallel.matrix,L.start,L.initial] using! (L.weingarten hG he).self_of_nhds
  · have hh := (L.first hG.gradient).self_of_nhds
    apply hh.congr_deriv
    funext p q
    rw [Parallel.variation,L.start,L.initial]

theorem transverse (hw : SolvesAt k φ W t) (L : G.Lift y a i)
    (he : TangentFrame (G.N t ((W t).X y)) a) (m : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    PrincipalFields.Transverse W t (L.c r) (L.v r m) (∑ j, L.matrix r m j • L.v r j)
      (L.matrix r) (L.variation m r) := by
  filter_upwards [L.frames G.site he,L.tends_label.eventually G.site_near,L.curve] with r hr hs hh
  have hf : TangentFrame (G.N t ((W t).X (L.c r))) (L.v r) := by rw [hh]; exact hr.1
  obtain ⟨D⟩ := lift hw hs hf m
  have heq := realizes hw hs hf D
  rw [hh] at heq
  exact heq

end Fixed

/-- At the point under consideration the principal components of the
covariant derivative of the shape operator are the tangential third
derivatives of the signed distance. -/
def fields (W : ℝ → Slice n) (a : Fin n → Ambient n) : PrincipalFields n where
  e := fun _ _ => a
  T := fun s z i j l => third (Signed.N W s) ((W s).X z) (a i) (a j) (a l)

def frame (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (a : Fin n → Ambient n) :=
  (fields W a).frame k φ W

/-- Spatial geometry of the embedding at time t, with labels
independent of time. The frame along each curve is parallel. -/
structure Spatial (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (t : ℝ) (y : Directions n) where
  a : Fin n → Ambient n
  basis : PrincipalBasis (Signed.N W t) ((W t).X y) ((W t).κ y) a
  C : Covariant (frame k φ W a t y)
  second : ∀ i j l m, C.d₂ i j l m =
    covariantSecond (Signed.N W t) ((W t).X y) (a i) (a j) (a l) (a m)
  D : ∀ j, SpatialCurve (frame k φ W a) t y C j
  e : Fin n → ℝ → Fin n → Ambient n
  initial : ∀ j, e j 0 = a
  gauss : ∀ j i, HasDerivAt (fun r => e j r i)
    ((-h (frame k φ W a t y) i j) • normal W t y) 0
  geodesic : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (positionCurve W (D i).c t) (e i r i) r
  weingarten : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ),
    HasDerivAt (normalCurve W (D i).c t) (normalField D e i i r) r
  transverse : ∀ i j, ∀ᶠ r in 𝓝 (0 : ℝ), PrincipalFields.Transverse W t ((D j).c r) (e j r i)
    (normalField D e i j r) ((D j).W r) ((D j).U i r)
  embedding : ∀ i, ContDiffAt ℝ 2 (positionCurve W (D i).c).uncurry (t,0)

private theorem spatial_curve (hw : SolvesAt k φ W t)
    (hP : (fixedTube hw y).Aligned (fields W a)) (L : (fixedTube hw y).Lift y a i) :
    ∃ D : SpatialCurve (frame k φ W a) t y (hP.connection k φ) i,
      D.c = L.c ∧ D.W =ᶠ[𝓝 0] L.matrix ∧ D.U = L.variation := by
  obtain ⟨D,hc,hW,hU⟩ := hP.spatial_curve k φ L
  exact ⟨⟨D.c,D.center,D.W,D.U,D.spectral,D.principal,D.differential,D.gradient,D.hessian⟩,
    hc,hW,hU⟩

theorem spatial_exists (hw : SolvesAt k φ W t) (y : Directions n) :
    Nonempty (Spatial k φ W t y) := by
  let G := fixedTube hw y
  obtain ⟨a,ha⟩ := G.site.surface.self_of_nhds.2.2
  have hP : G.Aligned (fields W a) := ⟨ha,fun _ _ _ => rfl⟩
  let L := fun i : Fin n => Classical.choice (Fixed.lift hw G.site ha.toTangentFrame i)
  choose D hc hW hU using fun i => spatial_curve hw hP (L i)
  let e := fun i => (L i).v
  refine ⟨{
    a := a
    basis := ha
    C := hP.connection k φ
    second := fun _ _ _ _ => rfl
    D := D
    e := e
    initial := fun i => (L i).initial
    gauss := ?_
    geodesic := ?_
    weingarten := ?_
    transverse := ?_
    embedding := ?_ }⟩
  · intro j i
    have hh := (L j).parallel.self_of_nhds i
    apply hh.congr_deriv
    rw [(L j).initial,(L j).start,G.site.surface.self_of_nhds.2.1,
      principal (A := frame k φ W a t y) ha.orthogonal ha.eigen]
    rfl
  · intro i
    rw [hc]
    exact (L i).spatial_velocity
  · intro i
    rw [hc]
    filter_upwards [(L i).weingarten G.site ha.toTangentFrame,hW i] with r hr hs
    unfold normalField
    rw [hs]
    exact hr
  · intro i j
    rw [hc, hU]
    filter_upwards [Fixed.transverse hw (L j) ha.toTangentFrame i,hW j] with r hr hs
    unfold normalField
    rw [hs]
    exact hr
  · intro i
    rw [hc]
    exact position_smooth hw (L i).labels

end ChristoffelMinkowski.Spherical.Endpoint
