module

public import ChristoffelMinkowski.TubeCurve
public import ChristoffelMinkowski.TemporalBasis
public import ChristoffelMinkowski.SignedDistance
public import ChristoffelMinkowski.NormalCommutation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Principal charts from a smooth strictly convex flow

At each time and label we choose a principal basis of the spatial
differential of the signed distance gradient. Geodesics through that
point realize the spatial derivatives in the parallel frame. The same
curves of labels at nearby times give the moving coordinate frame.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical

open Evolution Pinching UnitGradient Continuation Motion

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {T t : ℝ}
    {y : Directions n} {i : Fin n} {e : Fin n → Ambient n} {G : DistanceTube W t y}

namespace DistanceTube

theorem Lift.spatial_velocity (L : G.Lift y e i) :
    ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (positionCurve W L.c t) (L.v r i) r := by
  filter_upwards [L.tangent,L.curve.eventually_nhds] with r hr hs
  exact hr.congr_of_eventuallyEq hs

theorem Lift.basis_initial (L : G.Lift y e i) :
    deriv (positionCurve W L.c t) 0 = e i := by
  simpa only [L.initial] using L.spatial_velocity.self_of_nhds.deriv

theorem Lift.spatial_differentials (L : G.Lift y e i)
    (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T) :
    ∀ᶠ s in 𝓝 t, ⟪normal W s y, deriv (positionCurve W L.c s) 0⟫ = 0 ∧
      HasDerivAt (normalCurve W L.c s) (fderiv ℝ (G.N s) ((W s).X y)
        (deriv (positionCurve W L.c s) 0)) 0 := by
  have hw' := hw t (Ioo_subset_Ico_self ht)
  have hc : ContDiffAt ℝ 1 (positionCurve W L.c).uncurry (t,0) :=
    (position_smooth hw' L.labels).of_le (by norm_num)
  have hn : ContDiffAt ℝ 1 G.N.uncurry (t,(W t).X y) := G.smooth.of_le (by simp)
  have h₁ : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝 t) (𝓝 (t,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h₂ : Tendsto (fun s : ℝ => (s,y)) (𝓝 t) (𝓝 (t,y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h₃ : Tendsto (fun s : ℝ => (s,(W s).X y)) (𝓝 t) (𝓝 (t,(W t).X y)) :=
    tendsto_id.prodMk_nhds (position hw' y).continuousAt
  filter_upwards [h₁.eventually (hc.eventually (by simp)), h₂.eventually G.surface.eventually_nhds,
    h₃.eventually (hn.eventually (by simp)), Ioo_mem_nhds ht.1 ht.2] with s hX hs hN hst
  have hx : ContDiffAt ℝ 1 (positionCurve W L.c s) 0 := hX.comp
    (f := fun r => (s,r)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hd := (hx.differentiableAt one_ne_zero).hasDerivAt
  constructor
  · simpa only [L.center] using Motion.tangent (c := L.c) (hw s (Ioo_subset_Ico_self hst)) hd
  have hf : ContDiffAt ℝ 1 (G.N s) ((W s).X y) := hN.comp (f := fun x => (s,x)) _
    (contDiffAt_const.prodMk contDiffAt_id)
  have he : positionCurve W L.c s 0 = (W s).X y := by rw [positionCurve, L.center]
  refine ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd he.symm
    ).congr_of_eventuallyEq ?_
  have hnear : Tendsto (fun r => (s,L.c r)) (𝓝 0) (𝓝 (s,y)) :=
    tendsto_const_nhds.prodMk_nhds L.tends_label
  filter_upwards [hnear.eventually hs] with r hr
  exact hr.2.1.symm

theorem moving_matrix (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T)
    (ha : PrincipalBasis (G.N t) ((W t).X y) ((W t).κ y) e)
    (L : ∀ i, G.Lift y e i) :
    ∃ H : ℝ → Entries n, H t = diagonalMatrix ((W t).κ y) ∧
      (∀ i j, DifferentiableAt ℝ (fun s => H s i j) t) ∧
      ∀ᶠ s in 𝓝 t, MovingBasis ((W s).κ y) (H s)
        (fun i => deriv (positionCurve W (L i).c s) 0) ∧
        ∀ i, HasDerivAt (normalCurve W (L i).c s)
          (∑ j, H s i j • deriv (positionCurve W (L j).c s) 0) 0 := by
  let b s i := deriv (positionCurve W (L i).c s) 0
  let v s i := deriv (normalCurve W (L i).c s) 0
  have hw' := hw t (Ioo_subset_Ico_self ht)
  have hb (i) : DifferentiableAt ℝ (fun s => b s i) t := by
    obtain ⟨_, h, _⟩ := Motion.mixed (position_smooth hw' (L i).labels)
    exact h.differentiableAt
  have hv (i) : DifferentiableAt ℝ (fun s => v s i) t := by
    obtain ⟨_, h, _⟩ := Motion.mixed ((L i).smooth_normal hw')
    exact h.differentiableAt
  have he : b t = e := funext fun i => (L i).basis_initial
  have hh := eventually_all.mpr fun i => (L i).spatial_differentials hw ht
  have h₀ (i) : v t i = (W t).κ y i • b t i := by
    have hc : v t i = fderiv ℝ (G.N t) ((W t).X y) (b t i) :=
      (hh.self_of_nhds i).2.deriv
    rw [hc,he,ha.eigen]
  have h₁ := temporal_basis (κ := fun s => (W s).κ y) (u := fun s => normal W s y)
    (L := fun s => fderiv ℝ (G.N s) ((W s).X y)) hb hv (by rw [he]; exact ha.orthogonal) h₀
  have h₂ : Tendsto (fun s : ℝ => (s,y)) (𝓝 t) (𝓝 (t,y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨H,hH,hd,hm⟩ := h₁ (by
    filter_upwards [hh,h₂.eventually G.surface] with s hs h'
    obtain ⟨_,hn,a,htan,ho,heig⟩ := h'
    refine ⟨by simp [normal],fun i => (hs i).1,fun i => (hs i).2.deriv,a,?_,ho,heig⟩
    rw [hn] at htan
    exact htan)
  refine ⟨H,hH,hd,?_⟩
  filter_upwards [hh,hm] with s hs hs'
  exact ⟨hs'.1, fun i => (hs i).2.congr_deriv ((hs i).2.deriv.symm.trans (hs'.2 i))⟩

structure Aligned (G : DistanceTube W t y) (P : PrincipalFields n) : Prop where
  basis : PrincipalBasis (G.N t) ((W t).X y) ((W t).κ y) (P.e t y)
  derivative : ∀ a b c, P.T t y a b c =
    third (G.N t) ((W t).X y) (P.e t y a) (P.e t y b) (P.e t y c)

namespace Aligned
variable {P : PrincipalFields n} (hP : G.Aligned P)

def connection (hP : G.Aligned P) (k : ℕ) (φ : Ambient n → ℝ) :
    Covariant (P.frame k φ W t y) :=
  UnitGradient.covariant G.gradient hP.basis.orthogonal hP.basis.eigen hP.derivative

theorem spatial_curve (k : ℕ) (φ : Ambient n → ℝ) (L : G.Lift y (P.e t y) i) :
    ∃ D : SpatialCurve (P.frame k φ W) t y (hP.connection k φ) i,
      D.c = L.c ∧ D.W =ᶠ[𝓝 0] L.matrix ∧ D.U = L.variation := by
  classical
  let A := P.frame k φ W
  let B := fun r => if Spectral (A t (L.c r)) (L.matrix r) then L.matrix r
    else diagonalMatrix (A t (L.c r)).κ
  have he : B =ᶠ[𝓝 0] L.matrix := by
    filter_upwards [L.spectral (A := A t) G.site hP.basis.toTangentFrame (fun _ => rfl)] with r hr
    exact ite_eq_left hr
  refine ⟨⟨L.c,L.center,B,L.variation,?_,?_,?_,?_,?_⟩, rfl,he,rfl⟩
  · intro r
    unfold B
    split
    · assumption
    exact spectral_diagonal _
  · rw [he.self_of_nhds]
    funext p q
    rw [Parallel.matrix,L.start,L.initial]
    exact principal (A := P.frame k φ W t y) hP.basis.orthogonal hP.basis.eigen p q
  · filter_upwards [L.first G.gradient,he.eventually_nhds] with r hr hs
    exact hr.congr_of_eventuallyEq hs
  · intro m
    funext p q
    rw [Parallel.variation,L.start,L.initial]
    exact (hP.derivative p q m).symm
  exact L.second G.gradient

include hP in
theorem chart (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T) :
    Nonempty (P.Chart k φ W t y) := by
  classical
  have hw' := hw t (Ioo_subset_Ico_self ht)
  let L := fun i : Fin n => Classical.choice
    (lift_exists hw' G.site hP.basis.toTangentFrame i)
  choose D hc hW hU using fun i => hP.spatial_curve k φ (L i)
  obtain ⟨H,hH,hd,hm⟩ := moving_matrix hw ht hP.basis L
  let e := fun i => (L i).v
  refine ⟨{
    orthogonal := hP.basis.orthogonal
    C := hP.connection k φ
    D := D
    e := e
    initial := fun i => (L i).initial
    gauss := ?_
    geodesic := ?_
    weingarten := ?_
    transverse := ?_
    embedding := ?_
    gaussMap := ?_
    H := H
    principal := hH
    differentiable := hd
    moving := ?_ }⟩
  · intro j i
    have hh := (L j).parallel.self_of_nhds i
    apply hh.congr_deriv
    rw [(L j).initial,(L j).start,G.site.surface.self_of_nhds.2.1,
      principal (A := P.frame k φ W t y) hP.basis.orthogonal hP.basis.eigen]
  · intro i
    rw [hc]
    exact (L i).spatial_velocity
  · intro i
    rw [hc]
    filter_upwards [(L i).weingarten G.site hP.basis.toTangentFrame,hW i] with r hr hs
    rw [normalField, hs]
    exact hr
  · intro i j
    rw [hc, hU]
    filter_upwards [(L j).transverse hP.basis.toTangentFrame hw' i,hW j] with r hr hs
    rw [normalField, hs]
    exact hr
  · intro i
    rw [hc]
    exact position_smooth hw' (L i).labels
  · intro i
    rw [hc]
    exact (L i).smooth_normal hw'
  simp_rw [hc]
  exact hm

end Aligned
end DistanceTube

/-- Smooth strictly convex embeddings have all the local coordinates
used to prove Proposition 3.1 and the estimates in Section 5. -/
theorem principal_charts (hw : SolvesOn k φ W 0 T) : PrincipalFields.Charts k φ W T := by
  classical
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) (y : Directions n) :
      ∃ (G : DistanceTube W t y) (a : Fin n → Ambient n),
        PrincipalBasis (G.N t) ((W t).X y) ((W t).κ y) a := by
    obtain ⟨G⟩ := distance_tube hw ht y
    exact ⟨G,G.site.surface.self_of_nhds.2.2⟩
  choose B a ha using he
  let P : PrincipalFields n := {
    e := fun t y => if ht : t ∈ Ioo 0 T then a t ht y else 0
    T := fun t y i j l => if ht : t ∈ Ioo 0 T then
      third ((B t ht y).N t) ((W t).X y) (a t ht y i) (a t ht y j) (a t ht y l) else 0 }
  refine ⟨P,fun t ht y => ?_⟩
  have hP : (B t ht y).Aligned P := by
    constructor
    · simpa only [P, dite_eq_left ht] using ha t ht y
    · intro i j l
      simp only [P, dite_eq_left ht]
  exact hP.chart hw ht

end ChristoffelMinkowski.Spherical
