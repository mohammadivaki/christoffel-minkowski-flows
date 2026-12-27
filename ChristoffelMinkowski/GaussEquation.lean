module

public import ChristoffelMinkowski.GaussEquationChart
public import ChristoffelMinkowski.EndpointEvolutionSpace

/-!
# The Gauss equation in a principal frame

For the principal basis used in Lemma 2.1, the curvature of the induced
connection has components `Evolution.R`. At any time slice we construct
local coordinates with prescribed principal basis at the center. The
coordinate fields extend smoothly at this point. We use them to realize
both identities of p. 2378, including at the initial time.
-/

@[expose] public section
noncomputable section

open Filter Topology VectorField Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Evolution Pinching UnitGradient Continuation Motion

variable {n : ℕ} {N : Ambient n → Ambient n} {x : Ambient n}
    {a : Fin n → Ambient n} {A : Pinching.Frame n}

namespace PrincipalBasis

variable (ha : PrincipalBasis N x A.κ a) (hN : UnitGradient N x)

include ha hN in
theorem gauss_curvature (i j k : Fin n) :
    curvature N (tangentField N (a i)) (tangentField N (a j)) (tangentField N (a k)) x =
      h A j k • (A.κ i • a i) - h A i k • (A.κ j • a j) := by
  have hd (m) : ContDiffAt ℝ 2 (tangentField N (a m)) x :=
    (tangentField_smooth hN.smooth _).of_le (by norm_num)
  rw [hN.gauss_curvature ((hd i).differentiableAt (by norm_num))
      ((hd j).differentiableAt (by norm_num)) (hd k) (hN.tangentField_tangent _).tangent
      (hN.tangentField_tangent _).tangent (hN.tangentField_tangent _),
    tangentField_value (ha.tangent i), tangentField_value (ha.tangent j),
    tangentField_value (ha.tangent k), ha.eigen, ha.eigen,
    principal ha.orthogonal ha.eigen, principal ha.orthogonal ha.eigen]

include ha hN in
/-- The four covariant components of curvature coincide with those of the
algebraic tensor in the evolution equations. -/
theorem gauss_inner (i j k l : Fin n) :
    ⟪curvature N (tangentField N (a i)) (tangentField N (a j)) (tangentField N (a k)) x,
      a l⟫ = R A i j k l := by
  rw [ha.gauss_curvature hN, ← ha.eigen, ← ha.eigen, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, mul_comm (h A j k)]
  change form N x (a i) (a l) * h A j k - h A i k * form N x (a j) (a l) = _
  rw [principal ha.orthogonal ha.eigen, principal ha.orthogonal ha.eigen, R]

include ha hN in
theorem gauss_commutator (i j k : Fin n) :
    covDeriv N (tangentField N (a i)) (covDeriv N (tangentField N (a j))
      (tangentField N (a k))) x -
    covDeriv N (tangentField N (a j)) (covDeriv N (tangentField N (a i))
      (tangentField N (a k))) x = ∑ m, R A i j k m • a m := by
  rw [← curvature_of_commute _ _ (hN.tangentField_commute (ha.tangent i) (ha.tangent j))]
  have ht : ⟪N x,curvature N (tangentField N (a i)) (tangentField N (a j))
      (tangentField N (a k)) x⟫ = 0 := by
    rw [curvature, inner_sub_right, inner_sub_right, hN.covDeriv_tangent,
      hN.covDeriv_tangent, hN.covDeriv_tangent, sub_zero, sub_zero]
  simpa only [ha.gauss_inner hN] using (ha.expansion _ ht).symm

end PrincipalBasis

variable {W : ℝ → Slice n} {t : ℝ} {y : Directions n} {k : ℕ} {φ : Ambient n → ℝ}
    {P : PrincipalFields n} {G : DistanceTube W t y}

/-- Identification in the frame used by the distance tube chart. -/
theorem DistanceTube.Aligned.gauss (hP : G.Aligned P) (k : ℕ) (φ : Ambient n → ℝ)
    (i j r l : Fin n) :
    ⟪curvature (G.N t) (tangentField (G.N t) (P.e t y i)) (tangentField (G.N t) (P.e t y j))
        (tangentField (G.N t) (P.e t y r)) ((W t).X y),P.e t y l⟫ =
      R (P.frame k φ W t y) i j r l :=
  PrincipalBasis.gauss_inner (A := P.frame k φ W t y) hP.basis G.gradient i j r l

/-- At every point of a solution, including time zero, the Gauss formula
and the two curvature identities of Section 2 hold in smooth extensions
of a local coordinate frame which is principal at the point. -/
theorem gauss_equation (hw : SolvesAt k φ W t) (y : Directions n) :
    ∃ (a : Fin n → Ambient n) (F : (Fin n → ℝ) → Ambient n)
        (B : Fin n → Ambient n → Ambient n),
      let N := Signed.N W t
      let x := (W t).X y
      let A := Endpoint.frame k φ W a t y
      PrincipalBasis N x A.κ a ∧ F 0 = x ∧ ContDiffAt ℝ ∞ F 0 ∧
      (∀ᶠ p in 𝓝 0, (∃ q, (W t).X q = F p) ∧ DistanceTube.planeCoords a x (F p) = p ∧
        CoordinateFrame N F p (fun i => Pi.single i 1) B) ∧
      (∀ᶠ q in 𝓝 y, F (DistanceTube.planeCoords a x ((W t).X q)) = (W t).X q) ∧
      (∀ i, B i x = a i ∧ ContDiffAt ℝ ∞ (B i) x ∧
        ∀ᶠ q in 𝓝 y, ⟪normal W t q,B i ((W t).X q)⟫ = 0) ∧
      (∀ i j, lieBracket ℝ (B i) (B j) x = 0 ∧
        fderiv ℝ (B i) x (B j x) = covDeriv N (B j) (B i) x - h A i j • normal W t y) ∧
      (∀ i j r, covDeriv N (B i) (covDeriv N (B j) (B r)) x -
        covDeriv N (B j) (covDeriv N (B i) (B r)) x = ∑ m, R A i j r m • a m) ∧
      ∀ i j r l, ⟪covDeriv N (B i) (covDeriv N (B j) (B r)) x -
        covDeriv N (B j) (covDeriv N (B i) (B r)) x,a l⟫ = R A i j r l := by
  let G := Endpoint.fixedTube hw y
  let x := (W t).X y
  let N := Signed.N W t
  obtain ⟨a,ha⟩ := G.site.surface.self_of_nhds.2.2
  let A := Endpoint.frame k φ W a t y
  have hN : UnitGradient N x := G.gradient
  have hb : PrincipalBasis N x A.κ a := ha
  obtain ⟨F,B,hF,hFs,hs,hq,hz⟩ := G.coordinate_frame ha.toTangentFrame
  let c := DistanceTube.planeCoords a x
  have hx := (W t).X.continuous.tendsto y
  have hl : ∀ᶠ q in 𝓝 y, F (c ((W t).X q)) = (W t).X q := by
    filter_upwards [hx.eventually hz,G.site.surface] with q hh hq'
    exact hh hq'.1
  have hc : Tendsto (fun q => c ((W t).X q)) (𝓝 y) (𝓝 0) := by
    have hc' : Continuous c := continuous_pi fun _ =>
      (continuous_id.sub continuous_const).inner continuous_const
    have he : c x = 0 := by ext; simp [c,DistanceTube.planeCoords]
    rw [← he]
    exact (hc'.tendsto x).comp hx
  have ht (i) : ∀ᶠ q in 𝓝 y, ⟪normal W t q,B i ((W t).X q)⟫ = 0 := by
    filter_upwards [hc.eventually hq, hl, G.site.surface] with q hp he hh
    have hu : ⟪N (F (c ((W t).X q))),B i (F (c ((W t).X q)))⟫ = 0 :=
      (hp.2.2.2.tangent i).self_of_nhds
    have hv : N ((W t).X q) = normal W t q := hh.2.1
    rwa [he, hv] at hu
  have hv (i) : B i x = a i := (hs i).1
  have hd (i) : DifferentiableAt ℝ (B i) x := (hs i).2.differentiableAt (by simp)
  have he (i) : TangentExtension N (B i) x := G.site.tangentExtension hw.injective (hd i) (ht i)
  have hbr (i j) : lieBracket ℝ (B i) (B j) x = 0 := by
    have hh := hq.self_of_nhds.2.2.2.commute i j
    rw [hF] at hh
    exact hh
  have hr (i j r) : covDeriv N (B i) (covDeriv N (B j) (B r)) x -
      covDeriv N (B j) (covDeriv N (B i) (B r)) x =
      curvature N (tangentField N (a i)) (tangentField N (a j)) (tangentField N (a r)) x := by
    rw [← curvature_of_commute N (B r) (hbr i j),
      hN.curvature_eq_tangentField (hd i) (hd j) ((hs r).2.of_le (by simp))
        (he i).tangent (he j).tangent (he r), hv, hv, hv]
  refine ⟨a,F,B,hb,hF,hFs,hq.mono fun _ h => h.2,hl,fun i => ⟨hv i,(hs i).2,ht i⟩,
    ?_, ?_, ?_⟩
  · intro i j
    refine ⟨hbr i j, ?_⟩
    have hn : N x = normal W t y := G.site.surface.self_of_nhds.2.1
    change fderiv ℝ (B i) x (B j x) = covDeriv N (B j) (B i) x - h A i j • normal W t y
    rw [hN.gauss_formula (hd i) (he i) (he j).tangent, hv, hv,
      principal hb.orthogonal hb.eigen, hn]
  · intro i j r
    exact (hr i j r).trans ((curvature_of_commute _ _
      (hN.tangentField_commute (hb.tangent i) (hb.tangent j))).trans (hb.gauss_commutator hN i j r))
  · intro i j r l
    exact (congrArg (fun v => ⟪v,a l⟫) (hr i j r)).trans (hb.gauss_inner hN i j r l)

end ChristoffelMinkowski.Spherical
