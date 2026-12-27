module

public import ChristoffelMinkowski.GaussEquationSurface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel

/-!
# Local coordinates with a prescribed orthonormal frame

We use orthogonal projection onto the tangent plane for the local coordinates.
To invert this projection, adjoin the signed distance as the last coordinate.
The resulting map has identity differential at the base point.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.DistanceTube

open UnitGradient Continuation

variable {n : ℕ} {W : ℝ → Slice n} {t : ℝ} {y : Directions n}
    {a : Fin n → Ambient n} (G : DistanceTube W t y)

private def plane (a : Fin n → Ambient n) : (Fin n → ℝ) →L[ℝ] Ambient n :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (a i)

private theorem plane_apply (a : Fin n → Ambient n) (p : Fin n → ℝ) :
    plane a p = ∑ i, p i • a i := by
  simp only [plane, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

private theorem plane_axis (a : Fin n → Ambient n) (i : Fin n) :
    plane a (Pi.single i (1:ℝ)) = a i := by
  simp [plane_apply, Pi.single_apply, ite_smul]

/-- Coordinates of orthogonal projection to the tangent plane at x. -/
def planeCoords (a : Fin n → Ambient n) (x z : Ambient n) (i : Fin n) :=
  ⟪z - x,a i⟫

private def flatten (z : Ambient n) :=
  let x := (W t).X y
  let u := G.N t x
  z + (G.d t z - ⟪u,z - x⟫) • u

private theorem flatten_center : G.flatten ((W t).X y) = (W t).X y := by
  simp only [flatten, G.site.surface.self_of_nhds.1, sub_self, inner_zero_right,
    zero_smul, add_zero]

private theorem flatten_normal (z : Ambient n) :
    ⟪G.N t ((W t).X y),G.flatten z - (W t).X y⟫ = G.d t z := by
  simp only [flatten, add_sub_right_comm, inner_add_right, real_inner_smul_right,
    G.gradient.unit.self_of_nhds, mul_one, add_sub_cancel]

private theorem flatten_tangent (ha : TangentFrame (G.N t ((W t).X y)) a) (z : Ambient n) :
    planeCoords a ((W t).X y) (G.flatten z) = planeCoords a ((W t).X y) z := by
  funext i
  simp only [planeCoords, flatten, add_sub_right_comm, inner_add_left,
    real_inner_smul_left, ha.tangent, mul_zero, add_zero]

private theorem distance_smooth : ContDiffAt ℝ ∞ (G.d t) ((W t).X y) := by
  have hn : ContDiffAt ℝ ∞ (G.N t) ((W t).X y) :=
    G.smooth.comp (f := fun z => (t,z)) _ (contDiffAt_const.prodMk contDiffAt_id)
  have he : ContDiffAt ℝ ∞ (fun z => innerSL ℝ (G.N t z)) ((W t).X y) :=
    (innerSL ℝ (E := Ambient n)).contDiff.comp_contDiffAt _ hn
  apply contDiffAt_infty.mpr
  intro m
  have hd : ContDiffAt ℝ (↑m + 1) (G.d t) ((W t).X y) :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,eventually_iff_exists_mem.mp
      (G.site.distance.mono fun _ h => h.1),contDiffAt_infty.mp he m⟩
  exact hd.of_le (by simp)

private theorem inverse_flatten :
    ∃ L : Ambient n → Ambient n, L ((W t).X y) = (W t).X y ∧
      ContDiffAt ℝ ∞ L ((W t).X y) ∧
      HasFDerivAt L (ContinuousLinearMap.id ℝ (Ambient n)) ((W t).X y) ∧
      (∀ᶠ z in 𝓝 ((W t).X y), L (G.flatten z) = z) ∧
      ∀ᶠ z in 𝓝 ((W t).X y), G.flatten (L z) = z := by
  let x := (W t).X y
  let u := G.N t x
  have hs : ContDiffAt ℝ ∞ G.flatten x :=
    contDiffAt_id.add ((G.distance_smooth.sub
      (contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const)
  have he : HasFDerivAt (fun z => ⟪u,z - x⟫) (innerSL ℝ u) x := by
    exact (innerSL ℝ u).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  let A := ContinuousLinearEquiv.refl ℝ (Ambient n)
  have hd : HasFDerivAt G.flatten (A : Ambient n →L[ℝ] Ambient n) x := by
    refine ((hasFDerivAt_id x).add
      ((G.site.distance.self_of_nhds.1.sub he).smul_const u)).congr_fderiv ?_
    ext1 v
    change v + (⟪u,v⟫ - ⟪u,v⟫) • u = v
    rw [sub_self, zero_smul, add_zero]
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  have hd' := hs.hasStrictFDerivAt hd hn
  have hx : G.flatten x = x := G.flatten_center
  refine ⟨hs.localInverse hd hn, ?_, ?_, ?_, hd'.eventually_left_inverse, ?_⟩
  · simpa only [hx] using hs.localInverse_apply_image hd hn
  · simpa only [hx] using hs.to_localInverse hd hn
  · have hh := hd'.to_localInverse.hasFDerivAt
    rw [hx] at hh
    exact hh
  · have hh := hd'.eventually_right_inverse
    rw [hx] at hh
    exact hh

private theorem parametrize (ha : TangentFrame (G.N t ((W t).X y)) a) :
    ∃ F : (Fin n → ℝ) → Ambient n, F 0 = (W t).X y ∧ ContDiffAt ℝ ∞ F 0 ∧
      HasFDerivAt F (plane a) 0 ∧
      (∀ᶠ p in 𝓝 0, G.d t (F p) = 0 ∧ planeCoords a ((W t).X y) (F p) = p) ∧
      ∀ᶠ z in 𝓝 ((W t).X y), G.d t z = 0 → F (planeCoords a ((W t).X y) z) = z := by
  let x := (W t).X y
  let u := G.N t x
  obtain ⟨L,hL,hs,hd,hl,hr⟩ := G.inverse_flatten
  let Q := fun p => x + plane a p
  have hq : Q 0 = x := by simp [Q]
  have hq' : HasFDerivAt Q (plane a) 0 := (plane a).hasFDerivAt.const_add x
  have ht : Tendsto Q (𝓝 0) (𝓝 x) := hq ▸ hq'.continuousAt.tendsto
  refine ⟨L ∘ Q, by rw [Function.comp_apply, hq]; exact hL,
    ContDiffAt.comp 0 (by rw [hq]; exact hs) (contDiffAt_const.add (plane a).contDiff.contDiffAt),
    ?_, ?_, ?_⟩
  · have hh : HasFDerivAt L (ContinuousLinearMap.id ℝ (Ambient n)) (Q 0) := by
      rw [hq]; exact hd
    exact hh.comp 0 hq'
  · filter_upwards [ht.eventually hr] with p hp
    constructor
    · rw [Function.comp_apply, ← G.flatten_normal, hp]
      change ⟪u, x + plane a p - x⟫ = 0
      simp only [add_sub_cancel_left, plane_apply, inner_sum, real_inner_smul_right,
        show ∀ i, ⟪u,a i⟫ = 0 from ha.tangent, mul_zero, Finset.sum_const_zero]
    · rw [Function.comp_apply, ← G.flatten_tangent ha, hp]
      funext i
      change ⟪x + plane a p - x,a i⟫ = p i
      simp [plane_apply, sum_inner, real_inner_smul_left, ha.orthogonal]
  · filter_upwards [hl] with z hz
    intro hd
    have he : plane a (planeCoords a x z) = project (G.N t) x (z - x) := by
      rw [plane_apply]
      have hh := ha.expansion _ (G.gradient.project_tangent (z - x))
      simpa only [planeCoords, project_apply, inner_sub_left,
        real_inner_smul_left, ha.tangent, mul_zero, sub_zero, x] using hh
    have hf : Q (planeCoords a x z) = G.flatten z := by
      change x + plane a (planeCoords a x z) = z + (G.d t z - ⟪u,z - x⟫) • u
      rw [he, project_apply, hd, zero_sub, neg_smul]
      dsimp only [u]
      abel
    exact (congrArg L hf).trans hz

/-- The coordinate fields are smooth ambient extensions at the specified
point. They restrict to the coordinate vectors in a neighborhood. -/
theorem coordinate_frame (ha : TangentFrame (G.N t ((W t).X y)) a) :
    ∃ (F : (Fin n → ℝ) → Ambient n) (B : Fin n → Ambient n → Ambient n),
      F 0 = (W t).X y ∧ ContDiffAt ℝ ∞ F 0 ∧
      (∀ i, B i ((W t).X y) = a i ∧ ContDiffAt ℝ ∞ (B i) ((W t).X y)) ∧
      (∀ᶠ p in 𝓝 0, G.d t (F p) = 0 ∧ (∃ q, (W t).X q = F p) ∧
        planeCoords a ((W t).X y) (F p) = p ∧
        CoordinateFrame (G.N t) F p (fun i => Pi.single i 1) B) ∧
      ∀ᶠ z in 𝓝 ((W t).X y), G.d t z = 0 → F (planeCoords a ((W t).X y) z) = z := by
  let x := (W t).X y
  let c := planeCoords a x
  let b := fun i : Fin n => (Pi.single i (1:ℝ) : Fin n → ℝ)
  obtain ⟨F,hF,hs,hd,hr,hl⟩ := G.parametrize ha
  have ht : Tendsto F (𝓝 0) (𝓝 x) := by
    simpa only [x,hF] using hs.continuousAt.tendsto
  let B := fun i z => fderiv ℝ F (c z) (b i)
  have hc : c x = 0 := by ext; simp [c, planeCoords]
  have hc' : ContDiffAt ℝ ∞ c x :=
    contDiffAt_pi.mpr fun _ => (contDiffAt_id.sub contDiffAt_const).inner ℝ contDiffAt_const
  have hv (i) : B i x = a i := by
    rw [show B i x = fderiv ℝ F (c x) (b i) from rfl, hc, hd.fderiv]
    exact plane_axis a i
  have hb (i) : ContDiffAt ℝ ∞ (B i) x := by
    have hh : ContDiffAt ℝ ∞ (fderiv ℝ F) (c x) := by
      rw [hc]
      exact hs.fderiv_right (by simp)
    exact (hh.comp x hc').clm_apply contDiffAt_const
  have he : ∀ᶠ p in 𝓝 0, ∀ i, B i (F p) = fderiv ℝ F p (b i) := by
    filter_upwards [hr] with p hp
    intro i
    change fderiv ℝ F (planeCoords a ((W t).X y) (F p)) (b i) = _
    rw [hp.2]
  have hm : ContDiffAt ℝ 2 F 0 := hs.of_le (by simp)
  have hg : ∀ᶠ p in 𝓝 0, ∀ i, ⟪G.N t (F p),B i (F p)⟫ = 0 := by
    filter_upwards [he,hr.eventually_nhds,hm.eventually (by simp),
      ht.eventually G.site.distance] with p hp hq hm' hd'
    have hz : G.d t ∘ F =ᶠ[𝓝 p] fun _ => 0 := hq.mono fun _ h => h.1
    have hf := hz.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp p hd'.1.differentiableAt (hm'.differentiableAt (by norm_num)),
      hd'.1.fderiv, fderiv_const_apply] at hf
    intro i
    rw [hp]
    exact DFunLike.congr_fun hf (b i)
  have ho : Orthonormal ℝ a := orthonormal_iff_ite.mpr ha.orthogonal
  have hi : Tendsto (fun p i => B i (F p)) (𝓝 0) (𝓝 a) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    rw [← hv i]
    exact (hb i).continuousAt.tendsto.comp ht
  have hb' : ∀ᶠ p in 𝓝 0, ∀ i, ContDiffAt ℝ 2 (B i) (F p) := by
    refine eventually_all.mpr fun i => ht.eventually ?_
    exact ((hb i).of_le (m := 2) (by simp)).eventually (by simp)
  refine ⟨F,B,hF,hs,fun i => ⟨hv i,hb i⟩,?_,hl⟩
  filter_upwards [hr,ht.eventually G.site.distance,hm.eventually (by simp),hb',
    he.eventually_nhds,hg.eventually_nhds,hi.eventually ho.linearIndependent.eventually]
    with p hp hd' hm' hs' he' hg' hi'
  exact ⟨hp.1,hd'.2 hp.1,hp.2,hm',hs',fun i => he'.mono fun _ h => h i,
    fun i => hg'.mono fun _ h => h i,hi'⟩

end ChristoffelMinkowski.Spherical.DistanceTube
