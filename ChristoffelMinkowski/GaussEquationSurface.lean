module

public import ChristoffelMinkowski.GaussEquationCoordinates
public import ChristoffelMinkowski.TubeChart

/-!
# Ambient extensions on a distance tube

The tangential derivative of an ambient extension depends only on its
restriction to the hypersurface. We verify this by following a geodesic
in each principal direction in the zero level of the signed distance.
In particular, tangency on the hypersurface suffices in the Gauss formula
and the curvature calculation.
-/

@[expose] public section
noncomputable section

open Filter Topology VectorField
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.DistanceTube

open UnitGradient Continuation Motion

variable {n : ℕ} {W : ℝ → Slice n} {t : ℝ} {y z : Directions n}
    {G : DistanceTube W t y} {X Y Z : Ambient n → Ambient n}

namespace Site

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : Ambient n → H} {v : Ambient n}

theorem derivative_eq_of_level (hG : G.Site z)
    (hf : DifferentiableAt ℝ f ((W t).X z)) (hg : DifferentiableAt ℝ g ((W t).X z))
    (he : ∀ᶠ p in 𝓝 ((W t).X z), G.d t p = 0 → f p = g p)
    (hv : ⟪G.N t ((W t).X z),v⟫ = 0) :
    fderiv ℝ f ((W t).X z) v = fderiv ℝ g ((W t).X z) v := by
  obtain ⟨hd,_,a,ha⟩ := hG.surface.self_of_nhds
  have heq (i : Fin n) : fderiv ℝ f ((W t).X z) (a i) = fderiv ℝ g ((W t).X z) (a i) := by
    obtain ⟨L⟩ := hG.gradient.parallel_exists a i
    have hl := L.level hG.gradient ha.tangent (d := G.d t) (hG.distance.mono fun _ h => h.1)
    have hc : f ∘ L.z =ᶠ[𝓝 0] g ∘ L.z := by
      filter_upwards [L.tends.eventually he, hl] with r hr hs
      exact hr (hs.trans hd)
    have ht : HasDerivAt L.z (a i) 0 := by
      simpa only [L.initial] using L.tangent.self_of_nhds
    exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht L.start.symm).unique
      ((hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht L.start.symm).congr_of_eventuallyEq hc)
  rw [← ha.expansion v hv]
  simp only [map_sum, map_smul, heq]

/-- Express equality on a neighborhood in the hypersurface in terms of its labels. -/
theorem derivative_eq_of_surface (hG : G.Site z) (hi : Function.Injective (W t).X)
    (hf : DifferentiableAt ℝ f ((W t).X z)) (hg : DifferentiableAt ℝ g ((W t).X z))
    (he : ∀ᶠ q in 𝓝 z, f ((W t).X q) = g ((W t).X q))
    (hv : ⟪G.N t ((W t).X z),v⟫ = 0) :
    fderiv ℝ f ((W t).X z) v = fderiv ℝ g ((W t).X z) v := by
  rw [((W t).X.continuous.isClosedEmbedding hi).isInducing.nhds_eq_comap z,
    eventually_comap] at he
  refine hG.derivative_eq_of_level hf hg ?_ hv
  filter_upwards [he,hG.distance] with p hp hd
  intro hz
  obtain ⟨q,hq⟩ := hd.2 hz
  simpa only [hq] using hp q hq

theorem covDeriv_congr (hG : G.Site z) (hi : Function.Injective (W t).X)
    (hY : DifferentiableAt ℝ Y ((W t).X z)) (hZ : DifferentiableAt ℝ Z ((W t).X z))
    (he : ∀ᶠ q in 𝓝 z, Y ((W t).X q) = Z ((W t).X q))
    (ht : ⟪G.N t ((W t).X z),X ((W t).X z)⟫ = 0) :
    covDeriv (G.N t) X Y ((W t).X z) = covDeriv (G.N t) X Z ((W t).X z) := by
  rw [covDeriv, covDeriv, hG.derivative_eq_of_surface hi hY hZ he ht]

/-- The extension can have a nonzero normal component away from the hypersurface. -/
theorem tangentExtension (hG : G.Site z) (hi : Function.Injective (W t).X)
    (hX : DifferentiableAt ℝ X ((W t).X z))
    (ht : ∀ᶠ q in 𝓝 z, ⟪normal W t q,X ((W t).X q)⟫ = 0) :
    TangentExtension (G.N t) X ((W t).X z) := by
  have he : ∀ᶠ q in 𝓝 z, ⟪G.N t ((W t).X q),X ((W t).X q)⟫ = 0 := by
    filter_upwards [hG.surface,ht] with q hq htq
    rw [hq.2.1, htq]
  refine ⟨he.self_of_nhds, fun v hv => ?_⟩
  have hd := (hG.gradient.smooth.differentiableAt (by norm_num)).inner ℝ hX
  rw [hG.derivative_eq_of_surface hi hd (differentiableAt_const (0:ℝ)) he hv,
    fderiv_const_apply]
  rfl

theorem gauss_formula (hG : G.Site z) (hi : Function.Injective (W t).X)
    (hX : DifferentiableAt ℝ X ((W t).X z))
    (htX : ∀ᶠ q in 𝓝 z, ⟪normal W t q,X ((W t).X q)⟫ = 0)
    (htY : ⟪normal W t z,Y ((W t).X z)⟫ = 0) :
    fderiv ℝ X ((W t).X z) (Y ((W t).X z)) =
      covDeriv (G.N t) Y X ((W t).X z) -
      form (G.N t) ((W t).X z) (X ((W t).X z)) (Y ((W t).X z)) • normal W t z := by
  rw [← hG.surface.self_of_nhds.2.1] at htY ⊢
  exact hG.gradient.gauss_formula hX (hG.tangentExtension hi hX htX) htY

theorem gauss_curvature (hG : G.Site z) (hi : Function.Injective (W t).X)
    (hX : DifferentiableAt ℝ X ((W t).X z)) (hY : DifferentiableAt ℝ Y ((W t).X z))
    (hZ : ContDiffAt ℝ 2 Z ((W t).X z))
    (htX : ⟪normal W t z,X ((W t).X z)⟫ = 0) (htY : ⟪normal W t z,Y ((W t).X z)⟫ = 0)
    (htZ : ∀ᶠ q in 𝓝 z, ⟪normal W t q,Z ((W t).X q)⟫ = 0) :
    curvature (G.N t) X Y Z ((W t).X z) =
      form (G.N t) ((W t).X z) (Y ((W t).X z)) (Z ((W t).X z)) •
        fderiv ℝ (G.N t) ((W t).X z) (X ((W t).X z)) -
      form (G.N t) ((W t).X z) (X ((W t).X z)) (Z ((W t).X z)) •
        fderiv ℝ (G.N t) ((W t).X z) (Y ((W t).X z)) := by
  rw [← hG.surface.self_of_nhds.2.1] at htX htY
  exact hG.gradient.gauss_curvature hX hY hZ htX htY
    (hG.tangentExtension hi (hZ.differentiableAt (by norm_num)) htZ)

end Site

theorem smooth_tangentField (G : DistanceTube W t y) (v : Ambient n) :
    ContDiffAt ℝ ∞ (tangentField (G.N t) v) ((W t).X y) :=
  tangentField_smooth
    (G.smooth.comp (f := fun z => (t,z)) _ (contDiffAt_const.prodMk contDiffAt_id)) v

theorem tangentField_on_surface (G : DistanceTube W t y) (v : Ambient n) :
    ∀ᶠ q in 𝓝 y, ⟪normal W t q,tangentField (G.N t) v ((W t).X q)⟫ = 0 := by
  filter_upwards [G.site_near] with q hq
  rw [← hq.surface.self_of_nhds.2.1]
  exact (hq.gradient.tangentField_tangent v).tangent

end ChristoffelMinkowski.Spherical.DistanceTube
