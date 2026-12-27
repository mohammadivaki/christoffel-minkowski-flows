module

public import ChristoffelMinkowski.StrictInitial
public import ChristoffelMinkowski.AreaUniqueness
public import ChristoffelMinkowski.GaussEmbedding
public import ChristoffelMinkowski.Moment
public import ChristoffelMinkowski.SmoothLabels
public import ChristoffelMinkowski.ShortExistence

/-!
# Theorem 1.1 in the inverse Gauss parametrization

We use the normal speed (1.4) for the embeddings and the normalization
in (6.6) for the limit. The assertion of smooth convergence concerns the
centered hypersurfaces in the inverse Gauss parametrization.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ}
    {φ : Ambient n → ℝ} {X : C(Directions n, Ambient n)}

/-- A smooth solution of (1.1) in the inverse Gauss parametrization.
The differential has the stated positive principal radii. -/
structure SmoothSolution (k : ℕ) (φ : Ambient n → ℝ)
    (B : WeakLimit.Support (Ambient n) n) : Prop where
  positive : B.Strict
  density : B.Solves k φ
  support : Support.IsSupport (Approximation.body (fun u => B.s u.val)) (fun u => B.s u.val)
  compact : IsCompact (Approximation.body (fun u => B.s u.val))
  inside : 0 ∈ interior (Approximation.body (fun u => B.s u.val))
  convex : StrictConvex ℝ (Approximation.body (fun u => B.s u.val))
  smooth : ∀ u : Directions n, ContDiffAt ℝ ∞ B.gauss u.val
  embedded : IsClosedEmbedding B.embedding
  nonsingular : ∀ u, Function.Bijective (B.dGauss u)
  radii : ∀ u i, B.dGauss u (Newton.basis B u i) = B.radii u i • Newton.basis B u i
  outward : Embedding.Outward B.embedding id
  boundary : range B.embedding = frontier (Approximation.body (fun u => B.s u.val))
  prescribed : Prescribed k (Embedding.support B.embedding) (fun u => φ u.val)

theorem smooth_solution {B : WeakLimit.Support (Ambient n) n} (hs : B.Strict)
    (hp : B.Solves k φ) : SmoothSolution k φ B := by
  obtain ⟨hd, he, hj, hr, ho, hc, hf, hq⟩ := B.gauss_embedding hs hp
  have h : Continuous (fun u : Directions n => B.s u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      (B.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  refine ⟨hs, hp, B.body_support hs, Approximation.compact_body h,
    (Approximation.mem_interior_iff h).mpr ?_, hc, hd, he, hj, hr, ho, hf, hq⟩
  intro u
  simpa only [Homotopy.gap, inner_zero_left, sub_zero] using B.positive u

/-- Theorem 1.1 with the normalization in (6.6). The input X fixes
the original parametrization. We prove convergence of the centered
hypersurfaces in the inverse Gauss parametrization. -/
theorem theorem_1_1 (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial X) :
    ∃ W : ℝ → Slice n, (W 0).X = X ∧
      (∀ t, 0 ≤ t → SolvesAt k φ W t) ∧
      (∀ t, 0 ≤ t → IsClosedEmbedding (W t).X ∧ Immersed (W t).X ∧
        (∀ y, HasDerivAt (fun r => (W r).X y)
          (speed (area n) k (W t).p (fun u => φ u.val) ((W t).ν y) • ((W t).ν y).val) t) ∧
        IsCompact (body (W t)) ∧ StrictConvex ℝ (body (W t)) ∧ (interior (body (W t))).Nonempty ∧
        range (W t).X = frontier (body (W t))) ∧
      (∀ V : ℝ → Slice n, (V 0).X = X → (∀ t, 0 ≤ t → SolvesAt k φ V t) →
        EqOn W V (Ici 0)) ∧ Converges k φ W ∧
      ∃ γ : ℝ, 0 < γ ∧ ∃ (D : WeakLimit.Support (Ambient n) n)
        (B : ℝ → WeakLimit.Support (Ambient n) n),
        SmoothSolution k (fun w => γ * φ w) D ∧
        centroid (Approximation.body (fun u : Directions n => D.s u.val)) = 0 ∧
        γ = pairing (area n) (Embedding.support (W 0).X) (W 0).p /
          pairing (area n) (fun u => D.s u.val) (fun u => φ u.val) ∧
        (∀ t, 0 ≤ t → (B t).Strict ∧
          ∃ ν : Directions n ≃ₜ Directions n, (∀ y, ν y = (W t).ν y) ∧
            SmoothOnSphere ν ∧ SmoothOnSphere ν.symm ∧
            ∀ u, (B t).embedding u = (W t).X (ν.symm u) - centroid (body (W t))) ∧
        ∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (B t).gauss)
          (iteratedFDeriv ℝ m D.gauss) atTop (sphere (0 : Ambient n) 1) := by
  obtain ⟨Z, hz, H, hf, hc⟩ := continuation (Short.short_time hk hkn hd) hk hkn hd (hx.initial k)
  obtain ⟨W, h₀, hw, hu⟩ := exists_unique_on_nonnegative hk hkn H
  obtain ⟨F⟩ := support_path_of_finite (fun T hT =>
    hf.lift T hT W h₀ (fun t ht => hw t ht.1))
  obtain ⟨hb⟩ := F.orbit_bounds hk hkn H h₀ hw (hc.uniform W h₀ hw) hd (Newton.stokes n).guanMa
  have hl := F.converges hk hkn hd hw hb (AFJ.of_area hk hkn)
  have hlimit := hl
  obtain ⟨B, D, hr, hs, hz', htend, γ, hγ, hq, hp, _⟩ := hl
  have he : Prescribed k (fun u : Directions n => D.s u.val) (fun u => pk k (D.radii u)) :=
    fun u => ⟨_, ⟨hs u, D.principal u⟩, rfl⟩
  have hscale : D.Solves k (fun w => γ * φ w) :=
    fun u => congrFun (he.density_unique hp) u
  refine ⟨W, (congrArg Slice.X h₀).trans hz, hw, ?_,
    fun V hv => hu V (hv.trans hz.symm), hlimit, γ, hγ, D, B, smooth_solution hs hscale, hz', hq, ?_, htend⟩
  · intro t ht
    exact ⟨(W t).X.continuous.isClosedEmbedding (hw t ht).injective, (hw t ht).smooth,
      (hw t ht).normal_motion hkn,
      Approximation.compact_body (Embedding.support (W t).X).continuous,
      (hw t ht).strictConvex, (hw t ht).interior, range_eq_frontier (hw t ht)⟩
  · intro t ht
    have hh : range (B t).embedding =
        range (fun y => (1 : ℝ) • ((W t).X y - centroid (body (W t)))) := by
      simp only [one_smul]
      exact (hr t ht).2.symm
    obtain ⟨ν, hn, hν, hi, hν'⟩ :=
      smooth_normal_parameters (hr t ht).1 (hw t ht) zero_lt_one hh
    exact ⟨(hr t ht).1, ν, hn, hν, hi, by simpa only [one_smul] using hν'⟩

/-- Dilation of the centered family by the constant in (6.6).
The limiting hypersurface after this dilation solves (1.1). -/
theorem theorem_1_1_rescaled (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial X) :
    ∃ W : ℝ → Slice n, (W 0).X = X ∧
      (∀ t, 0 ≤ t → SolvesAt k φ W t) ∧
      (∀ t, 0 ≤ t → IsClosedEmbedding (W t).X ∧ Immersed (W t).X ∧
        (∀ y, HasDerivAt (fun r => (W r).X y)
          (speed (area n) k (W t).p (fun u => φ u.val) ((W t).ν y) • ((W t).ν y).val) t) ∧
        IsCompact (body (W t)) ∧ StrictConvex ℝ (body (W t)) ∧ (interior (body (W t))).Nonempty ∧
        range (W t).X = frontier (body (W t))) ∧
      (∀ V : ℝ → Slice n, (V 0).X = X → (∀ t, 0 ≤ t → SolvesAt k φ V t) →
        EqOn W V (Ici 0)) ∧ Converges k φ W ∧
      ∃ γ : ℝ, 0 < γ ∧ ∃ (D : WeakLimit.Support (Ambient n) n)
        (B : ℝ → WeakLimit.Support (Ambient n) n), SmoothSolution k φ D ∧
        LimitScale k φ W γ D ∧
        (∀ t, 0 ≤ t → (B t).Strict ∧
          ∃ ν : Directions n ≃ₜ Directions n, (∀ y, ν y = (W t).ν y) ∧
            SmoothOnSphere ν ∧ SmoothOnSphere ν.symm ∧
            ∀ u, (B t).embedding u =
              γ ^ (-(1 : ℝ) / k) • ((W t).X (ν.symm u) - centroid (body (W t)))) ∧
        ∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (B t).gauss)
          (iteratedFDeriv ℝ m D.gauss) atTop (sphere (0 : Ambient n) 1) := by
  obtain ⟨W, h₀, hw, hgeom, hu, hl, _⟩ := theorem_1_1 hk hkn hd hx
  obtain ⟨γ, hγ, D, B, hs, hp, hscale, him, htend⟩ := hl.rescaled hk hd.positive
  exact ⟨W, h₀, hw, hgeom, hu, hl, γ, hγ, D, B, smooth_solution hs hp,
    hscale, fun t ht => ⟨(him t ht).1, smooth_normal_parameters (him t ht).1 (hw t ht)
      (Real.rpow_pos_of_pos hγ _) (him t ht).2⟩, htend⟩

end ChristoffelMinkowski.Spherical
