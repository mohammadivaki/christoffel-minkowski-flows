module

public import ChristoffelMinkowski.TubeChart
public import ChristoffelMinkowski.NormalComparison
public import ChristoffelMinkowski.Stokes
public import ChristoffelMinkowski.ChartAnalysis

/-!
# The hypotheses in the continuation argument

The initial surface is described by a smooth embedding and its radial
graph. We start it by the same short-time existence assertion as in the
restart argument. Each estimate prior to continuation is applied on a
finite interval.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {Z : Slice n} {A : SupportSpace E n k}
    {X : C(Directions n, Ambient n)}

/-- A smooth strictly convex initial embedding with a radial parametrization. -/
def InitialEmbedding (k : ℕ) (X : C(Directions n, Ambient n)) : Prop :=
  ∃ (Y : Slice n) (δ D : ℝ) (K : Set (Fin n → ℝ)) (B : ℕ → ℝ),
    X = Y.X ∧ 0 < δ ∧ 0 < D ∧ IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 < v i) ∧ Initial k Y δ D K B

theorem InitialEmbedding.start (hx : InitialEmbedding k X) (hl : ShortTime k φ) :
    ∃ Z : Slice n, Z.X = X ∧ (lifetimes k φ Z).Nonempty := by
  obtain ⟨Y, δ, D, K, B, rfl, hδ, hD, hK, hp, hi⟩ := hx
  obtain ⟨η, hη, h⟩ := hl δ D hδ hD K hK hp B
  obtain ⟨V, hv, hs⟩ := h 0 Y hi
  exact ⟨V 0, hv.symm, 0 + η, by simpa, V, rfl, hs⟩

theorem SizeBounds.geometry {P : Continuation.Bounds} (hb : SizeBounds k φ Z P) (hkn : k ≤ n)
    (hk : 0 < k) (hd : WeakLimit.StrictData (area n) k φ)
    (hf : LocalSupports A φ Z) (ha : AnisotropyBounds k φ P.G P.H)
    (T : ℝ) (ht : 0 < T) (W) (h₀ : W 0 = Z) (hw : SolvesOn k φ W 0 T) : Geometry k P W T := by
  obtain ⟨F⟩ := hf.lift T ht W h₀ hw
  refine ⟨fun t h => range_eq_frontier (hw t h), F.continuous_support,
    fun t h => hb.inradius ⟨T, W, h₀, hw, t, h⟩,
    fun t h => hb.diameter ⟨T, W, h₀, hw, t, h⟩, F.continuous_speed hkn hw,
    continuous_normals hw, fun t h => hb.pinching ⟨T, W, h₀, hw, t, h⟩,
    fun t h y => ?_⟩
  obtain ⟨D⟩ := (principal_charts hw).spatial
          (hk.trans_le hkn) hd hw t h y
  exact D.point hk hkn hd hb ha h₀ hw h

/-- Estimates through Section 5, before constructing a maximal solution. -/
theorem initial_estimates (L : ShortTime k φ)
    (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hx : InitialEmbedding k X) :
    ∃ Z : Slice n, Z.X = X ∧ ∃ P : Continuation.Bounds,
      (lifetimes k φ Z).Nonempty ∧ LocalSupports (Space.model n k hk) φ Z ∧
        SizeBounds k φ Z P ∧ AnisotropyBounds k φ P.G P.H := by
  obtain ⟨Z, hz, hstart⟩ := hx.start L
  have hf : LocalSupports (Space.model n k hk) φ Z := by
    constructor
    · intro T _ W _ hw
      exact Space.finiteSupports hk hw (fun t h => (hw t h).interior)
        (smooth_supports hw)
    · intro T ht W h₀ hw
      obtain ⟨t, h₁, h₂⟩ := exists_between ht
      obtain ⟨y⟩ := directions_nonempty n
      obtain ⟨D⟩ := (principal_charts hw).spatial
          (hk.trans_le hkn) hd hw t ⟨h₁, h₂⟩ y
      exact ⟨D.R⟩
  obtain ⟨g, h, hg, hh, ha⟩ := anisotropy_constants (hk.trans_le hkn) hd
  obtain ⟨P, hG, hH, hb⟩ := finite_size hk hkn hd hstart hf (Newton.stokes n).guanMa g h hg hh
  have ha' : AnisotropyBounds k φ P.G P.H := by rwa [hG, hH]
  exact ⟨Z,hz,P,hstart,hf,hb,ha'⟩

theorem continuation (L : ShortTime k φ)
    (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hx : InitialEmbedding k X) :
    ∃ Z : Slice n, Z.X = X ∧ ∃ H : Theory k φ Z,
      LocalSupports (Space.model n k hk) φ Z ∧ ChartTheory k φ Z H.P := by
  obtain ⟨Z,hz,P,hstart,hf,hb,ha'⟩ := initial_estimates L hk hkn hd hx
  have hc := chart_theory hk hkn hd hb ha'
  exact ⟨Z, hz, ⟨hstart, (short_embedding_uniqueness hk hkn hd).unique, L, P,
    hb.geometry hkn hk hd hf ha', hc.charts⟩, hf, hc⟩

end ChristoffelMinkowski.Spherical
