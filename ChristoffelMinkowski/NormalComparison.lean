module

public import ChristoffelMinkowski.SupportRegularity
public import ChristoffelMinkowski.SegmentComparison
public import ChristoffelMinkowski.SpacePath
public import ChristoffelMinkowski.TimeShift
public import ChristoffelMinkowski.LabelUniqueness

/-!
# Uniqueness of classical solutions of (1.4)

First we compare the support functions, using a common lower bound for
the radii. The same lower bound applies to the tangent balls in the
argument for equality in the original parametrization.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W V : ℝ → Slice n} {b : ℝ}

def SmoothSupports (W : ℝ → Slice n) (b : ℝ) : Prop :=
  ∃ g : ℝ → Ambient n → ℝ, (∀ t ∈ Ico 0 b, g t = extend (Embedding.support (W t).X)) ∧
    ∀ t ∈ Ico 0 b, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (t, u.val)

theorem FiniteSupports.smoothFamily {hk : 0 < k}
    (F : FiniteSupports (Space.model n k hk) W b) (hs : SmoothSupports W b) :
    Space.SmoothFamily F.x b := by
  obtain ⟨g, he, hg⟩ := hs
  refine ⟨g, fun t ht => ?_, hg⟩
  have hh : Space.S n (F.x t) = Embedding.support (W t).X := F.represented t ht
  rw [hh, he t ht]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
theorem position_unique_near (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hb : 0 < b) (h₀ : (W 0).X = (V 0).X) (hw : SolvesOn k φ W 0 b) (hv : SolvesOn k φ V 0 b)
    (hs : SmoothSupports W b) (hs' : SmoothSupports V b) :
    ∃ d > 0, ∀ t ∈ Ico 0 d, (W t).X = (V t).X := by
  obtain ⟨F⟩ := Space.finiteSupports hk hw (fun t h => (hw t h).interior) hs
  obtain ⟨G⟩ := Space.finiteSupports hk hv (fun t h => (hv t h).interior) hs'
  have hφ : Positive (fun u : Directions n => φ u.val) :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hd.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  have hx t (ht : t ∈ Ico 0 b) : Space.S n (F.x t) = Embedding.support (W t).X := F.represented t ht
  have hy t (ht : t ∈ Ico 0 b) : Space.S n (G.x t) = Embedding.support (V t).X := G.represented t ht
  have hz : (0 : ℝ) ∈ Ico 0 b := ⟨le_rfl, hb⟩
  have hp := (hw 0 hz).density
  rw [← hx _ hz] at hp
  obtain ⟨c, hc⟩ := F.inside 0 hz
  have hc' : ∀ u, 0 < Space.S n (F.x 0) u - ⟪c, u.val⟫ :=
    (Approximation.mem_interior_iff (Space.S n (F.x 0)).continuous).mp hc
  obtain ⟨T, ht, he, ρ, hρ, hr⟩ := Space.common_interval hk hkn hφ hd.smooth hb
    (F.smoothFamily hs) (G.smoothFamily hs') (fun t h => F.flow hkn hφ h (hw t h))
    (fun t h => G.flow hkn hφ h (hv t h)) hp hc' (by rw [hx _ hz, hy _ hz, h₀])
  have hi {t} (h : t ∈ Icc (0 : ℝ) T) : t ∈ Ico 0 b := ⟨h.1, h.2.trans_lt ht.2⟩
  have he' : ∀ t ∈ Icc (0 : ℝ) T, Embedding.support (W t).X = Embedding.support (V t).X :=
    fun t h => (hx t (hi h)).symm.trans ((he t h).trans (hy t (hi h)))
  refine ⟨T, ht.1, fun t h => position_eq_of_support hw hv h₀ ht.1 ht.2 he' hρ ?_
    t ⟨h.1, h.2.le⟩⟩
  intro r h'
  rw [← hx _ (hi h')]
  exact hr r h'

theorem short_embedding_uniqueness_of_support (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hs : ∀ b : ℝ, 0 < b → ∀ W, SolvesOn k φ W 0 b → SmoothSupports W b) :
    ShortEmbeddingUniqueness k φ :=
  short_of_zero fun b hb W V h₀ hw hv =>
    position_unique_near hk hkn hd hb h₀ hw hv (hs b hb W hw) (hs b hb V hv)

theorem smooth_supports (hw : SolvesOn k φ W 0 b) : SmoothSupports W b :=
  ⟨fun t => extend (Embedding.support (W t).X), fun _ _ => rfl,
    fun t ht => (hw t ht).smooth_support⟩

/-- Short-time uniqueness is a consequence of the equation in the
class of smooth motions. No existence theorem is used. -/
theorem short_embedding_uniqueness (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) : ShortEmbeddingUniqueness k φ :=
  short_embedding_uniqueness_of_support hk hkn hd fun _ _ _ hw => smooth_supports hw

theorem flow_uniqueness (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) : LocalUniqueness k φ :=
  (short_embedding_uniqueness hk hkn hd).unique.localUniqueness

end ChristoffelMinkowski.Spherical
