module

public import ChristoffelMinkowski.GeneralPinchingEvolution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Preservation of pinching for nonnegative multipliers

On a compact time interval we test $h-(\varepsilon-\delta t)Hg$.
At the first zero the reaction is nonnegative, and the term $\delta H$
is strictly positive even if $\mu=0$. Andrews' inequality then excludes
the first zero. We let $\delta$ decrease to zero at each fixed time.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Pinching

open Evolution

variable {n : ℕ} {X : Type*} {A : ℝ → X → Frame n} {t T ε δ : ℝ} {x : X} {i : Fin n}

variable [TopologicalSpace X] [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ}

/-- The differential data are needed only where the principal curvatures
are positive. The radial inequality holds with equality for speeds of
degree one. -/
def EvolvesOn (A : ℝ → X → Frame n) (T : ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ x, (∀ j, 0 < (A t x).κ j) →
    Nonempty (TensorEvolution A t x E) ∧ (∀ j, 0 ≤ (A t x).dF j) ∧
      0 ≤ (A t x).eulerDifference

variable
    (hc : ContinuousOn (fun p : ℝ × X × Fin n => (A p.1 p.2.1).κ p.2.2)
      (Ico 0 T ×ˢ univ))
    (hH : ∀ s ∈ Ico 0 T, ∀ y, 0 < (A s y).H)
    (hμ : ∀ s ∈ Ioo 0 T, ∀ y, 0 ≤ (A s y).μ)
    (hb : 0 < b)
    (hf : ∀ s ∈ Ioo 0 T, ∀ y j, (A s y).f + (A s y).q j ∈ Icc a b)
    (hev : EvolvesOn A T E) (hand : AndrewsInequality A T)
    (hε : 0 < ε) (hsmall : ε * (b * n) < a)
    (h₀ : ∀ y j, 0 < (A 0 y).S ε j)

include hc hH hμ hb hf hev hand hsmall h₀

theorem preserve_moving (ht : t ∈ Ico 0 T) (hδ : 0 < δ) (hend : 0 < ε - δ*t)
    (x : X) (i : Fin n) : (ε - δ*t) * (A t x).H < (A t x).κ i := by
  by_contra! hbad
  let w := fun s (p : X × Fin n) => (A s p.1).S (ε - δ*s) p.2
  have hsub : Icc 0 t ×ˢ (univ : Set (X × Fin n)) ⊆ Ico 0 T ×ˢ univ :=
    fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt ht.2⟩, hp.2⟩
  have hcw : ContinuousOn (fun p : ℝ × X × Fin n => w p.1 p.2) (Icc 0 t ×ˢ univ) := by
    have hcH : ContinuousOn (fun p : ℝ × X × Fin n => (A p.1 p.2.1).H) (Icc 0 t ×ˢ univ) := by
      unfold Frame.H
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact (hc.mono hsub).comp
        (continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_const (y := j)))).continuousOn
        (fun _ hp => ⟨hp.1, mem_univ _⟩)
    exact (hc.mono hsub).sub ((continuous_const.sub
      (continuous_const.mul continuous_fst)).continuousOn.mul hcH)
  have hw₀ : ∀ p, 0 < w 0 p := fun p => by simpa [w] using h₀ p.1 p.2
  obtain ⟨u, hu, ⟨z, j⟩, hzero, hnonneg, hearly⟩ := first_contact hcw hw₀
    ⟨t, ⟨ht.1, le_rfl⟩, (x, i), sub_nonpos.mpr hbad⟩
  have htime : u ∈ Ioo 0 T := ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hnull : MovingNull A (ε - δ*u) δ u z j := by
    refine ⟨hzero, fun y k => hnonneg (y, k), fun s hs y k => ?_⟩
    rw [show ε - δ*u + δ*(u-s) = ε - δ*s by ring]
    exact hearly s hs (y, k)
  have he : 0 < ε - δ*u := hend.trans_le
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hu.2 hδ.le) ε)
  have hsmall' : (ε - δ*u) * (b * n) < a :=
    (mul_le_mul_of_nonneg_right (sub_le_self ε (mul_pos hδ hu.1).le)
      (mul_nonneg hb.le (Nat.cast_nonneg _))).trans_lt hsmall
  have hHz := hH u (Ioo_subset_Ico_self htime) z
  have hκ (l) : 0 < (A u z).κ l :=
    (mul_pos he hHz).trans_le (sub_nonneg.mp (hnull.nonneg z l))
  obtain ⟨⟨P⟩, hell, hrad⟩ := hev u htime z hκ
  have hnon := ((A u z).reaction_nonneg_iff hnull.null hHz hb he hsmall'
    (hf u htime z)).mpr (hμ u htime z)
  obtain ⟨Γ, hΓ⟩ := hand _ he u htime z j hnull.null (hnull.nonneg z) _ (mul_pos hδ hHz)
  have hle := P.moving_contact hell hrad he hδ hu.1 hnull
    (fun s hs y => (hH s ⟨hs.1, hs.2.trans_lt htime.2⟩ y).le) Γ
  linarith only [hnon, hΓ, hle]

include hε in
/-- Proposition 3.1 with the nonnegative multiplier of Remark 3.2. -/
theorem preserve_pinching_nonneg :
    ∀ t ∈ Ico 0 T, ∀ x i, ε * (A t x).H ≤ (A t x).κ i := by
  intro t ht x i
  have hp : Continuous (fun d : ℝ => ε - d*t) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  have hlim : Tendsto (fun d : ℝ => (ε - d*t) * (A t x).H) (𝓝[>] 0)
      (𝓝 (ε * (A t x).H)) := by
    simpa using! (hp.mul continuous_const (g := fun _ => (A t x).H)).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  apply le_of_tendsto hlim
  have hs : ∀ᶠ d : ℝ in 𝓝 0, 0 < ε - d*t :=
    hp.continuousAt.eventually (lt_mem_nhds (by simpa using hε))
  filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds] with d hd hd'
  exact (preserve_moving hc hH hμ hb hf hev hand hsmall h₀ ht hd hd' x i).le

end ChristoffelMinkowski.Pinching
