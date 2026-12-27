module

public import ChristoffelMinkowski.CenteredGraph
public import ChristoffelMinkowski.SpeedHolder

/-!
# Hölder estimates up to the initial time of a chart

The initial part of a finite interval lies in a compact interval of
smooth existence. On all subsequent windows we take the same positive
waiting time before applying the interior estimate.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation

open Spherical

variable {E : Type*} [PseudoMetricSpace E] {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ}
    {α B C a b T δ : ℝ} {z : Ambient n} {I J : Set ℝ} {f : ℝ → Directions n → E}

theorem Parabolic.restrict (h : Parabolic I α B f) (hi : J ⊆ I) (hc : B ≤ C) :
    Parabolic J α C f :=
  ⟨fun t ht x y => (h.1 t (hi ht) x y).trans
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg dist_nonneg _)),
    fun t ht s hs x => (h.2 t (hi ht) s (hi hs) x).trans
      (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (abs_nonneg _) _))⟩

theorem Parabolic.join (ha : a ≤ b) (hb : b < T) (hα : 0 < α) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : Parabolic (Icc a b) α B f) (g : Parabolic (Ico b T) α C f) :
    Parabolic (Ico a T) α (B+C) f := by
  constructor
  · intro t ht x y
    rcases le_total t b with h' | h'
    · exact (h.restrict Subset.rfl (le_add_of_nonneg_right hC)).1 t ⟨ht.1,h'⟩ x y
    · exact (g.restrict Subset.rfl (le_add_of_nonneg_left hB)).1 t ⟨h',ht.2⟩ x y
  · have he (t) (ht : t ∈ Ico a T) (s) (hs : s ∈ Ico a T) (h₁ : t ≤ s) (x) :
        dist (f t x) (f s x) ≤ (B+C) * |t-s| ^ (α/2) := by
      rcases le_total s b with h' | h'
      · exact (h.restrict Subset.rfl (le_add_of_nonneg_right hC)).2 t ⟨ht.1,h₁.trans h'⟩
          s ⟨hs.1,h'⟩ x
      rcases le_total b t with h'' | h''
      · exact (g.restrict Subset.rfl (le_add_of_nonneg_left hB)).2 t ⟨h'',ht.2⟩ s ⟨h',hs.2⟩ x
      have hd : |t-b| ≤ |t-s| := by
        rw [abs_of_nonpos (sub_nonpos.mpr h''),abs_of_nonpos (sub_nonpos.mpr h₁)]
        linarith
      have hd' : |b-s| ≤ |t-s| := by
        rw [abs_of_nonpos (sub_nonpos.mpr h'),abs_of_nonpos (sub_nonpos.mpr h₁)]
        linarith
      rw [add_mul]
      exact (dist_triangle _ (f b x) _).trans (add_le_add
        ((h.2 t ⟨ht.1,h''⟩ b ⟨ha,le_rfl⟩ x).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd (by positivity)) hB))
        ((g.2 b ⟨le_rfl,hb⟩ s ⟨h',hs.2⟩ x).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd' (by positivity)) hC)))
    intro t ht s hs x
    rcases le_total t s with h' | h'
    · exact he t ht s hs h' x
    · rw [dist_comm,abs_sub_comm]
      exact he s hs t ht h' x

theorem holder_of_lipschitz {d r : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B) (hα : α ∈ Icc (0:ℝ) 1)
    (hl : r ≤ B * d) (hb : r ≤ B + B) : r ≤ (B+B) * d ^ α := by
  rcases le_total d 1 with h | h
  · refine hl.trans (mul_le_mul (le_add_of_nonneg_right hB) ?_ hd (by positivity))
    simpa using Real.rpow_le_rpow_of_exponent_ge' hd h hα.1 hα.2
  · exact hb.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h hα.1))

namespace Radial

theorem compact_parabolic {F : Type*} [NormedAddCommGroup F] {v : Variables n → F}
    {g : ℝ → Directions n → F} (hα : α ∈ Ioo (0:ℝ) 1)
    (hB : 0 ≤ B) (hb : ∀ p ∈ centers W I δ, ‖v p‖ ≤ B)
    (hl : ∀ p ∈ centers W I δ, ∀ q ∈ centers W I δ, dist (v p) (v q) ≤ B * dist p q)
    (hz : ∀ t ∈ J, closedBall z (2 * δ) ⊆ body (W t))
    (hi : J ⊆ I) (he : ∀ t ∈ J, ∀ u, g t u = v (z,t,u.val)) :
    Parabolic J α (B+B) g := by
  have hm (t) (ht : t ∈ J) (u : Directions n) : (z,t,u.val) ∈ centers W I δ :=
    ⟨hi ht,u.prop,hz t ht⟩
  constructor
  · intro t ht u w
    rw [he _ ht,he _ ht]
    apply holder_of_lipschitz dist_nonneg hB (Ioo_subset_Icc_self hα)
    · simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using!
        hl _ (hm t ht u) _ (hm t ht w)
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hb _ (hm t ht u)) (hb _ (hm t ht w)))
  · intro t ht s hs u
    rw [he _ ht,he _ hs]
    apply holder_of_lipschitz (abs_nonneg _) hB ⟨by linarith [hα.1],by linarith [hα.2]⟩
    · simpa only [Prod.dist_eq,dist_self,Real.dist_eq,
        max_eq_right (abs_nonneg (t-s)),max_eq_left (abs_nonneg (t-s))] using!
        hl _ (hm t ht u) _ (hm s hs u)
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hb _ (hm t ht u)) (hb _ (hm s hs u)))

theorem compact_speed_holder (hkn : k ≤ n) (hi : IsCompact I) (hw : ∀ t ∈ I, SolvesAt k φ W t)
    (hδ : 0 < δ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {z : Ambient n} {J K : Set ℝ}, J ⊆ I →
      (∀ t ∈ J, closedBall z (2 * δ) ⊆ body (W t)) →
      ∀ h : ∀ s ∈ K, Regular W z s, Parabolic J α B ((graph h).F k) := by
  obtain ⟨B,hB,hb,hl⟩ := compact_speed hkn hi hw hδ
  refine ⟨B+B,add_nonneg hB hB,?_⟩
  intro z J K hj hz h
  exact compact_parabolic hα hB hb hl hz hj (fun t ht u =>
    (Speed.value hkn (hw t (hj ht)) (regular_of_ball (hw t (hj ht)) hδ (hz t ht)) u).symm)

end Radial
end ChristoffelMinkowski.Continuation
