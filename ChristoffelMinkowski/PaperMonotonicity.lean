module

public import ChristoffelMinkowski.NormalComparison
public import ChristoffelMinkowski.SpacePath

/-!
# Lemma 4.1 on the interval of the original motion

At the initial time the derivatives are taken from the right.
The support and its curvature density are those of the given embedding.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n}
    {X : C(Directions n, Ambient n)} {t T : ℝ}

/-- The identities only require a continuous positive datum. -/
theorem lemma_4_1_of_positive (hk : 0 < k) (hkn : k ≤ n)
    (hf : Positive (fun u : Directions n => φ u.val))
    (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => pairing (area n) (Embedding.support (W r).X) (W r).p)
      0 (Ico 0 T) t ∧
    HasDerivWithinAt (fun r => pairing (area n) (Embedding.support (W r).X) (fun u => φ u.val))
      (rate (area n) k (W t).p (fun u => φ u.val)) (Ico 0 T) t ∧
    rate (area n) k (W t).p (fun u => φ u.val) ≤ 0 ∧
    (rate (area n) k (W t).p (fun u => φ u.val) = 0 ↔
      ∃ c : ℝ, ∀ u, (W t).p u / φ u.val = c) := by
  have := directions_nonempty n
  obtain ⟨F⟩ := Space.finiteSupports hk hw (fun t h => (hw t h).interior) (smooth_supports hw)
  have h := F.flow hkn hf ht (hw t ht)
  obtain ⟨hm,he,hn,hi⟩ := ChristoffelMinkowski.lemma_4_1 hk hf h
  have hp := h.positive
  rw [F.density ht (hw t ht)] at he hn hi hp
  refine ⟨hm.hasDerivWithinAt.congr ?_ ?_,he.hasDerivWithinAt.congr ?_ ?_,hn,hi.trans ?_⟩
  · intro r hr
    rw [F.represented r hr,F.density hr (hw r hr)]
  · rw [F.represented t ht,F.density ht (hw t ht)]
  · intro r hr
    rw [F.represented r hr]
  · rw [F.represented t ht]
  · constructor
    · rintro ⟨c,_,hc⟩
      exact ⟨c,fun u => (div_eq_iff (hf.pos u).ne').mpr (hc u)⟩
    · rintro ⟨c,hc⟩
      obtain ⟨u⟩ := directions_nonempty n
      exact ⟨c,(div_pos (hp.pos u) (hf.pos u)).trans_eq (hc u),
        fun u => (div_eq_iff (hf.pos u).ne').mp (hc u)⟩

theorem lemma_4_1 (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => pairing (area n) (Embedding.support (W r).X) (W r).p)
      0 (Ico 0 T) t ∧
    HasDerivWithinAt (fun r => pairing (area n) (Embedding.support (W r).X) (fun u => φ u.val))
      (rate (area n) k (W t).p (fun u => φ u.val)) (Ico 0 T) t ∧
    rate (area n) k (W t).p (fun u => φ u.val) ≤ 0 ∧
    (rate (area n) k (W t).p (fun u => φ u.val) = 0 ↔
      ∃ c : ℝ, ∀ u, (W t).p u / φ u.val = c) :=
  lemma_4_1_of_positive hk hkn ⟨Newton.Smooth.cont hd.smooth,hd.positive⟩ hw ht

/-- The derivative vanishes precisely on stationary slices. -/
theorem stationary_slice (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ico 0 T) :
    (rate (area n) k (W t).p (fun u => φ u.val) = 0) ↔
      ∃ γ : ℝ, 0 < γ ∧ ∀ u, (W t).p u = γ * φ u.val := by
  rw [(lemma_4_1 hk hkn hd hw ht).2.2.2]
  constructor
  · rintro ⟨γ,h⟩
    obtain ⟨u⟩ := directions_nonempty n
    obtain ⟨r,hr,he⟩ := (hw t ht).density u
    exact ⟨γ,(div_pos ((pk_pos hkn hr.1).trans_eq he) (hd.positive u)).trans_eq (h u),
      fun u => (div_eq_iff (hd.positive u).ne').mp (h u)⟩
  · rintro ⟨γ,_,h⟩
    exact ⟨γ,fun u => (div_eq_iff (hd.positive u).ne').mpr (h u)⟩

/-- The factor in (6.6) determines the value of the multiplier at equality. -/
theorem multiplier_at_equality (hk : 0 < k) {p f : Directions n → ℝ} {γ : ℝ}
    (hp : Positive p) (hf : Positive f) (hg : 0 < γ) (he : ∀ u, p u = γ * f u) :
    multiplier (area n) k p f = γ ^ (-(1:ℝ)/k) ∧ speed (area n) k p f = 0 := by
  have := directions_nonempty n
  let z := fun u => f u ^ (-(1:ℝ)/k)
  let a := γ ^ (-(1:ℝ)/k)
  let μ := multiplier (area n) k p f
  have hs : speed (area n) k p f = fun u => (μ-a)*z u := by
    funext u
    rw [speed,he u,Real.mul_rpow hg.le (hf.pos u).le,sub_mul]
  have h := balance (area n) hk hp hf
  rw [hs,pairing] at h
  simp only [mul_assoc,integral_const_mul] at h
  have hi : 0 < ∫ u, z u * p u ∂area n := ((hf.power _).mul hp).integral_pos _
  have hh := (mul_eq_zero.mp h).resolve_right hi.ne'
  exact ⟨sub_eq_zero.mp hh,by funext u; simp [hs,hh]⟩

theorem stationary_motion (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ico 0 T) :
    (rate (area n) k (W t).p (fun u => φ u.val) = 0) ↔
      ∀ y, HasDerivAt (fun r => (W r).X y) 0 t := by
  have := directions_nonempty n
  have hf : Positive (fun u : Directions n => φ u.val) :=
    ⟨Newton.Smooth.cont hd.smooth,hd.positive⟩
  have hp : Positive (W t).p := by
    refine ⟨(W t).p.continuous,fun u => ?_⟩
    obtain ⟨r,hr,he⟩ := (hw t ht).density u
    exact (pk_pos hkn hr.1).trans_eq he
  constructor
  · intro h
    obtain ⟨γ,hg,he⟩ := (stationary_slice hk hkn hd hw ht).mp h
    have hz := (multiplier_at_equality hk hp hf hg he).2
    exact fun y => by simpa only [hz, Pi.zero_apply, zero_smul] using (hw t ht).normal_motion hkn y
  · intro h
    have hh (u : Directions n) : speed (area n) k (W t).p (fun v => φ v.val) u = 0 := by
      obtain ⟨y,hy⟩ := (Embedding.support_max (W t).X u).1
      have hu := (hw t ht).outward.unique u y
        (fun z => ((Embedding.support_max (W t).X u).2 (mem_range_self z)).trans_eq hy.symm)
      have hd' := ((hw t ht).normal_motion hkn y).unique (h y)
      rw [hu] at hd'
      exact (smul_eq_zero.mp hd').resolve_right (norm_ne_zero_iff.mp
        (by rw [norm_eq_of_mem_sphere]; norm_num))
    simp [rate,pairing,hh]

end ChristoffelMinkowski.Spherical
