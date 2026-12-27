module

public import ChristoffelMinkowski.FullIntervalRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Spatial chords and the speeds on the evolving hypersurface

The coordinates used in the proof of Lemma 6.1 are radial coordinates.
A comparison of two points of the moving hypersurface also follows.
For times closer than the duration in Lemma 5.1 we use one common
center. For more widely separated times the absolute bounds suffice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

variable {s : ℝ} {Y : ℝ → Directions n → ℝ}

/-- The net speed at a fixed label of the given embedding. -/
def net (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (t : ℝ) (y : Directions n) :=
  mu k φ W t * φ ((W t).ν y).val ^ (-(1 : ℝ) / k) - speedF k W t y

theorem radial_chord (G : Graph W z I) (hr : G.radiiBound P.δ P.D)
    (ht : t ∈ I) (hs : s ∈ I) (x y : Directions n) :
    dist x y ≤ P.δ⁻¹ * dist ((W t).X (G.label t x)) ((W s).X (G.label s y)) := by
  let r := G.ρ t x.val
  let u := G.ρ s y.val
  let p := r • x.val
  let q := u • y.val
  have hp : ‖p‖ = r := by
    rw [show p = _ from rfl,norm_smul_of_nonneg (G.positive t ht x).le,norm_eq_of_mem_sphere,
      mul_one]
  have hq : ‖q‖ = u := by
    rw [show q = _ from rfl,norm_smul_of_nonneg (G.positive s hs y).le,norm_eq_of_mem_sphere,
      mul_one]
  have he : r • (x.val-y.val) = (p-q) + (u-r) • y.val := by
    unfold p q
    rw [smul_sub,sub_smul]
    abel
  have hi := norm_add_le (p-q) ((u-r) • y.val)
  rw [← he,norm_smul_of_nonneg (G.positive t ht x).le,norm_smul,norm_eq_of_mem_sphere,
    mul_one,Real.norm_eq_abs,abs_sub_comm] at hi
  have h' := abs_norm_sub_norm_le p q
  rw [hp,hq] at h'
  rw [G.radial t ht x,G.radial s hs y,dist_add_left,← div_eq_inv_mul,le_div_iff₀ P.radius_pos]
  change dist x.val y.val * P.δ ≤ dist p q
  rw [dist_eq_norm,dist_eq_norm]
  have h₁ : 2 * P.δ ≤ r := (hr t ht x).1
  linarith only [hi,h',mul_le_mul_of_nonneg_right h₁ (norm_nonneg (x.val-y.val))]

/-- A scalar quantity estimated on all radial graphs. -/
def OnGraphs (P : Continuation.Bounds) (W : ℝ → Slice n) (T α C : ℝ)
    (Y : ℝ → Directions n → ℝ) : Prop :=
  ∀ a ∈ Ico 0 T, ∃ (z : Ambient n) (G : Graph W z (times P a T)),
    G.radiiBound P.δ P.D ∧ (∀ t ∈ times P a T, ∀ u, |Y t (G.label t u)| ≤ C) ∧
    Parabolic (times P a T) α C (fun t u => Y t (G.label t u))

theorem FiniteInterval.on_graphs (h : FiniteInterval k φ P W T α C) :
    OnGraphs P W T α C (speedF k W) ∧ OnGraphs P W T α C (net k φ W) := by
  constructor
  · intro a ha
    obtain ⟨z,hz⟩ := h.centers a ha
    obtain ⟨hI,hr,_,_,hf,_⟩ := h.chart a ha z hz
    exact ⟨z,graph hI,hr,fun t ht u => (hf.bounded t ht u).1,hf.curvature⟩
  · intro a ha
    obtain ⟨z,hz⟩ := h.centers a ha
    obtain ⟨hI,hr,_,_,hf,_⟩ := h.chart a ha z hz
    exact ⟨z,graph hI,hr,fun t ht u => (hf.bounded t ht u).2,hf.normal⟩

theorem OnGraphs.bounded (h : OnGraphs P W T α C Y) (ht : t ∈ Ico 0 T) (y : Directions n) :
    |Y t y| ≤ C := by
  have ht' : t ∈ times P t T := ⟨le_rfl,lt_min (lt_add_of_pos_right _ P.duration_pos) ht.2⟩
  obtain ⟨_,G,_,hb,_⟩ := h t ht
  obtain ⟨u,rfl⟩ := G.onto t ht' y
  exact hb t ht' u

theorem FiniteInterval.time_chord (h : FiniteInterval k φ P W T α C) (hw : SolvesOn k φ W 0 T)
    (ht : t ∈ Ico 0 T) (hs : s ∈ Ico 0 T) (y : Directions n) :
    dist ((W t).X y) ((W s).X y) ≤ C * |t-s| := by
  have hd r (hr : r ∈ Ico 0 T) :
      HasDerivAt (fun a => (W a).X y) (net k φ W r y • ((W r).ν y).val) r := by
    have hu := (hw r hr).regular.derivative.self_of_nhds y
    rw [(hw r hr).motion] at hu
    exact hu
  rw [dist_eq_norm,← Real.norm_eq_abs]
  refine (convex_Ico _ _).norm_image_sub_le_of_norm_deriv_le
    (f := fun a => (W a).X y) (fun r hr => (hd r hr).differentiableAt) ?_ hs ht
  intro r hr
  rw [(hd r hr).deriv,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs]
  exact h.on_graphs.2.bounded hr y


def chordConstant (P : Continuation.Bounds) (α C : ℝ) :=
  max (C * (P.δ⁻¹ ^ α)) (max C ((C + C) / (P.duration ^ (α/2))))

def ChordHolder (W : ℝ → Slice n) (T α D : ℝ) (Y : ℝ → Directions n → ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ s ∈ Ico 0 T, ∀ x y,
    dist (Y t x) (Y s y) ≤ D * (dist ((W t).X x) ((W s).X y) ^ α + |t-s| ^ (α/2))

theorem OnGraphs.chord (h : OnGraphs P W T α C Y) (hα : 0 < α) (hC : 0 < C) :
    ChordHolder W T α (chordConstant P α C) Y := by
  let D := chordConstant P α C
  have hd : C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have he : 0 < D := hC.trans_le hd
  have h₀ (t) (ht : t ∈ Ico 0 T) (s) (hs : s ∈ Ico 0 T) (hts : t ≤ s)
      (x y : Directions n) :
      dist (Y t x) (Y s y) ≤ D * (dist ((W t).X x) ((W s).X y) ^ α + |t-s| ^ (α/2)) := by
    rcases lt_or_ge s (t + P.duration) with hnear | hfar
    · obtain ⟨z,G,hr,_,hf⟩ := h t ht
      have ht' : t ∈ times P t T := ⟨le_rfl,lt_min (lt_add_of_pos_right _ P.duration_pos) ht.2⟩
      have hs' : s ∈ times P t T := ⟨hts,lt_min hnear hs.2⟩
      obtain ⟨u,rfl⟩ := G.onto t ht' x
      obtain ⟨v,rfl⟩ := G.onto s hs' y
      have ha := Real.rpow_le_rpow dist_nonneg (radial_chord G hr ht' hs' u v) hα.le
      rw [Real.mul_rpow (inv_pos.mpr P.radius_pos).le dist_nonneg] at ha
      rw [mul_add]
      refine (dist_triangle _ (Y t (G.label t v)) _).trans (add_le_add
        ((hf.1 t ht' u v).trans ?_) ((hf.2 t ht' s hs' v).trans ?_))
      · refine (mul_le_mul_of_nonneg_left ha hC.le).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
      exact mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (abs_nonneg _) _)
    have hh : P.duration ≤ |t-s| := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hts)]
      linarith
    have h₁ : (C+C) / (P.duration ^ (α/2)) ≤ D :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h₂ := (div_le_iff₀ (Real.rpow_pos_of_pos P.duration_pos (α/2))).mp h₁
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans ((add_le_add (h.bounded ht x) (h.bounded hs y)).trans
      (h₂.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow P.duration_pos.le hh (half_pos hα).le).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg dist_nonneg _))) he.le)))
  intro t ht s hs x y
  rcases le_total t s with hts | hst
  · exact h₀ t ht s hs hts x y
  rw [dist_comm,dist_comm ((W t).X x),abs_sub_comm]
  exact h₀ s hs t ht hst y x

def labelConstant (P : Continuation.Bounds) (α C L : ℝ) :=
  let D := chordConstant P α C
  max (C+C) (max (D * L ^ α) (D * (C ^ α + 1)))

/-- Pull back a chord estimate by a family of uniformly Lipschitz embeddings. -/
theorem OnGraphs.labels (h : OnGraphs P W T α C Y) (hα : 0 < α) (hC : 0 < C)
    (htime : ∀ t ∈ Ico 0 T, ∀ s ∈ Ico 0 T, ∀ y, dist ((W t).X y) ((W s).X y) ≤ C * |t-s|)
    {L : ℝ} (hL : 0 ≤ L)
    (hspace : ∀ t ∈ Ico 0 T, ∀ x y, dist ((W t).X x) ((W t).X y) ≤ L * dist x y) :
    Parabolic (Ico 0 T) α (labelConstant P α C L) Y := by
  let D := chordConstant P α C
  let A := labelConstant P α C L
  have hb : C+C ≤ A := le_max_left _ _
  have hx : D * L ^ α ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have ht' : D * (C ^ α + 1) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hd : C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD := hC.trans_le hd
  have hc := h.chord hα hC
  constructor
  · intro t ht x y
    have hh := hc t ht t ht x y
    rw [sub_self,abs_zero,Real.zero_rpow (half_pos hα).ne',add_zero] at hh
    have hl := Real.rpow_le_rpow dist_nonneg (hspace t ht x y) hα.le
    rw [Real.mul_rpow hL dist_nonneg] at hl
    refine hh.trans ((mul_le_mul_of_nonneg_left hl hD.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg dist_nonneg _)
  intro t ht s hs x
  rcases le_total |t-s| 1 with hnear | hfar
  · have hh := hc t ht s hs x x
    have hl := Real.rpow_le_rpow dist_nonneg (htime t ht s hs x) hα.le
    rw [Real.mul_rpow hC.le (abs_nonneg _)] at hl
    have hh' := hl.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hnear (half_pos hα).le
        (half_le_self hα.le)) (Real.rpow_nonneg hC.le _))
    refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add hh' le_rfl) hD.le).trans ?_)
    rw [← add_one_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht' (Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.dist_eq]
  exact (abs_sub _ _).trans ((add_le_add (h.bounded ht x) (h.bounded hs x)).trans
    (hb.trans (le_mul_of_one_le_right ((add_pos hC hC).le.trans hb)
      (Real.one_le_rpow hfar (half_pos hα).le))))

end ChristoffelMinkowski.Spherical.FullInterval

