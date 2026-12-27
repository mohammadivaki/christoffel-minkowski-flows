module

public import ChristoffelMinkowski.LocalFlow
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness and extension of solutions

Uniqueness for small positive times propagates along the common interval.
The union of compatible solutions exists up to the supremum of their
existence times. A restart strictly before a finite endpoint can therefore
be joined to this union on the overlap.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
namespace ChristoffelMinkowski.Continuation
open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {a b d t : ℝ} {W V : ℝ → Slice n} {W₀ : Slice n}

/-- The uniqueness input from short-time theory only concerns a right
neighborhood of the initial time. -/
def ShortUniqueness (k : ℕ) (φ : Ambient n → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ W V : ℝ → Slice n, (W a).X = (V a).X →
    SolvesOn k φ W a b → SolvesOn k φ V a b → ∃ d > a, EqOn W V (Ico a d)

theorem SolvesOn.restrict (h : SolvesOn k φ W a b) {u v : ℝ}
    (hu : a ≤ u) (hv : v ≤ b) : SolvesOn k φ W u v :=
  fun t ht => h t ⟨hu.trans ht.1, ht.2.trans_le hv⟩

theorem ShortUniqueness.localUniqueness (h : ShortUniqueness k φ) : LocalUniqueness k φ := by
  intro a b _ W V he hw hv t ht
  let S := {r : ℝ | (W r).X = (V r).X}
  have hc : IsClosed (S ∩ Icc a t) := by
    have hset : S ∩ Icc a t = ⋂ y : Directions n, {r | r ∈ Icc a t ∧ (W r).X y = (V r).X y} := by
      ext r
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, S]
      constructor
      · rintro ⟨hr, hr'⟩ y
        exact ⟨hr', by rw [hr]⟩
      · intro hr
        exact ⟨ContinuousMap.ext (fun y => (hr y).2), (hr (directions_nonempty n).some).1⟩
    rw [hset]
    apply isClosed_iInter
    intro y
    have hcont {U : ℝ → Slice n} (hu : SolvesOn k φ U a b) :
        ContinuousOn (fun r => (U r).X y) (Icc a t) := by
      intro r hr
      exact (((hu r ⟨hr.1, hr.2.trans_lt ht.2⟩).regular.position y).comp
        (f := fun s => (s, y)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    exact isClosed_Icc.isClosed_eq (hcont hw) (hcont hv)
  have heq : Icc a t ⊆ S := by
    apply hc.Icc_subset_of_forall_mem_nhdsWithin he
    rintro r ⟨hr, hr'⟩
    obtain ⟨d, hd, he'⟩ := h r b (hr'.2.trans ht.2) W V hr
      (hw.restrict hr'.1 le_rfl) (hv.restrict hr'.1 le_rfl)
    exact mem_of_superset (Ioo_mem_nhdsGT hd) fun x hx => congrArg Slice.X (he' ⟨hx.1.le, hx.2⟩)
  obtain ⟨d, hd, he'⟩ := h t b ht.2 W V (heq ⟨ht.1, le_rfl⟩)
    (hw.restrict ht.1 le_rfl) (hv.restrict ht.1 le_rfl)
  exact he' ⟨le_rfl, hd⟩

theorem SolvesAt.congr (h : SolvesAt k φ W t) (he : W =ᶠ[𝓝 t] V) : SolvesAt k φ V t := by
  have hr : Embedding.RegularAt (fun r => (V r).X) (fun r => (V r).D) t := by
    have hnear (y : Directions n) : ∀ᶠ p : ℝ × Directions n in 𝓝 (t, y), W p.1 = V p.1 :=
      (continuous_fst.tendsto (t, y)).eventually he
    refine ⟨fun y => (h.regular.position y).congr ?_, fun y => (h.regular.velocity y).congr ?_, ?_⟩
    · filter_upwards [hnear y] with p hp
      rw [hp]
    · filter_upwards [hnear y] with p hp
      rw [hp]
    · filter_upwards [h.regular.derivative, he.eventuallyEq_nhds] with r hd hr y
      rw [← hr.eq_of_nhds]
      exact (hd y).congr_of_eventuallyEq (hr.symm.fun_comp (fun z => z.X y))
  have heq := he.eq_of_nhds
  have hs : SmoothMotionAt V t := by
    obtain ⟨Z,hZ,hs⟩ := h.spacetime
    refine ⟨Z, ?_, hs⟩
    filter_upwards [hZ, he] with s h₁ h₂ y
    rw [← h₂, h₁]
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs⟩ <;> rw [← heq]
  · exact h.outward
  · exact h.radii
  · exact h.density
  · exact h.motion
  · exact h.ordered
  · exact h.injective
  · exact h.smooth

/-- Admissible positive end times for the initial slice. -/
def lifetimes (k : ℕ) (φ : Ambient n → ℝ) (W₀ : Slice n) : Set ℝ :=
  {b | 0 < b ∧ ∃ W, W 0 = W₀ ∧ SolvesOn k φ W 0 b}

/-- Form the union using the common values at every nonnegative time.
To the left of zero we keep a fixed extension from one initial solution. -/
theorem union_solution (hu : LocalUniqueness k φ) (hstart : (lifetimes k φ W₀).Nonempty) :
    ∃ W : ℝ → Slice n, W 0 = W₀ ∧
      ∀ t : ℝ, 0 ≤ t → (∃ b ∈ lifetimes k φ W₀, t < b) → SolvesAt k φ W t := by
  classical
  obtain ⟨b₀, hb₀, V, hv₀, hv⟩ := hstart
  let valid (t : ℝ) := 0 ≤ t ∧ ∃ b ∈ lifetimes k φ W₀, t < b
  have hchoose (t : ℝ) (ht : valid t) :
      ∃ U : ℝ → Slice n, ∃ d, U 0 = W₀ ∧ SolvesOn k φ U 0 d ∧ t < d := by
    obtain ⟨d, ⟨_, U, hU, hU'⟩, hd⟩ := ht.2
    exact ⟨U, d, hU, hU', hd⟩
  let W := fun t => if ht : valid t then (hchoose t ht).choose t else V t
  have he (U : ℝ → Slice n) (d : ℝ) (hU : U 0 = W₀) (hU' : SolvesOn k φ U 0 d) :
      EqOn U W (Ico 0 d) := by
    intro t ht
    have ht' : valid t := ⟨ht.1, d, ⟨ht.1.trans_lt ht.2, U, hU, hU'⟩, ht.2⟩
    unfold W
    rw [dite_eq_left ht']
    obtain ⟨r, hr, hR, htr⟩ := (hchoose t ht').choose_spec
    exact hu 0 (min d r) (ht.1.trans_lt (lt_min ht.2 htr)) U _
      (congrArg Slice.X (hU.trans hr.symm)) (hU'.restrict le_rfl (min_le_left _ _))
      (hR.restrict le_rfl (min_le_right _ _)) ⟨ht.1, lt_min ht.2 htr⟩
  have hzero : V =ᶠ[𝓝 (0 : ℝ)] W := by
    filter_upwards [gt_mem_nhds hb₀] with t ht
    by_cases h : 0 ≤ t
    · exact he V b₀ hv₀ hv ⟨h, ht⟩
    · simp [W, valid, h]
  refine ⟨W, hzero.eq_of_nhds.symm.trans hv₀, ?_⟩
  rintro t ht ⟨d, ⟨_, U, hU, hU'⟩, hd⟩
  rcases ht.eq_or_lt with rfl | ht'
  · exact (hv 0 ⟨le_rfl, hb₀⟩).congr hzero
  · exact (hU' t ⟨ht, hd⟩).congr
      (eventually_of_mem (Ioo_mem_nhds ht' hd) fun _ hx => he U d hU hU' ⟨hx.1.le, hx.2⟩)

/-- Restart at an interior time. Agreement to the right of that time
justifies the time derivative across the junction. -/
theorem extend_lifetime (hu : LocalUniqueness k φ)
    (hw₀ : W 0 = W₀) (hw : SolvesOn k φ W 0 b) (ha : 0 < a) (hab : a < b)
    (hbd : b < d) (he : (W a).X = (V a).X) (hv : SolvesOn k φ V a d) :
    d ∈ lifetimes k φ W₀ := by
  let U := fun r => if r < b then W r else V r
  have hb := ha.trans hab
  have hagree := hu a b hab W V he (hw.restrict ha.le le_rfl) (hv.restrict le_rfl hbd.le)
  refine ⟨hb.trans hbd, U, by simp [U, hb, hw₀], ?_⟩
  intro r hr
  by_cases h : r < b
  · refine (hw r ⟨hr.1, h⟩).congr ?_
    filter_upwards [gt_mem_nhds h] with z hz
    simp [U, hz]
  · have h' := hab.trans_le (le_of_not_gt h)
    refine (hv r ⟨h'.le, hr.2⟩).congr ?_
    filter_upwards [lt_mem_nhds h'] with z hz
    unfold U
    split
    · exact (hagree ⟨hz.le, by assumption⟩).symm
    · rfl

theorem global_of_restart (hu : LocalUniqueness k φ) (hstart : (lifetimes k φ W₀).Nonempty)
    (hrestart : ∀ T : ℝ, 0 < T → ∀ W : ℝ → Slice n, W 0 = W₀ → SolvesOn k φ W 0 T →
      ∃ a d : ℝ, 0 < a ∧ a < T ∧ T < d ∧
        ∃ V : ℝ → Slice n, (W a).X = (V a).X ∧ SolvesOn k φ V a d) :
    ∃ W : ℝ → Slice n, W 0 = W₀ ∧ ∀ t, 0 ≤ t → SolvesAt k φ W t := by
  obtain ⟨W, hw₀, hw⟩ := union_solution hu hstart
  have hnb : ¬ BddAbove (lifetimes k φ W₀) := by
    intro hbd
    let T := sSup (lifetimes k φ W₀)
    obtain ⟨b, hb⟩ := hstart
    have hT : 0 < T := hb.1.trans_le (le_csSup hbd hb)
    have hsol : SolvesOn k φ W 0 T :=
      fun r hr => hw r hr.1 (exists_lt_of_lt_csSup ⟨b, hb⟩ hr.2)
    obtain ⟨a, d, ha, hat, htd, V, he, hv⟩ := hrestart T hT W hw₀ hsol
    exact htd.not_ge (le_csSup hbd (extend_lifetime hu hw₀ hsol ha hat htd he hv))
  exact ⟨W, hw₀, fun t ht => hw t ht (not_bddAbove_iff.mp hnb t)⟩

end ChristoffelMinkowski.Continuation
