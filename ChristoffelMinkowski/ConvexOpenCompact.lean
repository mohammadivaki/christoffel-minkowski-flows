module

public import ChristoffelMinkowski.ConvexOpenBoundary
public import ChristoffelMinkowski.ConvexOpenHeight

/-!
# Uniform comparison of heights under a smooth motion

Fix an oriented critical point of the height, a unit tangent and
two angles 0 ≤ b ≤ a ≤ π. Either the height at a is strictly below
the initial height or the second derivative at b is negative.
At the original time the first inequality holds for a > 0 and
the second holds when a = b = 0. Compactness makes the disjunction
uniform for nearby times.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper.ConvexOpen
open Spherical Continuation Homotopy

variable {n : ℕ} {X : Motion n}

abbrev Angle := ↥(Icc (0:ℝ) Real.pi)
abbrev Arc (n : ℕ) := Directions n × Directions n × Directions n × Angle × Angle

namespace Chart

variable (D : Chart X) {t : Time} {c : Ambient n}

include D in
theorem eventually_inside (hc : Inside (X t) c) : ∀ᶠ s in 𝓝 t, Inside (X s) c := by
  have : Nonempty (Directions n) := directions_nonempty _
  have he : ∀ᶠ s in 𝓝 t, ∀ u ∈ (univ : Set (Directions n)),
      ∃ y, 0 < ⟪X s y - c,u.val⟫ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    obtain ⟨y,hy⟩ := (Embedding.support_max (X t) u).1
    have hu : Embedding.Contact (X t) u y := fun z =>
      ((Embedding.support_max (X t) u).2 (mem_range_self z)).trans_eq hy.symm
    have hh : Continuous (fun p : Time × Directions n => ⟪X p.1 y - c,p.2.val⟫) :=
      ((D.continuous_map.comp (continuous_fst.prodMk continuous_const)).sub
        continuous_const).inner (by fun_prop)
    exact ((hh.tendsto (t,u)).eventually_const_lt (hc y u hu)).mono fun _ hz => ⟨y,hz⟩
  filter_upwards [he] with s hs
  intro y u h
  obtain ⟨z,hz⟩ := hs u (mem_univ _)
  rw [inner_sub_left] at hz ⊢
  exact hz.trans_le (sub_le_sub (h z) le_rfl)

theorem eventually_antipode (ht : InitialHypersurface (X t)) (hc : Inside (X t) c) :
    ∀ᶠ s in 𝓝 t, ∀ y u, D.Oriented c s y u → ⟪X s (-y),u.val⟫ < ⟪X s y,u.val⟫ := by
  suffices ∀ᶠ s in 𝓝 t, ∀ p ∈ (univ : Set (Directions n × Directions n)),
      D.Oriented c s p.1 p.2 → ⟪X s (-p.1),p.2.val⟫ < ⟪X s p.1,p.2.val⟫ from
    this.mono fun _ h y u => h (y,u) trivial
  apply isCompact_univ.eventually_forall_of_forall_eventually
  rintro ⟨y,u⟩ _
  by_cases h : D.Oriented c t y u
  · have hn : -y ≠ y := by
      intro he
      have hh := congrArg (fun z : Directions n => ⟪y.val,z.val⟫) he
      norm_num [inner_neg_right] at hh
    have hv := ht.strict_maximum (D.contact_of_oriented ht hc h) _ hn
    have ha : Continuous (fun p : Time × Directions n × Directions n =>
        ⟪X p.1 (-p.2.1),p.2.2.val⟫) :=
      (D.continuous_map.comp (continuous_fst.prodMk continuous_snd.fst.neg)).inner (by fun_prop)
    have hb : Continuous (fun p : Time × Directions n × Directions n =>
        ⟪X p.1 p.2.1,p.2.2.val⟫) :=
      (D.continuous_map.comp (continuous_fst.prodMk continuous_snd.fst)).inner (by fun_prop)
    exact (ha.continuousAt.eventually_lt hb.continuousAt hv).mono fun _ hz _ => hz
  · have hh : ∀ᶠ p : Time × Directions n × Directions n in 𝓝 (t,y,u),
        ¬ D.Oriented c p.1 p.2.1 p.2.2 := (D.oriented_closed c).isOpen_compl.mem_nhds h
    exact hh.mono fun _ hz h' => (hz h').elim

def admissible (c : Ambient n) (p : Time × Arc n) : Prop :=
  D.Oriented c p.1 p.2.1 p.2.2.1 ∧ ⟪p.2.1.val,p.2.2.2.1.val⟫ = 0 ∧
    p.2.2.2.2.2.val ≤ p.2.2.2.2.1.val

theorem admissible_closed (c : Ambient n) :
    IsClosed {p : Time × Arc n | D.admissible c p} := by
  have ho : IsClosed {p : Time × Arc n | D.Oriented c p.1 p.2.1 p.2.2.1} :=
    (D.oriented_closed c).preimage
      (show Continuous (fun p : Time × Arc n => (p.1,p.2.1,p.2.2.1)) by fun_prop)
  have he : IsClosed {p : Time × Arc n | ⟪p.2.1.val,p.2.2.2.1.val⟫ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hl : IsClosed {p : Time × Arc n | p.2.2.2.2.2.val ≤ p.2.2.2.2.1.val} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact ho.inter (he.inter hl)

def comparison (p : Time × Arc n) : Prop :=
  let q := parameters p.1 p.2.1 p.2.2.1 p.2.2.2.1
  D.height q p.2.2.2.2.1.val < ⟪X p.1 p.2.1,p.2.2.1.val⟫ ∨
    deriv (deriv (D.height q)) p.2.2.2.2.2.val < 0

theorem comparison_near (ht : InitialHypersurface (X t)) (hc : Inside (X t) c) (q : Arc n) :
    ∀ᶠ p : Time × Arc n in 𝓝 (t,q), D.admissible c p → D.comparison p := by
  by_cases h : D.admissible c (t,q)
  · rcases q with ⟨y,u,v,a,b⟩
    have h' : Embedding.Contact (X t) u y := D.contact_of_oriented ht hc h.1
    have ho : ⟪y.val,v.val⟫ = 0 := h.2.1
    have hb : b.val ≤ a.val := h.2.2
    let P := fun p : Time × Arc n => parameters p.1 p.2.1 p.2.2.1 p.2.2.2.1
    have hP : Continuous P := by unfold P parameters; fun_prop
    rcases a.prop.1.eq_or_lt with he|ha
    · have he' : b.val = 0 := le_antisymm (hb.trans_eq he.symm) b.prop.1
      have hneg : deriv (deriv (D.height (parameters t y u v))) b.val < 0 := by
        rw [he',D.height_eq t y u v ho]
        exact ht.positive y u h' v ho
      have hcont : ContinuousAt (fun p : Time × Arc n =>
          deriv (deriv (D.height (P p))) p.2.2.2.2.2.val) (t,y,u,v,a,b) :=
        (D.height_second t y u v ho b.val).comp_of_eq
          (f := fun p : Time × Arc n => (P p,p.2.2.2.2.2.val))
          (hP.prodMk (by fun_prop)).continuousAt rfl
      exact (hcont.tendsto.eventually_lt_const hneg).mono fun _ hp _ => Or.inr hp
    · have hlt : D.height (parameters t y u v) a.val < ⟪X t y,u.val⟫ := by
        rw [D.height_eq t y u v ho]
        exact ht.strict_maximum h' _ (circle_ne ho ⟨ha,a.prop.2⟩)
      have hcont : ContinuousAt (fun p : Time × Arc n => D.height (P p) p.2.2.2.2.1.val)
          (t,y,u,v,a,b) :=
        (D.height_smooth t y u v ho a.val).continuousAt.comp_of_eq
          (f := fun p : Time × Arc n => (P p,p.2.2.2.2.1.val))
          (hP.prodMk (by fun_prop)).continuousAt rfl
      have hcont' : Continuous (fun p : Time × Arc n => ⟪X p.1 p.2.1,p.2.2.1.val⟫) :=
        (D.continuous_map.comp (continuous_fst.prodMk continuous_snd.fst)).inner (by fun_prop)
      exact (hcont.eventually_lt hcont'.continuousAt hlt).mono fun _ hp _ => Or.inl hp
  · have hh : ∀ᶠ p : Time × Arc n in 𝓝 (t,q), ¬ D.admissible c p :=
      (D.admissible_closed c).isOpen_compl.mem_nhds h
    exact hh.mono fun _ hn hh' => (hn hh').elim

def Separated (c : Ambient n) (s : Time) : Prop :=
  ∀ y u, D.Oriented c s y u → ∀ v : Directions n, ⟪y.val,v.val⟫ = 0 →
    ∀ a ∈ Icc 0 Real.pi, ∀ b ∈ Icc 0 a,
      D.height (parameters s y u v) a < ⟪X s y,u.val⟫ ∨
        deriv (deriv (D.height (parameters s y u v))) b < 0

theorem eventually_separated (ht : InitialHypersurface (X t)) (hc : Inside (X t) c) :
    ∀ᶠ s in 𝓝 t, D.Separated c s := by
  have he : ∀ᶠ s in 𝓝 t, ∀ p ∈ (univ : Set (Arc n)),
      D.admissible c (s,p) → D.comparison (s,p) :=
    isCompact_univ.eventually_forall_of_forall_eventually
      (fun p _ => D.comparison_near ht hc p)
  filter_upwards [he] with s hs
  intro y u hu v ho a ha b hb
  exact hs (y,u,v,⟨a,ha⟩,⟨b,hb.1,hb.2.trans ha.2⟩) trivial ⟨hu,ho,hb.2⟩

end Chart

end ChristoffelMinkowski.Paper.ConvexOpen
