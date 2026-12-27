module

public import ChristoffelMinkowski.ConvexOpenCompact

/-!
# Openness of strict convexity in Remark 3.3

For a smooth motion, strict convexity with positive second fundamental
form is open in time. No embedding or convexity condition at neighboring
times enters the proof. Great-circle comparisons imply that every
oriented critical point is a strict global maximum of the height.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper
open Spherical Continuation Homotopy

variable {n : ℕ} {X : Motion n} {t : Time}

namespace ConvexOpen.Chart

variable (D : Chart X) {c : Ambient n}

theorem strict_maximum (hs : D.Separated c t)
    (ha : ∀ y u, D.Oriented c t y u → ⟪X t (-y),u.val⟫ < ⟪X t y,u.val⟫)
    {y u : Directions n} (hu : D.Oriented c t y u)
    (z : Directions n) (hz : z ≠ y) : ⟪X t z,u.val⟫ < ⟪X t y,u.val⟫ := by
  rcases Approximation.circle_or_parallel y z with he | he | ⟨v,ho,a,ha',he⟩
  · exact (hz he).elim
  · rw [he]
    exact ha y u hu
  · have hpos : 0 < a := ha'.1.lt_of_ne fun heq => hz
      (he.trans (Subtype.ext (by simp [← heq,circle])))
    rw [he]
    exact D.height_drop hu.1 ho hpos (hs y u hu v ho a ha')

theorem initial_of_separated (hi : Immersed (X t)) (hc : Inside (X t) c)
    (hs : D.Separated c t)
    (ha : ∀ y u, D.Oriented c t y u → ⟪X t (-y),u.val⟫ < ⟪X t y,u.val⟫) :
    InitialHypersurface (X t) := by
  have he (y u) (h : Embedding.Contact (X t) u y) : D.Oriented c t y u :=
    ⟨D.critical_of_contact h,(hc y u h).le⟩
  refine initial_of_supporting hi hc ?_ (fun y u h => D.strict_maximum hs ha (he y u h)) ?_
  · intro y
    obtain ⟨u,hu⟩ := D.exists_oriented c t y
    refine ⟨u,fun z => ?_⟩
    by_cases hz : z = y
    · exact le_of_eq (by rw [hz])
    · exact (D.strict_maximum hs ha hu z hz).le
  · intro y u h v ho
    have hh := hs y u (he y u h) v ho 0 (left_mem_Icc.mpr Real.pi_pos.le) 0 (by simp)
    rw [D.height_zero,D.height_eq t y u v ho] at hh
    exact hh.resolve_left (lt_irrefl _)

end ConvexOpen.Chart

/-- A smooth motion with a strictly convex slice has strictly convex
slices throughout a neighborhood of that time in the nonnegative axis. -/
theorem SmoothMotion.eventually_initial (h : SmoothMotion X) (ht : InitialHypersurface (X t)) :
    ∀ᶠ s in 𝓝 t, InitialHypersurface (X s) := by
  obtain ⟨Z,hZ⟩ := h
  let D : ConvexOpen.Chart X := ⟨Z,fun s y => (hZ s y).1,fun s y => (hZ s y).2⟩
  obtain ⟨c,hc⟩ := ConvexOpen.exists_inside ht
  filter_upwards [D.eventually_immersion ht.immersion,D.eventually_inside hc,
    D.eventually_separated ht hc,D.eventually_antipode ht hc] with s hi hc' hs ha
  exact D.initial_of_separated hi hc' hs ha

theorem SmoothMotion.isOpen_initial (h : SmoothMotion X) :
    IsOpen {s : Time | InitialHypersurface (X s)} :=
  isOpen_iff_mem_nhds.mpr fun _ ht => h.eventually_initial ht

end ChristoffelMinkowski.Paper
