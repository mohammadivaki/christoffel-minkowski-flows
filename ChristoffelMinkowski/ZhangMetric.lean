module

public import ChristoffelMinkowski.ZhangBody

/-!
# Openness in the space of even Hölder functions
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

/-- The space of even Hölder data on the sphere with the maximum of
the uniform norm and the Hölder seminorm. -/
@[ext] structure EvenData (n : ℕ) (α : ℝ) where
  val : Directions n → ℝ
  even : Even val
  bound : ∃ C, Control α C val

namespace EvenData

variable (p q r : EvenData n α)

def bounds : Set ℝ := {c | Control α c (p.val-q.val)}

theorem bounds_nonempty : (bounds p q).Nonempty := by
  obtain ⟨a,ha⟩ := p.bound
  obtain ⟨b,hb⟩ := q.bound
  exact ⟨a+b,ha.sub hb⟩

theorem bounds_bdd : BddBelow (bounds p q) :=
  ⟨0,fun _ h => Control.nonneg h⟩

def distance := sInf (bounds p q)

theorem control : Control α (distance p q) (p.val - q.val) := by
  constructor
  · intro u
    exact le_csInf (bounds_nonempty p q) fun _ h => Control.bound h u
  intro u v
  rcases (Real.rpow_nonneg (norm_nonneg (u.val - v.val)) α).eq_or_lt with h|h
  · obtain ⟨a,ha⟩ := bounds_nonempty p q
    simpa only [← h,mul_zero] using Control.holder ha u v
  exact (div_le_iff₀ h).mp (le_csInf (bounds_nonempty p q) fun _ h' =>
    (div_le_iff₀ h).mpr (Control.holder h' u v))

theorem distance_le : distance p q ≤ C ↔ Control α C (p.val - q.val) :=
  ⟨(control p q).mono,fun h => csInf_le (bounds_bdd p q) h⟩

instance : MetricSpace (EvenData n α) where
  dist := distance
  dist_self p := le_antisymm ((distance_le p p).mpr (by rw [sub_self]; exact Control.zero _ _ _))
    (control p p).nonneg
  dist_comm p q := le_antisymm
    ((distance_le p q).mpr (by simpa only [neg_sub] using (control q p).neg))
    ((distance_le q p).mpr (by simpa only [neg_sub] using (control p q).neg))
  dist_triangle p q r := (distance_le p r).mpr (by
    simpa only [sub_add_sub_cancel] using (control p q).add (control q r))
  eq_of_dist_eq_zero := by
    intro p q h
    change distance p q = 0 at h
    apply EvenData.ext
    funext u
    have hu := (control p q).bound u
    rw [h,Pi.sub_apply,norm_le_zero_iff,sub_eq_zero] at hu
    exact hu

theorem dist_le_iff : dist p q ≤ C ↔ Control α C (p.val-q.val) := distance_le p q

end EvenData

def realizable (n k : ℕ) (α : ℝ) : Set (EvenData n α) :=
  {p | ∃ K : ConvexBody (Ambient n), BodyClass α K ∧ Prescribes k K p.val}

theorem isOpen_realizable (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1) :
    IsOpen (realizable n k α) := by
  apply Metric.isOpen_iff.mpr
  rintro p ⟨K,hK,hp⟩
  obtain ⟨B,hB,h⟩ := neighborhood hk hkn hα ha hK hp
  refine ⟨B,hB,fun q hq => ?_⟩
  exact (h q.val q.even ((q.dist_le_iff p).mp (mem_ball.mp hq).le)).exists

end ChristoffelMinkowski.Zhang
