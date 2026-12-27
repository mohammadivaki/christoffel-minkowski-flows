module

public import ChristoffelMinkowski.FullIntervalRestriction
public import ChristoffelMinkowski.StrictInitial
public import ChristoffelMinkowski.ShortExistence

/-!
# Finite time estimates before continuation

By uniqueness the solutions from the same initial embedding agree on
their common interval. We take their union and work only at times
covered by one of the solutions. This gives a common domain for the
estimates in Sections 3 through 5, even if the lifetimes have a finite
supremum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

/-- Times covered by a finite interval of smooth existence. -/
def domain (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) :=
  {t | ∃ T, SolvesOn k φ W 0 T ∧ t ∈ Ico 0 T}

theorem domain_of_solves (hw : SolvesOn k φ W 0 T) : Ico 0 T ⊆ domain k φ W :=
  fun _ ht => ⟨T,hw,ht⟩

theorem times_subset (ha : a ∈ Ico 0 T) : times P a T ⊆ Ico 0 T :=
  fun _ ht => ⟨ha.1.trans ht.1,(lt_min_iff.mp ht.2).2⟩

theorem times_left (ha : a ∈ Ico 0 T) : a ∈ times P a T :=
  ⟨le_rfl,lt_min (lt_add_of_pos_right _ P.duration_pos) ha.2⟩

/-- The constants control every finite interval on which the motion
is defined. A single short interval suffices at the initial time. -/
structure FiniteGeometry (k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds)
    (W : ℝ → Slice n) (U : ℝ) : Prop where
  start : ∃ T > (0:ℝ), SolvesOn k φ W 0 T
  size : SizeBounds k φ (W 0) P
  anisotropy : AnisotropyBounds k φ P.G P.H
  geometry : ∀ T : ℝ, 0 < T → SolvesOn k φ W 0 T → Geometry k P W T
  positive : 0 < U
  data : Data k φ P W (domain k φ W) U

/-- Apply Lemma 5.2 with the same bound on the initial speed for
every final time. -/
theorem finite_geometry (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hstart : ∃ T > (0:ℝ), SolvesOn k φ W 0 T)
    (hf : LocalSupports (Space.model n k hk) φ (W 0))
    (hb : SizeBounds k φ (W 0) P) (ha : AnisotropyBounds k φ P.G P.H) :
    ∃ U : ℝ, FiniteGeometry k φ P W U := by
  have hgeom (T : ℝ) (hT : 0 < T) (hw : SolvesOn k φ W 0 T) :=
    hb.geometry hkn hk hd hf ha T hT W rfl hw
  obtain ⟨T,hT,hw⟩ := hstart
  have hc : ContinuousOn (fun y => speedF k W 0 y) univ :=
    (hgeom T hT hw).continuous.comp (f := fun x : Directions n => ((0 : ℝ),x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨⟨le_rfl,hT⟩,mem_univ x⟩)
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc
  have hi (y : Directions n) : speedF k W 0 y ≤ D :=
    (le_abs_self _).trans (hD y (mem_univ _))
  let c := P.δ ^ 2 * P.ε
  let Q := P.quadratic n k
  let U := max (max (D / P.δ) (Q / c)) (max (1 / (P.duration / 2)) ((Q + 1) / c)) * P.D
  have hp : Positive (fun u : Directions n => φ u.val) := ⟨Newton.Smooth.cont hd.smooth,hd.positive⟩
  refine ⟨max 1 U,⟨T,hT,hw⟩,hb,ha,hgeom,one_pos.trans_le (le_max_left _ _),
    data_of_size hkn hp hb rfl (fun _ ht => ht) ?_⟩
  rintro t ⟨S,hs,ht⟩ y
  exact ((hgeom _ (ht.1.trans_lt ht.2) hs).upper_bound hs hk hkn hi t ht y).trans
    (le_max_right _ _)

/-- The union is used solely to choose constants. Its restriction to
every given finite time of existence agrees with the given solution. -/
theorem finite_motion {X : C(Directions n, Ambient n)} (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hx : StrictInitial X) :
    ∃ (W : ℝ → Slice n) (P : Continuation.Bounds) (U : ℝ),
      FiniteGeometry k φ P W U ∧
        ∀ T > 0, ∀ V : ℝ → Slice n, (V 0).X = X → SolvesOn k φ V 0 T →
          SolvesOn k φ W 0 T ∧ EqOn V W (Ico 0 T) := by
  obtain ⟨Z,hz,P,hstart,hf,hb,ha⟩ :=
    initial_estimates (Short.short_time hk hkn hd) hk hkn hd (hx.initial k)
  have hu := flow_uniqueness hk hkn hd
  obtain ⟨W,h₀,hw⟩ := union_solution hu hstart
  subst Z
  have hs (T) (hT : T ∈ lifetimes k φ (W 0)) : SolvesOn k φ W 0 T :=
    fun t ht => hw t ht.1 ⟨T,hT,ht.2⟩
  obtain ⟨S,hS⟩ := hstart
  have hshort := hs S hS
  obtain ⟨U,hU⟩ := finite_geometry hk hkn hd ⟨S,hS.1,hshort⟩ hf hb ha
  refine ⟨W,P,U,hU,fun T hT V hV hv => ?_⟩
  have he := hV.trans hz.symm
  have hmin := lt_min hT hS.1
  have hi : V 0 = W 0 := hu 0 _ hmin V W he (hv.restrict le_rfl (min_le_left _ _))
    (hshort.restrict le_rfl (min_le_right _ _)) ⟨le_rfl,hmin⟩
  have hT' := hs T ⟨hT,V,hi,hv⟩
  exact ⟨hT',hu 0 T hT V W he hv hT'⟩

end ChristoffelMinkowski.Spherical.FullInterval
