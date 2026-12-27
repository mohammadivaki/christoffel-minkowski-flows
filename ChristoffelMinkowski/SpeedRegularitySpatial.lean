module

public import ChristoffelMinkowski.SpeedRegularityRate
public import ChristoffelMinkowski.LabelFlowNewton
public import ChristoffelMinkowski.MotionExtension
public import ChristoffelMinkowski.SupportModel

/-!
# Uniform spatial estimates for the speed

We apply the Newton recursion to the centered support functions on a
fixed annulus. The closure of their orbit provides a compact set of
positive area densities, so taking the negative power and multiplying
by the global coefficient preserve the uniform derivative bounds.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Spherical

open Continuation

namespace SpeedRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {A : SupportSpace E n k}

theorem positive_data (hd : WeakLimit.StrictData (area n) k φ) :
    Positive (fun x : Directions n => φ x.val) :=
  ⟨continuous_iff_continuousAt.mpr fun x =>
    (hd.smooth x).continuousAt.comp continuous_subtypeVal.continuousAt,hd.positive⟩

def densities (F : SupportPath A W) := A.P '' closure F.orbit

theorem compact_orbit (F : SupportPath A W) (H : A.Bounds F.orbit) :
    IsCompact (closure F.orbit) :=
  A.compact_of_bounds H.openSet H.contains H.smooth H.bound

theorem compact_densities (F : SupportPath A W) (H : A.Bounds F.orbit) :
    IsCompact (densities F) := (compact_orbit F H).image A.continuous

theorem positive_densities (hkn : k ≤ n) (F : SupportPath A W) (H : A.Bounds F.orbit) :
    ∀ p ∈ densities F, Positive p := by
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨B,hv,hs⟩ := H.limit_support y hy
  refine ⟨(A.P y).continuous,fun u => ?_⟩
  rw [(A.of_strict hv hs).2.2]
  exact pk_pos hkn (hs u)

theorem density_eq (F : SupportPath A W) {t : ℝ} (ht : 0 ≤ t) (hw : SolvesAt k φ W t) :
    A.P (F.z t) = (W t).p := (A.invariant _ _).trans (F.density ht hw)

theorem density_mem (F : SupportPath A W) {t : ℝ} (ht : 0 ≤ t) (hw : SolvesAt k φ W t) :
    (W t).p ∈ densities F :=
  ⟨F.z t,subset_closure (F.mem_orbit ht),density_eq F ht hw⟩

abbrev Time := Ici (0:ℝ)

def centered (F : SupportPath A W) (t : Time) :=
  Spherical.extend (A.S (F.z t)) ∘ unit

theorem centered_bounds (F : SupportPath A W) (H : A.Bounds F.orbit) (m : ℕ) :
    JetBound (LabelFlow.annulus n) (centered F) m := by
  have hh : JetBound H.U (fun t : Time => Spherical.extend (A.S (F.z t))) m :=
    ⟨fun t _ hx => (H.smooth _ (F.mem_orbit t.prop)).contDiffAt (H.openSet.mem_nhds hx),
      fun j _ => ⟨H.M j,fun t => H.bound j _ (F.mem_orbit t.prop)⟩⟩
  exact hh.comp (LabelFlow.unit_bound n m)
    (fun _ _ hx => H.contains (unit_mem (LabelFlow.annulus_ne hx)))

theorem centered_density (F : SupportPath A W) (H : A.Bounds F.orbit)
    (t : Time) (hw : SolvesAt k φ W t) (u : Directions n) :
    Newton.density k (centered F t) u = (W t).p u := by
  have hs : Newton.Smooth (centered F t) :=
    fun v => (centered_bounds F H 0).smooth t _ (LabelFlow.mem_annulus v)
  have he (v : Directions n) : centered F t v.val = A.S (F.z t) v := by
    rw [centered,Function.comp_apply,show unit v.val = v.val by simp [unit],extend_dir]
  have hp := F.prescribed t.prop hw
  rw [density_eq F t.prop hw,← funext he] at hp
  obtain ⟨r,hr,h⟩ := hp u
  exact (Newton.density_eq k hs hr).trans h

def mu (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (t : ℝ) :=
  multiplier (area n) k (W t).p (fun u => φ u.val)

def velocity (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (t : ℝ) (x : Ambient n) :=
  speed (area n) k (W t).p (fun v => φ v.val) (directionOf x)

theorem velocity_value (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (t : ℝ)
    (x : Directions n) :
    velocity k φ W t x.val = speed (area n) k (W t).p (fun v => φ v.val) x := by
  rw [velocity,direction_unit]

theorem mu_bounds (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (F : SupportPath A W) (H : A.Bounds F.orbit)
    (m : ℕ) : JetBound (tube n) (fun (t : Time) _ => mu k φ W t) m := by
  have := directions_nonempty n
  have hK := compact_densities F H
  obtain ⟨_,hl⟩ := multiplier_lip (area n) hK (positive_densities hkn F H) (positive_data hd) k
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨fun _ _ _ => contDiffAt_const,fun j _ => ?_⟩
  cases j with
  | zero =>
    refine ⟨B,fun t x _ => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact hB _ (density_mem F t.prop (hw _ t.prop))
  | succ j =>
    refine ⟨0,fun _ _ _ => ?_⟩
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]


theorem local_bounds (hkn : k ≤ n) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t)
    (F : SupportPath A W) (H : A.Bounds F.orbit) (m : ℕ) :
    JetBound (tube n) (fun t : Time => LabelFlow.initialSpeed k (centered F t)) m := by
  have hh := LabelFlow.density_bound (centered_bounds F H (m+2)) k
  have hu : JetBound (tube n) (fun _ : Time => unit) m :=
    tube_fixed (fun _ hx => unit_smooth hx) m
  have hd := hh.comp hu (fun _ _ hx => LabelFlow.mem_annulus ⟨_,unit_mem (tube_ne hx)⟩)
  apply hd.compact_comp (w := fun r => -(r ^ (-(1:ℝ) / k)))
    (values_compact (compact_densities F H))
  · intro t x hx
    let u : Directions n := ⟨unit x,unit_mem (tube_ne hx)⟩
    change Newton.ambientDensity k (centered F t) u.val ∈ values (densities F)
    rw [Newton.ambientDensity_dir,centered_density F H t (hw _ t.prop)]
    exact mem_values (density_mem F t.prop (hw _ t.prop)) u
  · intro r hr
    exact (contDiffAt_id.rpow_const_of_ne (values_pos (positive_densities hkn F H) hr).ne').neg

theorem velocity_bounds (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (F : SupportPath A W) (H : A.Bounds F.orbit)
    (m : ℕ) : JetBound (tube n) (fun t : Time => velocity k φ W t) m := by
  have hψ : JetBound (tube n) (fun (_ : Time) x => φ (unit x) ^ (-(1:ℝ)/k)) m := by
    apply tube_fixed _ m
    intro x hx
    let u : Directions n := ⟨unit x,unit_mem hx⟩
    exact ((hd.smooth u).comp x (unit_smooth hx)).rpow_const_of_ne (hd.positive u).ne'
  have hg := ((mu_bounds hkn hd hw F H m).pair hψ).smooth_comp
    (show ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1 * z.2) from contDiff_fst.mul contDiff_snd)
  apply (hg.add (local_bounds hkn hw F H m)).congr (tube_open n)
  intro t x hx
  have he : Newton.ambientDensity k (centered F t) (unit x) =
      (W t).p (directionOf x) := by
    rw [← directionOf_val hx,Newton.ambientDensity_dir,centered_density F H t (hw _ t.prop)]
  simp only [velocity,speed,mu,LabelFlow.initialSpeed,he,directionOf_val hx,sub_eq_add_neg]

end SpeedRegularity
end ChristoffelMinkowski.Spherical

