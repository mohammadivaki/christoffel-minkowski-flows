module

public import ChristoffelMinkowski.LabelFlowSlab
public import ChristoffelMinkowski.LabelFlowTime
public import ChristoffelMinkowski.FamilyDensity
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Temporal regularity for the support function equation

We write the right side in terms of the Newton polynomials of the
principal radii. All spatial derivatives of the density and of the
normal speed have the same joint regularity as those of the support
function. Integration in time then raises that regularity by one.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}

open Spherical.Newton MeasureTheory

variable {m : ℕ∞} {U : Set (Ambient n)} {S : ℝ → Ambient n → ℝ}
    {V : ℝ → Ambient n → Ambient n}

theorem global_mixed {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : Ambient n → F} (hU : IsOpen U) (hΦ : ContDiff ℝ ∞ Φ) :
    Mixed m T U (fun _ => Φ) := Mixed.fixed hU hΦ.contDiffOn

theorem project_mixed (hv : Mixed m T U V) :
    Mixed m T U (fun i x => Newton.project x (V i x)) := by
  have hU := hv.domain
  have hx : Mixed m T U (fun _ : ℝ => id) := global_mixed hU contDiff_id
  exact (hx.pair hv).smooth_comp
    (show ContDiff ℝ ∞ (fun p : Ambient n × Ambient n => Newton.project p.1 p.2) from
      contDiff_snd.sub ((contDiff_fst.inner ℝ contDiff_snd).smul contDiff_fst))

theorem radii_mixed (hs : Mixed m T U S) (hv : Mixed m T U V) :
    Mixed m T U (fun i x => ambientR (S i) x (V i x)) := by
  have hU := hv.domain
  have hx : Mixed m T U (fun _ : ℝ => id) := global_mixed hU contDiff_id
  have hp := project_mixed hv
  have hD := (hs.derivative.pair hx).smooth_comp
    (show ContDiff ℝ ∞ (fun p : (Ambient n →L[ℝ] ℝ) × Ambient n => p.1 p.2) from
      contDiff_fst.clm_apply contDiff_snd)
  have he := (hs.derivative.derivative.pair hp).smooth_comp
    (show ContDiff ℝ ∞ (fun p : (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) × Ambient n =>
      p.1 p.2) from contDiff_fst.clm_apply contDiff_snd)
  have hR : ContDiff ℝ ∞ (Newton.raise (n := n)) :=
    ContDiff.sum fun _ _ => (contDiff_id.clm_apply contDiff_const).smul contDiff_const
  have h₀ := (hs.pair hD).smooth_comp
    (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 - p.2) from contDiff_fst.sub contDiff_snd)
  exact project_mixed ((he.smooth_comp hR).add ((h₀.pair hp).smooth_comp
    (show ContDiff ℝ ∞ (fun p : ℝ × Ambient n => p.1 • p.2) from
      contDiff_fst.smul contDiff_snd)))

theorem scalar_mixed (k : ℕ) {Y : ℝ → Ambient n → Ambient n → Ambient n}
    (hy : ∀ j, Mixed m T U (fun i x => Y i x (axes n j))) :
    Mixed m T U (fun i x => ambientScalar k (Y i x)) := by
  have hU := (hy 0).domain
  have hh (j) := (hy j).smooth_comp
    (show ContDiff ℝ ∞ (fun w : Ambient n => ⟪w,axes n j⟫) from
      contDiff_id.inner ℝ contDiff_const)
  have he (J : Finset (Fin (n+1))) : Mixed m T U
      (fun i x => ∑ j ∈ J, ⟪Y i x (axes n j),axes n j⟫) := by
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact global_mixed hU contDiff_const
    | @insert j J hJ ih =>
      simp only [Finset.sum_insert hJ]
      exact (hh j).add ih
  exact (he Finset.univ).smooth_comp
    (show ContDiff ℝ ∞ (fun p : ℝ => p / ((k:ℝ)+1)) from contDiff_id.div_const _)

theorem tensor_mixed (hs : Mixed m T U S) (k : ℕ)
    (hv : Mixed m T U V) :
    Mixed m T U (fun i x => ambientTensor (S i) k x (V i x)) := by
  have hU := hs.domain
  induction k generalizing V with
  | zero => exact project_mixed hv
  | succ k ih =>
    let Y := fun i x w => ambientTensor (S i) k x (ambientR (S i) x w)
    have hY := scalar_mixed (Y := Y) k (fun j => ih (radii_mixed hs
      (global_mixed hU (contDiff_const (c := axes n j)))))
    have hp := (hY.pair (project_mixed hv)).smooth_comp
      (show ContDiff ℝ ∞ (fun p : ℝ × Ambient n => p.1 • p.2) from
        contDiff_fst.smul contDiff_snd)
    exact (hp.pair (ih (radii_mixed hs hv))).smooth_comp
      (show ContDiff ℝ ∞ (fun p : Ambient n × Ambient n => p.1 - p.2) from
        contDiff_fst.sub contDiff_snd)

theorem density_mixed (hs : Mixed m T U S) (k : ℕ) :
    Mixed m T U (fun i => ambientDensity k (S i)) := by
  have hU := hs.domain
  cases k with
  | zero => exact global_mixed hU contDiff_const
  | succ k =>
    let Y := fun i x w => ambientTensor (S i) k x (ambientR (S i) x w)
    exact scalar_mixed (Y := Y) k (fun j => tensor_mixed hs k (radii_mixed hs
      (global_mixed hU (contDiff_const (c := axes n j)))))


theorem Mixed.rpow {f : ℝ → Ambient n → ℝ} (h : Mixed m T U f)
    (hp : ∀ t ∈ Icc 0 T, ∀ x ∈ U, 0 < f t x) (c : ℝ) :
    Mixed m T U (fun t x => f t x ^ c) :=
  h.comp isOpen_Ioi
    (fun _ hx => (contDiffAt_id.rpow_const_of_ne (show _ ≠ (0:ℝ) from (mem_Ioi.mp hx).ne')).contDiffWithinAt)
    (fun _ ht _ hx => hp _ ht _ hx)

abbrev offZero (n : ℕ) := ({0} : Set (Ambient n))ᶜ

theorem offZero_open (n : ℕ) : IsOpen (offZero n) := isClosed_singleton.isOpen_compl

theorem offZero_dir (u : Directions n) : u.val ∈ offZero n := by
  change u.val ≠ 0
  exact norm_ne_zero_iff.mp (by simp)

theorem unit_in (n : ℕ) : MapsTo unit (offZero n) (offZero n) :=
  fun _ hx => offZero_dir ⟨_,unit_mem hx⟩

theorem unit_on (n : ℕ) : ContDiffOn ℝ ∞ unit (offZero n) :=
  fun _ hx => (unit_smooth hx).contDiffWithinAt

theorem radial_density (hs : Mixed m T (offZero n) s) (k : ℕ) :
    Mixed m T (offZero n) (fun t x => ambientDensity k (s t) (unit x)) :=
  (density_mixed hs k).precomp (offZero_open n) (unit_on n) (unit_in n)

theorem radial_density_pos (hp : ∀ t ∈ Icc 0 T, ∀ u, 0 < Newton.density k (s t) u)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Ambient n) (hx : x ∈ offZero n) :
    0 < ambientDensity k (s t) (unit x) := by
  rw [ambientDensity_dir k (s t) ⟨_,unit_mem hx⟩]
  exact hp t ht _

theorem projected_data (hφ : Newton.Smooth φ) (hφp : ∀ u : Directions n, 0 < φ u.val)
    (c : ℝ) : Mixed m T (offZero n) (fun _ x => φ (unit x) ^ c) := by
  have hh : ContDiffOn ℝ ∞ (fun x : Ambient n => φ (unit x)) (offZero n) :=
    fun x hx => ((hφ ⟨_,unit_mem hx⟩).comp x (unit_smooth hx)).contDiffWithinAt
  exact (Mixed.fixed (offZero_open n) hh).rpow (fun _ _ _ hx => hφp ⟨_,unit_mem hx⟩) c

theorem sphere_integral (hT : 0 < T) (hs : Mixed m T (offZero n) s) :
    ContDiffOn ℝ m (fun t => ∫ u : Directions n, s t u.val ∂area n) (Icc 0 T) := by
  have hi := Convex.contDiffOn_integral_smul_of_contDiffOn
    (F := s.uncurry) (μ := area n) (integrable_const (1:ℝ))
    (continuous_subtypeVal (p := fun x => x ∈ sphere (0:Ambient n) 1))
    (convex_Icc 0 T) (uniqueDiffOn_Icc hT)
    (UniqueDiffOn.prod (uniqueDiffOn_Icc hT) (offZero_open n).uniqueDiffOn)
    hs.joint (fun _ ht u => ⟨ht,offZero_dir u⟩)
  simpa only [one_smul,Function.uncurry] using hi

theorem multiplier_regular (hT : 0 < T) (hs : Mixed m T (offZero n) s)
    (hp : ∀ t ∈ Icc 0 T, ∀ u, 0 < Newton.density k (s t) u)
    (hφ : Newton.Smooth φ) (hφp : ∀ u : Directions n, 0 < φ u.val) :
    ContDiffOn ℝ m
      (fun t => multiplier (area n) k (Newton.density k (s t)) (fun v => φ v.val)) (Icc 0 T) := by
  have hD := radial_density hs k
  have hN := sphere_integral hT (hD.rpow (radial_density_pos hp) (((k:ℝ)-1)/k))
  have hR := sphere_integral hT ((projected_data hφ hφp (-(1:ℝ) / k)).mul hD)
  have he (u : Directions n) : unit u.val = u.val := by simp [unit]
  simp only [he,ambientDensity_dir] at hN hR
  apply hN.div hR
  intro t ht
  have := directions_nonempty n
  have hP : Positive (Newton.density k (s t)) := by
    refine ⟨?_,hp t ht⟩
    have hc : Continuous (fun u : Directions n => ambientDensity k (s t) u.val) :=
      continuous_iff_continuousAt.mpr fun u => (((density_mixed hs k).slices t ht).contDiffAt
        ((offZero_open n).mem_nhds (offZero_dir u))).continuousAt.comp continuousAt_subtypeVal
    simpa only [ambientDensity_dir] using hc
  have hQ : Positive (fun u : Directions n => φ u.val) := ⟨hφ.cont,hφp⟩
  exact (((hQ.power _).mul hP).integral_pos (area n)).ne'

/-- The extension of the speed by constancy along rays. -/
def radialSpeed (k : ℕ) (φ : Ambient n → ℝ) (s : ℝ → Ambient n → ℝ)
    (t : ℝ) (x : Ambient n) :=
  multiplier (area n) k (Newton.density k (s t)) (fun v => φ v.val) *
    φ (unit x) ^ (-(1:ℝ) / k) - ambientDensity k (s t) (unit x) ^ (-(1:ℝ) / k)

theorem speed_mixed (hT : 0 < T) (hs : Mixed m T (offZero n) s)
    (hp : ∀ t ∈ Icc 0 T, ∀ u, 0 < Newton.density k (s t) u)
    (hφ : Newton.Smooth φ) (hφp : ∀ u : Directions n, 0 < φ u.val) :
    Mixed m T (offZero n) (radialSpeed k φ s) :=
  ((Mixed.time (offZero_open n) (multiplier_regular hT hs hp hφ hφp)).mul
    (projected_data hφ hφp _)).sub ((radial_density hs k).rpow (radial_density_pos hp) _)

/-- Smooth spatial dependence of the continuous time paths, together
with the support function equation, implies smoothness up to the
initial and final times. -/
theorem temporal_bootstrap {g : Ambient n → C(Icc (0:ℝ) T,ℝ)} (hT : 0 < T)
    (hg : ∀ u : Directions n, ContDiffAt ℝ ∞ g u.val)
    (he : ∀ t : Icc (0:ℝ) T, ∀ y, g y t = s t y)
    (hr : ∀ t ∈ Icc 0 T, ∀ u : Directions n, ∀ r : ℝ, 0 < r → s t (r • u.val) = s t u.val)
    (hp : ∀ t ∈ Icc 0 T, ∀ u, 0 < Newton.density k (s t) u)
    (hφ : Newton.Smooth φ) (hφp : ∀ u : Directions n, 0 < φ u.val)
    (heq : ∀ t ∈ Icc 0 T, ∀ u : Directions n, HasDerivWithinAt (fun r => s r u.val)
      (multiplier (area n) k (Newton.density k (s t)) (fun v => φ v.val) *
        φ u.val ^ (-(1:ℝ) / k) - Newton.density k (s t) u ^ (-(1:ℝ) / k)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ u : Directions n, ContDiffWithinAt ℝ ∞ s.uncurry
      (Icc 0 T ×ˢ univ) (t,u.val) := by
  have hh (t) (ht : t ∈ Icc 0 T) (x : Ambient n) (hx : x ∈ offZero n) :
      s t x = s t (unit x) := by
    have hu := hr t ht ⟨_,unit_mem hx⟩ ‖x‖ (norm_pos_iff.mpr hx)
    simpa only [unit,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)] using hu
  have hC : ContDiffOn ℝ ∞ g (offZero n) := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply ((hg ⟨_,unit_mem hx⟩).comp x (unit_smooth hx)).congr_of_eventuallyEq
    filter_upwards [(offZero_open n).mem_nhds hx] with y hy
    ext t
    exact (he t y).trans ((hh t t.prop y hy).trans (he t _).symm)
  have hD (t) (ht : t ∈ Icc 0 T) (x : Ambient n) (hx : x ∈ offZero n) :
      HasDerivWithinAt (fun r => s r x) (radialSpeed k φ s t x) (Icc 0 T) t := by
    rw [radialSpeed,ambientDensity_dir k (s t) ⟨_,unit_mem hx⟩]
    exact (heq t ht ⟨_,unit_mem hx⟩).congr (fun r h => hh r h x hx) (hh t ht x hx)
  have hs (m : ℕ) : Mixed m T (offZero n) s := by
    induction m with
    | zero => exact Mixed.of_continuousMap (offZero_open n) hC he
    | succ m ih =>
      rw [Nat.cast_succ]
      exact Mixed.step hT ih (speed_mixed hT ih hp hφ hφp) hD
  intro t ht u
  apply contDiffWithinAt_infty.mpr
  intro m
  have hJ : ContDiffOn ℝ m s.uncurry (Icc 0 T ×ˢ offZero n) := by
    simpa using (hs m).joint
  apply (hJ (t,u.val) ⟨ht,offZero_dir u⟩).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Prod.snd ⁻¹' offZero n,
    continuous_snd.continuousAt.preimage_mem_nhds ((offZero_open n).mem_nhds (offZero_dir u)),
    fun _ h => ⟨h.2.1,h.1⟩⟩

end ChristoffelMinkowski.LabelFlow

