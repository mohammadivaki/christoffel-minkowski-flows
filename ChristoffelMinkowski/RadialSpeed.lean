module

public import ChristoffelMinkowski.SignedDistance
public import ChristoffelMinkowski.FamilyDensity
public import ChristoffelMinkowski.SpatialData

/-!
# Smooth extension of the speed in the coordinates of (6.2)

The spatial gradient of the signed distance is the outward unit normal
at a point of the hypersurface. Evaluate the area density on this normal
by the Newton recursion. In particular no regularity of ordered eigenvalues
at a point of multiplicity is needed.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.Speed
open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ}
  {z x : Ambient n} {u : Directions n}

def support (W : ℝ → Slice n) (s : ℝ) :=
  extend (Embedding.support (W s).X)

def shapeSpeed (k : ℕ) (W : ℝ → Slice n) (s : ℝ) (x : Ambient n) :=
  Newton.ambientDensity k (support W s) (Signed.N W s x) ^ (-(1:ℝ) / k)

def position (W : ℝ → Slice n) (z : Ambient n) (s : ℝ) (x : Ambient n) :=
  z + radius W z s x • unit x

def U (k : ℕ) (W : ℝ → Slice n) (z : Ambient n) (s : ℝ) (x : Ambient n) :=
  shapeSpeed k W s (position W z s x)

theorem support_smooth (hw : SolvesAt k φ W t) : Newton.Smooth (support W t) :=
  fun u => (hw.smooth_support u).comp (f := fun x => (t,x)) _ (contDiffAt_const.prodMk contDiffAt_id)

theorem radii (hw : SolvesAt k φ W t) (y : Directions n) :
    Newton.ambientDensity k (support W t) ((W t).ν y).val =
      pk k (fun i => ((W t).κ y i)⁻¹) := by
  rw [Newton.ambientDensity_dir]
  apply Newton.density_eq k (support_smooth hw)
  simpa only [support,extend_dir] using hw.radii y

theorem on_surface (hkn : k ≤ n) (hw : SolvesAt k φ W t) (y : Directions n) :
    shapeSpeed k W t ((W t).X y) = speedF k W t y := by
  rw [shapeSpeed, (Signed.on_surface hw y).2, radii hw, speedF,
    curvatureSpeed_eq hkn (fun i => inv_pos.mp ((hw.radii y).1 i))]

theorem smooth_surface (hkn : k ≤ n) (hw : SolvesAt k φ W t) (y : Directions n) :
    ContDiffAt ℝ ∞ (shapeSpeed k W).uncurry (t,(W t).X y) := by
  have hh : ContDiffAt ℝ ∞ (support W).uncurry (t,Signed.N W t ((W t).X y)) := by
    rw [(Signed.on_surface hw y).2]
    exact hw.smooth_support _
  have hn : Newton.ambientDensity k (support W t) (Signed.N W t ((W t).X y)) ≠ 0 := by
    rw [(Signed.on_surface hw y).2, radii hw]
    exact (pk_pos hkn (hw.radii y).1).ne'
  exact ((Newton.smooth_ambientDensity k hh).rpow_const_of_ne hn).comp
    (f := fun p : ℝ × Ambient n => (p.1,Signed.N W p.1 p.2)) _
      (contDiffAt_fst.prodMk (Signed.smooth_N hw y))

theorem ray_position (h : Regular W z t) (u : Directions n) :
    position W z t u.val = (W t).X (label W z t u) := by
  rw [position,h.radial]
  simp [unit]

theorem smooth (hkn : k ≤ n) (hw : SolvesAt k φ W t) (h : Regular W z t) (u : Directions n) :
    ContDiffAt ℝ ∞ (U k W z).uncurry (t,u.val) := by
  have hf := smooth_surface hkn hw (label W z t u)
  rw [← ray_position h] at hf
  have hu : ContDiffAt ℝ ∞ (position W z).uncurry (t,u.val) :=
    contDiffAt_const.add ((h.smooth_radius u).1.smul
      ((unit_smooth (w := u.val) (norm_ne_zero_iff.mp (by simp))).comp (f := Prod.snd) (t,u.val) contDiffAt_snd))
  exact hf.comp (f := fun p : ℝ × Ambient n => (p.1,position W z p.1 p.2)) _
    (contDiffAt_fst.prodMk hu)

theorem value (hkn : k ≤ n) (hw : SolvesAt k φ W t) (h : Regular W z t) (u : Directions n) :
    U k W z t u.val = speedF k W t (label W z t u) := by
  rw [U,ray_position h,on_surface hkn hw]

theorem scale (k : ℕ) (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (x : Ambient n)
    {r : ℝ} (hr : 0 < r) : U k W z t (r • x) = U k W z t x := by
  have hu : unit (r • x) = unit x := by
    simp only [unit, norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_inv_rev,smul_smul]
    rw [mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
  rw [U,U,position,position,hu,radius_scale W z t x hr]

theorem along (hkn : k ≤ n) (hw : SolvesAt k φ W t) (h : Regular W z t) (y : Directions n) :
    U k W z t ((W t).X y - z) = speedF k W t y := by
  obtain ⟨u,rfl⟩ := h.onto y
  rw [h.radial,add_sub_cancel_left,scale _ _ _ _ _ (h.positive u),value hkn hw h]

theorem smooth_off_zero (hkn : k ≤ n) (hw : SolvesAt k φ W t) (h : Regular W z t)
    (hx : x ≠ 0) : ContDiffAt ℝ ∞ (U k W z).uncurry (t,x) := by
  have a := smooth hkn hw h ⟨_,unit_mem hx⟩
  have b := a.comp (f := fun p : ℝ × Ambient n => (p.1,‖x‖⁻¹ • p.2)) (t,x)
    (contDiffAt_fst.prodMk (ContDiffAt.const_smul _ contDiffAt_snd))
  exact b.congr_of_eventuallyEq (Eventually.of_forall fun p =>
    (scale k W z p.1 p.2 (inv_pos.mpr (norm_pos_iff.mpr hx))).symm)

theorem spatial (hkn : k ≤ n) (hw : SolvesAt k φ W t) (h : Regular W z t)
    (hx : x ≠ 0) : ContDiffAt ℝ ∞ (U k W z t) x :=
  (smooth_off_zero hkn hw h hx).comp (f := fun w => (t,w)) x (contDiffAt_const.prodMk contDiffAt_id)

/-- A fixed interior point is admissible also at all sufficiently close
times at which the embedding solves the flow. -/
theorem nearby (hw : ∀ᶠ s in 𝓝 t, SolvesAt k φ W s) (h : Regular W z t) :
    ∀ᶠ s in 𝓝 t, Regular W z s := by
  let g := fun s => Homotopy.gap (Embedding.support (W s).X) z
  have hp : ∀ u, 0 < g t u :=
    (Approximation.mem_interior_iff (Embedding.support (W t).X).continuous).mp h.inside
  have hh : ∀ᶠ s in 𝓝 t, ∀ u, 0 < g s u := by
    simp only [← forall_mem_univ (p := fun u => 0 < g _ u)]
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    have hs : ContinuousAt (fun p : ℝ × Directions n =>
        Embedding.support (W p.1).X p.2) (t,u) := by
      have hh := (hw.self_of_nhds.smooth_support u).continuousAt.comp
        (f := fun p : ℝ × Directions n => (p.1,p.2.val)) (x := (t,u))
          (continuousAt_fst.prodMk (continuous_subtypeVal.comp continuous_snd).continuousAt)
      simpa only [Function.comp_def,extend_dir] using hh
    have hc : ContinuousAt g.uncurry (t,u) := hs.sub (continuousAt_const.inner
      (continuous_subtypeVal.comp continuous_snd).continuousAt)
    exact continuousAt_const.eventually_lt hc (hp u)
  exact (hw.and hh).mono fun s hs => hs.1.radial
    ((Approximation.mem_interior_iff (Embedding.support (W s).X).continuous).mpr hs.2)

end ChristoffelMinkowski.Continuation.Radial.Speed
