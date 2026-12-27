module

public import ChristoffelMinkowski.NewtonDensity

/-!
# Smooth dependence of the area density on a family of supports

The spatial derivatives of the supports depend smoothly on the parameters
and the spatial variable. We apply the Newton recursion in ambient coordinates
to avoid differentiating the individual principal radii. On the sphere the
resulting scalar is the area density. Where it is positive we may take the
reciprocal root and extend it homogeneously with degree one.
-/

@[expose] public section
noncomputable section

open Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

variable {n k : ℕ} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → Ambient n → ℝ} {q : D} {x : Ambient n}

/-- Homogeneous extension of degree one, defined even when the data are
known to be continuous only for parameters near a fixed value. -/
def rawExtend (s : Directions n → ℝ) (w : Ambient n) : ℝ :=
  if hw : w = 0 then 0 else
    ‖w‖ * s ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw]⟩

theorem rawExtend_eq_extend (s : C(Directions n, ℝ)) : rawExtend s = extend s := rfl

@[simp] theorem rawExtend_dir (s : Directions n → ℝ) (u : Directions n) :
    rawExtend s u.val = s u := by
  have hn := norm_eq_of_mem_sphere u
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  rw [rawExtend, dite_eq_right hu]
  simp [hn]

/-- Joint smoothness is preserved by homogeneous extension from the sphere. -/
theorem rawExtend_smooth {u : Directions n}
    (hs : ContDiffAt ℝ ∞ f.uncurry (q, u.val)) :
    ContDiffAt ℝ ∞ (fun p : D × Ambient n =>
      rawExtend (fun w : Directions n => f p.1 w.val) p.2) (q, u.val) := by
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hr : ContDiffAt ℝ ∞ (fun p : D × Ambient n => ‖p.2‖) (q, u.val) :=
    (contDiffAt_norm ℝ hn).comp (f := Prod.snd) (q, u.val) contDiffAt_snd
  let G := fun p : D × Ambient n => (p.1, ‖p.2‖⁻¹ • p.2)
  have hG : ContDiffAt ℝ ∞ G (q, u.val) :=
    contDiffAt_fst.prodMk ((hr.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_snd)
  have hf : ContDiffAt ℝ ∞ f.uncurry (G (q, u.val)) := by simpa [G] using hs
  refine (hr.mul (hf.comp (q, u.val) hG)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto (q, u.val)).eventually (eventually_ne_nhds hn)]
    with p hp
  rw [rawExtend, dite_eq_right hp]
  rfl

namespace Newton

/-- Differentiate with respect to the second variable while retaining
smooth dependence on both variables. -/
theorem smooth_spatial_fderiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : D → V → W} {v : V}
    (hg : ContDiffAt ℝ ∞ g.uncurry (q, v)) :
    ContDiffAt ℝ ∞ (fun p : D × V => fderiv ℝ (g p.1) p.2) (q, v) := by
  let G := fun (p : D × V) w => g p.1 w
  have hc : ContDiffAt ℝ ∞ G.uncurry ((q, v), v) :=
    hg.comp (f := fun z : (D × V) × V => (z.1.1, z.2)) ((q, v), v)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (x₀ := (q, v)) (f := G) (g := Prod.snd)
    (m := ∞) hc contDiffAt_snd (by simp)

variable {V : D × Ambient n → Ambient n}

private theorem smooth_project (hV : ContDiffAt ℝ ∞ V (q, x)) :
    ContDiffAt ℝ ∞ (fun p => project p.2 (V p)) (q, x) :=
  hV.sub ((contDiffAt_snd.inner ℝ hV).smul contDiffAt_snd)

private theorem smooth_raise {L : D × Ambient n → Ambient n →L[ℝ] ℝ}
    (hL : ContDiffAt ℝ ∞ L (q, x)) :
    ContDiffAt ℝ ∞ (fun p => raise (L p)) (q, x) :=
  ContDiffAt.sum fun _ _ => (hL.clm_apply contDiffAt_const).smul contDiffAt_const

theorem smooth_family_radii (hs : ContDiffAt ℝ ∞ f.uncurry (q, x))
    (hV : ContDiffAt ℝ ∞ V (q, x)) :
    ContDiffAt ℝ ∞ (fun p => ambientR (f p.1) p.2 (V p)) (q, x) := by
  have hd := smooth_spatial_fderiv hs
  have he := smooth_spatial_fderiv (g := fun a => fderiv ℝ (f a)) hd
  exact smooth_project ((smooth_raise (he.clm_apply (smooth_project hV))).add
    ((hs.sub (hd.clm_apply contDiffAt_snd)).smul (smooth_project hV)))

theorem smooth_family_tensor (hs : ContDiffAt ℝ ∞ f.uncurry (q, x))
    (k : ℕ) (hV : ContDiffAt ℝ ∞ V (q, x)) :
    ContDiffAt ℝ ∞ (fun p => ambientTensor (f p.1) k p.2 (V p)) (q, x) := by
  induction k generalizing V with
  | zero => exact smooth_project hV
  | succ k ih =>
    have hY (m) : ContDiffAt ℝ ∞ (fun p : D × Ambient n =>
        ambientTensor (f p.1) k p.2 (ambientR (f p.1) p.2 (axes n m))) (q, x) :=
      ih (smooth_family_radii hs contDiffAt_const)
    have hc : ContDiffAt ℝ ∞ (fun p : D × Ambient n => ambientScalar k
        (fun w => ambientTensor (f p.1) k p.2 (ambientR (f p.1) p.2 w))) (q, x) :=
      (ContDiffAt.sum fun m _ => (hY m).inner ℝ contDiffAt_const).div_const _
    exact (hc.smul (smooth_project hV)).sub (ih (smooth_family_radii hs hV))

/-- The Newton polynomial in ambient coordinates. Its restriction to the
sphere is the density, for any choice of extension of a smooth support. -/
def ambientDensity : ℕ → (Ambient n → ℝ) → Ambient n → ℝ
  | 0, _, _ => 1
  | l + 1, s, w => ambientScalar l (fun v => ambientTensor s l w (ambientR s w v))

@[simp] theorem ambientDensity_dir (k : ℕ) (s : Ambient n → ℝ) (u : Directions n) :
    ambientDensity k s u.val = density k s u := by cases k <;> rfl

theorem smooth_ambientDensity (k : ℕ) (hs : ContDiffAt ℝ ∞ f.uncurry (q, x)) :
    ContDiffAt ℝ ∞ (fun p : D × Ambient n => ambientDensity k (f p.1) p.2) (q, x) := by
  cases k with
  | zero => exact contDiffAt_const
  | succ k =>
    have hY (m) : ContDiffAt ℝ ∞ (fun p : D × Ambient n =>
        ambientTensor (f p.1) k p.2 (ambientR (f p.1) p.2 (axes n m))) (q, x) :=
      smooth_family_tensor hs k (smooth_family_radii hs contDiffAt_const)
    exact (ContDiffAt.sum fun m _ => (hY m).inner ℝ contDiffAt_const).div_const _

end Newton

/-- The homogeneous extension of the area density depends smoothly on
the parameters and the spatial variable. -/
theorem smooth_density (k : ℕ)
    (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ f.uncurry (q, u.val)) (u : Directions n) :
    ContDiffAt ℝ ∞ (fun p : D × Ambient n =>
      rawExtend (Newton.density k (f p.1)) p.2) (q, u.val) := by
  simpa only [Newton.ambientDensity_dir] using
    rawExtend_smooth (f := fun a => Newton.ambientDensity k (f a))
      (u := u) (Newton.smooth_ambientDensity k (hs u))

/-- Smoothness of the homogeneous extension of the local speed factor
in (1.4) for a jointly smooth family of supports. -/
theorem smooth_density_root
    (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ f.uncurry (q, u.val))
    (hp : ∀ u, 0 < Newton.density k (f q) u) (u : Directions n) :
    ContDiffAt ℝ ∞ (fun p : D × Ambient n =>
      rawExtend (fun w : Directions n =>
        Newton.density k (f p.1) w ^ (-(1 : ℝ) / k)) p.2) (q, u.val) := by
  have hn : Newton.ambientDensity k (f q) u.val ≠ 0 := by
    rw [Newton.ambientDensity_dir]
    exact (hp u).ne'
  simpa only [Newton.ambientDensity_dir] using
    rawExtend_smooth (f := fun a w => Newton.ambientDensity k (f a) w ^ (-(1 : ℝ) / k))
      (u := u) ((Newton.smooth_ambientDensity k (hs u)).rpow_const_of_ne hn)

end ChristoffelMinkowski.Spherical
