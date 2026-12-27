module

public import ChristoffelMinkowski.SmoothSymbolFrame

/-!
# Extension of the radial equation to the annulus

At x ≠ 0, the first derivative of the radial extension at x/‖x‖
is ‖x‖ times its first derivative at x. The second derivative
scales by ‖x‖². The additional radial derivative vanishes on the
degree zero extension and restores ellipticity in the radial direction.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.SmoothSymbol

open Spherical Pinching TauCeti.PDE SpatialSchauder BellmanChart
open PaperLib.Analysis.PDE.EvansKrylov

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {P : Continuation.Bounds} {q : Jets (n+1)} {a b : Fin n → Ambient n} {N : Ambient n}

def valid (q : Jets (n+1)) := q.1 ≠ 0 ∧ 0 < q.2.2.1

theorem valid_open (n : ℕ) : IsOpen {q : Jets (n+1) | valid q} :=
  (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd.snd.fst)

def ray (q : Jets (n+1)) : Ambient n := unit q.1

def data (q : Jets (n+1)) : FirstJet n :=
  (ray q,q.2.2.1,‖q.1‖ • (toDual ℝ (Ambient n)) q.2.2.2.1)

def normal (q : Jets (n+1)) := Shape.normal (data q)

def theta (q : Jets (n+1)) := ⟪ray q,normal q⟫

def scale (q : Jets (n+1)) := theta q * ‖q.1‖^2 / q.2.2.1^2

def metric (n : ℕ) : Form n :=
  (toDual ℝ (Ambient n)).toContinuousLinearEquiv.toContinuousLinearMap

def form (q : Jets (n+1)) : Form n :=
  let X := ray q
  let L := (toDual ℝ (Ambient n)) X
  (theta q / q.2.2.1) • (metric n - L.smulRight L) - scale q • sym n q.2.2.2.2

theorem form_apply (q : Jets (n+1)) (v w : Ambient n) :
    form q v w =
      theta q / q.2.2.1 * (⟪v,w⟫ - ⟪ray q,v⟫ * ⟪ray q,w⟫) -
        scale q * sym n q.2.2.2.2 v w := rfl

def frame (N : Ambient n) : Fin n → Ambient n :=
  (exists_basis n).choose (directionOf N)

theorem frame_spec (hN : ‖N‖ = 1) : Newton.Frame N (frame N) := by
  let u : Directions n := ⟨N,by simpa using hN⟩
  have he : directionOf N = u := direction_unit u
  rw [frame,he]
  exact (exists_basis n).choose_spec u

def curvature (k : ℕ) (q : Jets (n+1)) :=
  matrixSpeed k (components (form q) (frame (normal q)))

def forcing (k : ℕ) (φ : Ambient n → ℝ) (q : Jets (n+1)) :=
  q.2.1 * φ (normal q) ^ (-(1 : ℝ) / k)

def radial (q : Jets (n+1)) := sym n q.2.2.2.2 (ray q) (ray q)

def op (k : ℕ) (φ : Ambient n → ℝ) (q : Jets (n+1)) :=
  (forcing k φ q - curvature k q + radial q) / theta q

theorem valid.ray_mem (hq : valid q) : ray q ∈ sphere (0 : Ambient n) 1 :=
  unit_mem hq.1

theorem valid.normal_mem (hq : valid q) : normal q ∈ sphere (0 : Ambient n) 1 :=
  unit_mem (normalVector_ne (j := data q) hq.ray_mem hq.2)

theorem valid.ray_norm (hq : valid q) : ‖ray q‖ = 1 := by simpa using hq.ray_mem

theorem valid.normal_norm (hq : valid q) : ‖normal q‖ = 1 := by simpa using hq.normal_mem

theorem valid.theta_pos (hq : valid q) : 0 < theta q :=
  jet_angle (j := data q) hq.ray_mem hq.2

theorem valid.theta_le (hq : valid q) : theta q ≤ 1 :=
  (real_inner_le_norm (ray q) (normal q)).trans_eq (by rw [hq.ray_norm,hq.normal_norm,mul_one])

theorem curvature_in_frame (hq : valid q) (ha : Newton.Frame (normal q) a) (k : ℕ) :
    curvature k q = matrixSpeed k (components (form q) a) :=
  speed_eq (frame_spec hq.normal_norm) ha _ _

theorem valid.ray_smooth (hq : valid q) : ContDiffAt ℝ ∞ ray q :=
  (unit_smooth hq.1).comp (f := Prod.fst) q contDiffAt_fst

theorem valid.data_smooth (hq : valid q) : ContDiffAt ℝ ∞ data q := by
  refine hq.ray_smooth.prodMk (contDiffAt_snd.snd.fst.prodMk ?_)
  exact (contDiffAt_fst.norm ℝ hq.1).smul
    ((toDual ℝ (Ambient n)).contDiff.contDiffAt.comp q contDiffAt_snd.snd.snd.fst)

theorem valid.normal_smooth (hq : valid q) : ContDiffAt ℝ ∞ normal q :=
  (Shape.normal_smooth (j := data q) hq.ray_mem hq.2).comp (f := data) q hq.data_smooth

theorem valid.theta_smooth (hq : valid q) : ContDiffAt ℝ ∞ theta q :=
  hq.ray_smooth.inner ℝ hq.normal_smooth

theorem valid.scale_smooth (hq : valid q) : ContDiffAt ℝ ∞ scale q :=
  (hq.theta_smooth.mul ((contDiffAt_fst.norm ℝ hq.1).pow 2)).div
    (contDiffAt_snd.snd.fst.pow 2) (pow_ne_zero _ hq.2.ne')

theorem hessian_smooth :
    ContDiffAt ℝ ∞ (fun v : Jets (n+1) => sym n v.2.2.2.2) q :=
  contDiffAt_const.clm_apply contDiffAt_snd.snd.snd.snd

theorem valid.form_smooth (hq : valid q) : ContDiffAt ℝ ∞ form q := by
  have : IsBoundedSMul ℝ (Form n) := IsBoundedSMul.of_norm_smul_le fun (r : ℝ) (x : Form n) =>
    NormedSpace.norm_smul_le r x
  have hL : ContDiffAt ℝ ∞ (fun p => toDual ℝ (Ambient n) (ray p)) q :=
    (toDual ℝ (Ambient n)).contDiff.contDiffAt.comp q hq.ray_smooth
  exact ((hq.theta_smooth.div contDiffAt_snd.snd.fst hq.2.ne').smul
    ((contDiffAt_const (c := metric n)).sub (hL.smulRight hL))).sub (hq.scale_smooth.smul hessian_smooth)

theorem valid.radial_smooth (hq : valid q) : ContDiffAt ℝ ∞ radial q :=
  (hessian_smooth.clm_apply hq.ray_smooth).clm_apply hq.ray_smooth

theorem valid.forcing_smooth (hq : valid q) (hd : WeakLimit.StrictData (area n) k φ) :
    ContDiffAt ℝ ∞ (forcing k φ) q := by
  let v : Directions n := ⟨_,hq.normal_mem⟩
  exact contDiffAt_snd.fst.mul
    (((hd.smooth v).comp (f := normal) q hq.normal_smooth).rpow_const_of_ne (hd.positive v).ne')

end ChristoffelMinkowski.Continuation.Radial.SmoothSymbol
