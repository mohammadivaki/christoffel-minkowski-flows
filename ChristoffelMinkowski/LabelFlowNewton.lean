module

public import ChristoffelMinkowski.LabelFlowInitial
public import ChristoffelMinkowski.FamilyDensity
public import ChristoffelMinkowski.Angular

/-!
# Uniform derivatives of the initial speed

The Newton recursion is polynomial in the second derivatives, first
derivatives and values of the initial support function. We estimate the
recursion without differentiating the individual principal radii.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}
open Spherical.Newton

def annulus (n : ℕ) := {x : Ambient n | ‖x‖ ∈ Icc (1/2:ℝ) 2}

theorem compact_annulus (n : ℕ) : IsCompact (annulus n) := by
  have he : annulus n = closedBall (0 : Ambient n) 2 ∩ {x | 1/2 ≤ ‖x‖} := by
    ext x
    simp [annulus,and_comm]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem mem_annulus (u : Directions n) : u.val ∈ annulus n := by
  norm_num [annulus]

theorem annulus_ne {x : Ambient n} (hx : x ∈ annulus n) : x ≠ 0 :=
  norm_ne_zero_iff.mp (((show (0:ℝ) < 1 / 2 by norm_num).trans_le hx.1).ne')

variable {ι : Type*} {m : ℕ} {S : ι → Ambient n → ℝ} {V : ι → Ambient n → Ambient n}

theorem unit_bound (n m : ℕ) : JetBound (annulus n) (fun _ : ι => unit) m :=
  JetBound.fixed (compact_annulus n) Subset.rfl (fun _ h => unit_smooth (annulus_ne h))

theorem fixed_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ambient n → F} (h : ContDiff ℝ ∞ f) :
    JetBound (annulus n) (fun _ : ι => f) m :=
  JetBound.fixed (compact_annulus n) Subset.rfl (fun _ _ => h.contDiffAt)

theorem project_bound (hv : JetBound (annulus n) V m) :
    JetBound (annulus n) (fun i x => Newton.project x (V i x)) m := by
  have hx : JetBound (annulus n) (fun _ : ι => id) m := fixed_bound contDiff_id
  exact (hx.pair hv).smooth_comp
    (show ContDiff ℝ ∞ (fun p : Ambient n × Ambient n => Newton.project p.1 p.2) from
      contDiff_snd.sub ((contDiff_fst.inner ℝ contDiff_snd).smul contDiff_fst))

theorem radii_bound (hs : JetBound (annulus n) S (m+2)) (hv : JetBound (annulus n) V m) :
    JetBound (annulus n) (fun i x => ambientR (S i) x (V i x)) m := by
  have hx : JetBound (annulus n) (fun _ : ι => id) m := fixed_bound contDiff_id
  have hp := project_bound hv
  have hD := ((hs.derivative.mono (Nat.le_succ m)).pair hx).smooth_comp
    (show ContDiff ℝ ∞ (fun p : (Ambient n →L[ℝ] ℝ) × Ambient n => p.1 p.2) from
      contDiff_fst.clm_apply contDiff_snd)
  have he := (hs.derivative.derivative.pair hp).smooth_comp
    (show ContDiff ℝ ∞ (fun p : (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) × Ambient n =>
      p.1 p.2) from contDiff_fst.clm_apply contDiff_snd)
  have hR : ContDiff ℝ ∞ (Newton.raise (n := n)) :=
    ContDiff.sum fun _ _ => (contDiff_id.clm_apply contDiff_const).smul contDiff_const
  have h₀ := ((hs.mono (show m ≤ m+2 by omega)).pair hD).smooth_comp
    (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 - p.2) from contDiff_fst.sub contDiff_snd)
  exact project_bound ((he.smooth_comp hR).add ((h₀.pair hp).smooth_comp
    (show ContDiff ℝ ∞ (fun p : ℝ × Ambient n => p.1 • p.2) from
      contDiff_fst.smul contDiff_snd)))

theorem scalar_bound (k : ℕ) {Y : ι → Ambient n → Ambient n → Ambient n}
    (hy : ∀ j, JetBound (annulus n) (fun i x => Y i x (axes n j)) m) :
    JetBound (annulus n) (fun i x => ambientScalar k (Y i x)) m := by
  have hh (j) := (hy j).smooth_comp
    (show ContDiff ℝ ∞ (fun w : Ambient n => ⟪w,axes n j⟫) from
      contDiff_id.inner ℝ contDiff_const)
  have he (J : Finset (Fin (n+1))) : JetBound (annulus n)
      (fun i x => ∑ j ∈ J, ⟪Y i x (axes n j),axes n j⟫) m := by
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact fixed_bound contDiff_const
    | @insert j J hJ ih =>
      simp only [Finset.sum_insert hJ]
      exact (hh j).add ih
  exact (he Finset.univ).smooth_comp
    (show ContDiff ℝ ∞ (fun p : ℝ => p / ((k:ℝ)+1)) from contDiff_id.div_const _)

theorem tensor_bound (hs : JetBound (annulus n) S (m+2)) (k : ℕ)
    (hv : JetBound (annulus n) V m) :
    JetBound (annulus n) (fun i x => ambientTensor (S i) k x (V i x)) m := by
  induction k generalizing V with
  | zero => exact project_bound hv
  | succ k ih =>
    let Y := fun i x w => ambientTensor (S i) k x (ambientR (S i) x w)
    have hY := scalar_bound (Y := Y) k (fun j => ih (radii_bound hs
      (fixed_bound (contDiff_const (c := axes n j)))))
    have hp := (hY.pair (project_bound hv)).smooth_comp
      (show ContDiff ℝ ∞ (fun p : ℝ × Ambient n => p.1 • p.2) from
        contDiff_fst.smul contDiff_snd)
    exact (hp.pair (ih (radii_bound hs hv))).smooth_comp
      (show ContDiff ℝ ∞ (fun p : Ambient n × Ambient n => p.1 - p.2) from
        contDiff_fst.sub contDiff_snd)

theorem density_bound (hs : JetBound (annulus n) S (m+2)) (k : ℕ) :
    JetBound (annulus n) (fun i => ambientDensity k (S i)) m := by
  cases k with
  | zero => exact fixed_bound contDiff_const
  | succ k =>
    let Y := fun i x w => ambientTensor (S i) k x (ambientR (S i) x w)
    exact scalar_bound (Y := Y) k (fun j => tensor_bound hs k (radii_bound hs
      (fixed_bound (contDiff_const (c := axes n j)))))

/-- The local part of the outward normal velocity, extended radially. -/
def initialSpeed (k : ℕ) (s : Ambient n → ℝ) (x : Ambient n) :=
  -(ambientDensity k s (unit x) ^ (-(1:ℝ) / k))

theorem initialSpeed_apply (k : ℕ) (s : Ambient n → ℝ) (u : Directions n) :
    initialSpeed k s u.val = -(Newton.density k s u ^ (-(1:ℝ) / k)) := by
  rw [initialSpeed, show unit u.val = u.val from by simp [unit], ambientDensity_dir]

theorem speed_bound (hs : JetBound (annulus n) S (m+2)) (hkn : k ≤ n)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hp : ∀ κ ∈ K, ∀ j, 0 < κ j)
    (hd : ∀ i u, ∃ κ ∈ K, Newton.density k (S i) u = pk k (fun j => (κ j)⁻¹)) :
    JetBound (annulus n) (fun i => initialSpeed k (S i)) m := by
  let d := fun κ : Fin n → ℝ => pk k (fun j => (κ j)⁻¹)
  have hc : ContinuousOn d K := by
    refine continuousOn_iff_continuous_domRestrict.mpr ((continuous_pk k).comp ?_)
    exact continuous_pi fun j => ((continuous_apply j).comp continuous_subtypeVal).inv₀
      (fun κ => (hp _ κ.prop j).ne')
  have hj := (density_bound hs k).comp (unit_bound n m)
    (fun _ _ hx => mem_annulus ⟨_,unit_mem (annulus_ne hx)⟩)
  apply hj.compact_comp (w := fun r => -(r ^ (-(1:ℝ) / k))) (hK.image_of_continuousOn hc)
  · intro i x hx
    let u : Directions n := ⟨unit x,unit_mem (annulus_ne hx)⟩
    obtain ⟨κ,hκ,he⟩ := hd i u
    exact ⟨κ,hκ,he.symm.trans (ambientDensity_dir k (S i) u).symm⟩
  · rintro _ ⟨κ,hκ,rfl⟩
    have hpos : 0 < d κ := pk_pos hkn (fun j => inv_pos.mpr (hp κ hκ j))
    exact (contDiffAt_id.rpow_const_of_ne hpos.ne').neg

end ChristoffelMinkowski.LabelFlow
