module

public import ChristoffelMinkowski.ParabolicSlab
public import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Propagation of the weak Harnack inequality

At each step we move the center by at most r/8 and advance the
initial time by four times the length of the averaging interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B D t s p C R r : ℝ} {w : E m → ℝ → ℝ}
    {x y : E m}

def cell (L : ℝ) (x : E m) (s r : ℝ) :=
  ball x (r / 8) ×ˢ Ico s (s + length m L r)

def cellVolume (m : ℕ) (L r : ℝ) :=
  volume.real (ball (0 : E m) (r/8)) * length m L r

theorem cellVolume_pos (hm : 0 < m) (hL : 0 < L) (hr : 0 < r) :
    0 < cellVolume m L r :=
  mul_pos (measureReal_ball_pos volume _ (by positivity)) (length_pos hm hL hr)

theorem volume_cell (hm : 0 < m) (hL : 0 < L) (x : E m) (s : ℝ) (hr : 0 < r) :
    volume.real (cell L x s r) = cellVolume m L r := by
  rw [cell, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.addHaar_ball_center, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
    Real.volume_real_Ico, add_sub_cancel_left, max_eq_left (length_pos hm hL hr).le]
  rfl

theorem cell_subset (L : ℝ) (x : E m) (s : ℝ) (hr : 0 < r) :
    cell L x s r ⊆ block L x s r :=
  prod_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) Subset.rfl

def cost (m : ℕ) (L r C p : ℝ) := r ^ (m+2) * parabolicTimeScale m L * C ^ p

theorem cost_pos (hm : 0 < m) (hL : 0 < L) (hr : 0 < r) (hC : 0 < C) (p : ℝ) :
    0 < cost m L r C p := by
  have := parabolicTimeScale_pos hm hL
  unfold cost
  positivity

theorem Harnack.cell_le (H : Harnack m l L B p C R) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hrR : r ≤ R) (s : ℝ)
    (h : Super (parabolicCylinder m L x (s + 8 * length m L r) r) l L B 0 w)
    (hy : y ∈ closedBall x (r / 4))
    (ht : t ∈ Icc (s+4*length m L r) (s+8*length m L r)) :
    moment (cell L x s r) p w ≤ cost m L r C p * (w y t) ^ p := by
  refine le_trans ?_ (H.block_le hm hL hr hrR s h hy ht)
  have hi := integrableOn_rpow_parabolicBottomCylinder hm hL hr H.exponent.1 h.smooth
  have hsub := ball_in_bottom L x s hr
  apply setIntegral_mono_set (hi.mono_set hsub) _ (Eventually.of_forall (cell_subset L x s hr))
  filter_upwards [ae_restrict_mem (measurableSet_closedBall.prod measurableSet_Ico)] with z hz
  exact Real.rpow_nonneg (h.nonneg z (parabolicBottomCylinder_subset hm hL x hr (hsub hz))) _

theorem Harnack.step (H : Harnack m l L B p C R) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hrR : r ≤ R) (s : ℝ) (hy : dist y x ≤ r / 8)
    (h : Super (parabolicCylinder m L x (s + 8 * length m L r) r) l L B 0 w)
    (hi : IntegrableOn (fun z : E m × ℝ => w z.1 z.2 ^ p)
      (cell L y (s+4*length m L r) r)) :
    moment (cell L x s r) p w ≤ cost m L r C p / cellVolume m L r *
      moment (cell L y (s+4*length m L r) r) p w := by
  let T := cell L y (s+4*length m L r) r
  have ht : MeasurableSet T := measurableSet_ball.prod measurableSet_Ico
  have htv : volume T ≠ ⊤ := by
    have := (volume_cell hm hL y (s+4*length m L r) hr).symm ▸ cellVolume_pos hm hL hr
    exact (ENNReal.toReal_pos_iff.mp this).2.ne
  have h' : (∫ _ in T, moment (cell L x s r) p w) ≤
      ∫ z in T, cost m L r C p * (w z.1 z.2) ^ p := by
    apply setIntegral_mono_on (integrableOn_const htv) (hi.const_mul _) ht
    intro z hz
    refine H.cell_le hm hL hr hrR s h (mem_closedBall.mpr ?_) ⟨hz.2.1,?_⟩
    · linarith [mem_ball.mp hz.1, dist_triangle z.1 y x]
    · linarith [hz.2.2,length_pos hm hL hr]
  rw [setIntegral_const, smul_eq_mul, integral_const_mul, volume_cell hm hL _ _ hr] at h'
  rw [div_mul_eq_mul_div, le_div_iff₀ (cellVolume_pos hm hL hr), mul_comm]
  exact h'

end ChristoffelMinkowski.Parabolic
