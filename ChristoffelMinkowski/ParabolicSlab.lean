module

public import ChristoffelMinkowski.ParabolicInterior

/-!
# Earlier and later cylinders for Lemma 6.4

We use a small Euclidean ball inside the bottom cube. Its radius and
the waiting time are independent of the center and the starting time.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B D t s p C R r : ℝ} {w : E m → ℝ → ℝ}
    {x : E m}

def length (m : ℕ) (L r : ℝ) := parabolicTimeScale m L * r ^ 2

def bottom (L : ℝ) (x : E m) (t r : ℝ) := parabolicBottomCylinder m L x t r

theorem length_pos (hm : 0 < m) (hL : 0 < L) (hr : 0 < r) : 0 < length m L r :=
  mul_pos (parabolicTimeScale_pos hm hL) (sq_pos_of_pos hr)

theorem bottom_measurable (L : ℝ) (x : E m) (t : ℝ) (hr : 0 < r) :
    MeasurableSet (bottom L x t r) := measurableSet_parabolicBottomCylinder m L x hr

theorem bottom_volume (hm : 0 < m) (hL : 0 < L) (x : E m) (t : ℝ) (hr : 0 < r) :
    volume.real (bottom L x t r) = r ^ (m+2) * parabolicTimeScale m L := by
  rw [Measure.real,bottom,volume_parabolicBottomCylinder m L x hr,ENNReal.toReal_ofReal
    (mul_nonneg (pow_nonneg hr.le _) (parabolicTimeScale_pos hm hL).le)]

theorem bottom_time {z : E m × ℝ} (hz : z ∈ bottom L x t r) (hr : 0 < r) :
    z.2 ∈ Ico (t-8*length m L r) (t-7*length m L r) := by
  rw [bottom,parabolicBottomCylinder_eq] at hz
  obtain ⟨p,hp,rfl⟩ := hz
  have ht := hp.2
  rw [parabolicRescale_eq]
  dsimp only [mem_Ico,length]
  constructor
  · linarith [mul_nonneg (sq_nonneg r) ht.1]
  · linarith [mul_lt_mul_of_pos_left ht.2 (sq_pos_of_pos hr)]

theorem ball_in_bottom (L : ℝ) (x : E m) (s : ℝ) (hr : 0 < r) :
    closedBall x (r / 4) ×ˢ Ico s (s + length m L r) ⊆
      bottom L x (s + 8 * length m L r) r := by
  rintro ⟨y,t⟩ ⟨hy,ht⟩
  let c := parabolicUnitCenter m
  let v := r⁻¹ • (y-x)
  have hv : ‖v‖ < 1 / 2 := by
    change ‖r⁻¹ • (y-x)‖ < _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_lt_iff₀ hr,
      ← dist_eq_norm]
    linarith [mem_closedBall.mp hy]
  have hc : (c+v).ofLp ∈ dyadicCube (0:ℤ) (0 : Fin m → ℤ) := by
    apply toLp_preimage_ball_subset_dyadicCube
    have hh : dist (c+v) c < 1 / 2 := by rwa [dist_eq_norm,add_sub_cancel_left]
    simpa [mem_ball,c,parabolicUnitCenter_eq] using hh
  have ht' : (t-s)/r^2 ∈ Ico 0 (parabolicTimeScale m L) :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) (sq_nonneg _),
      (div_lt_iff₀ (sq_pos_of_pos hr)).mpr (by unfold length at ht; linarith [ht.2])⟩
  rw [bottom,parabolicBottomCylinder_eq]
  refine ⟨(c+v,(t-s)/r^2),⟨hc,ht'⟩,?_⟩
  rw [parabolicRescale_eq]
  refine Prod.ext ?_ ?_
  · change x - r • c + r • (c + r⁻¹ • (y-x)) = y
    rw [smul_add,smul_inv_smul₀ hr.ne']
    abel
  · dsimp only [length]
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
    ring


def moment (S : Set (E m × ℝ)) (p : ℝ) (w : E m → ℝ → ℝ) :=
  ∫ z in S, (w z.1 z.2) ^ p

theorem bottom_power_nonneg (hm : 0 < m) (hL : 0 < L) (_hp : 0 < p) (hr : 0 < r)
    (h : Super (parabolicCylinder m L x t r) l L B D w) :
    0 ≤ meanPower (bottom L x t r) p w := by
  apply average_nonneg_of_ae
  filter_upwards [ae_restrict_mem (bottom_measurable L x t hr)] with z hz
  exact Real.rpow_nonneg (h.nonneg z (parabolicBottomCylinder_subset hm hL x hr hz)) _

theorem mean_eq (hm : 0 < m) (hL : 0 < L) (x : E m) (t : ℝ) (hr : 0 < r) :
    meanPower (bottom L x t r) p w =
      moment (bottom L x t r) p w / (r ^ (m+2) * parabolicTimeScale m L) := by
  rw [meanPower,setAverage_eq,bottom_volume hm hL x t hr,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem Harnack.moment_le (H : Harnack m l L B p C R) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hrR : r ≤ R)
    (h : Super (parabolicCylinder m L x t r) l L B 0 w)
    {z : E m × ℝ} (hz : z ∈ parabolicTopCylinder m L x t r) :
    moment (bottom L x t r) p w ≤
      (r ^ (m+2) * parabolicTimeScale m L * C ^ p) * (w z.1 z.2) ^ p := by
  have hp := H.exponent.1
  have ht := parabolicTimeScale_pos hm hL
  have hh : meanPower (bottom L x t r) p w ^ p⁻¹ ≤ C * w z.1 z.2 := by
    simpa only [bottom,mul_zero,add_zero] using H.estimate hr hrR le_rfl h z hz
  have ha := bottom_power_nonneg hm hL hp hr h
  have hb := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hh hp.le
  rw [Real.rpow_inv_rpow ha hp.ne',Real.mul_rpow H.constant.le
    (h.nonneg z (parabolicTopCylinder_subset hm hL x hr hz)),mean_eq hm hL x t hr] at hb
  exact ((div_le_iff₀ (by positivity)).mp hb).trans_eq (by ring)

def block (L : ℝ) (x : E m) (s r : ℝ) :=
  closedBall x (r / 4) ×ˢ Ico s (s + length m L r)

theorem Harnack.block_le (H : Harnack m l L B p C R) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hrR : r ≤ R) (s : ℝ)
    (h : Super (parabolicCylinder m L x (s + 8 * length m L r) r) l L B 0 w)
    {y : E m} (hy : y ∈ closedBall x (r / 4))
    (ht : t ∈ Icc (s+4*length m L r) (s+8*length m L r)) :
    moment (block L x s r) p w ≤
      (r ^ (m+2) * parabolicTimeScale m L * C ^ p) * (w y t) ^ p := by
  have hz : (y,t) ∈ parabolicTopCylinder m L x (s+8*length m L r) r := by
    rw [mem_parabolicTopCylinder]
    refine ⟨hy,?_,ht.2⟩
    unfold length at *
    dsimp only
    linarith [ht.1]
  refine le_trans ?_ (H.moment_le hm hL hr hrR h hz)
  have hi := integrableOn_rpow_parabolicBottomCylinder hm hL hr H.exponent.1 h.smooth
  apply setIntegral_mono_set hi _ (Eventually.of_forall (ball_in_bottom L x s hr))
  filter_upwards [ae_restrict_mem (bottom_measurable L x (s+8*length m L r) hr)] with z hz'
  exact Real.rpow_nonneg (h.nonneg z (parabolicBottomCylinder_subset hm hL x hr hz')) _

end ChristoffelMinkowski.Parabolic
