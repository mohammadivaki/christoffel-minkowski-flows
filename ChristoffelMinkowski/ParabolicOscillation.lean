module

public import ChristoffelMinkowski.ParabolicHarnack

/-!
# Oscillation of the speed on nested backward cylinders

Apply the local weak Harnack inequality to the distance from the lower
and the upper bounds on the larger cylinder. The sum of the two functions
is constant. On the lower averaging cylinder at least one of the two
power means controls this constant.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {S : Set (E m × ℝ)} {l L U B D t p C R r : ℝ} {w : E m → ℝ → ℝ}
    {x : E m}

theorem power_sum (hp : 0 < p) {a b d u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a + b = d) (h : a ^ p + b ^ p ≤ u + v) :
    d ≤ 2 * 2 ^ p⁻¹ * max (u ^ p⁻¹) (v ^ p⁻¹) := by
  have hn := add_nonneg ha hb
  have h₁ : ((a + b) / 2) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hl | hl
    · exact (Real.rpow_le_rpow (by positivity) (show (a+b)/2 ≤ b by linarith) hp.le).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ha _))
    · exact (Real.rpow_le_rpow (by positivity) (show (a+b)/2 ≤ a by linarith) hp.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hb _))
  have h₂ : ((a+b)/2) ^ p ≤ 2 * max u v := (h₁.trans h).trans (by
    linarith [le_max_left u v,le_max_right u v])
  have hm : 0 ≤ max u v := by
    linarith [Real.rpow_nonneg (show 0 ≤ (a+b)/2 by positivity) p]
  have h₃ := Real.rpow_le_rpow (by positivity) h₂ (inv_pos.mpr hp).le
  rw [Real.rpow_rpow_inv (by positivity) hp.ne',Real.mul_rpow (by norm_num) hm] at h₃
  have h₄ : (max u v) ^ p⁻¹ ≤ max (u ^ p⁻¹) (v ^ p⁻¹) := by
    rcases le_total u v with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  rw [← hd]
  linarith [h₃.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))]

theorem mean_sum (hm : 0 < m) (hL : 0 < L) (hp : 0 < p) (hr : 0 < r)
    {u v : E m → ℝ → ℝ} {d : ℝ}
    (hu : Super (parabolicCylinder m L x t r) l L B D u)
    (hv : Super (parabolicCylinder m L x t r) l L B D v)
    (he : ∀ z ∈ parabolicCylinder m L x t r, u z.1 z.2 + v z.1 z.2 = d) :
    d ≤ 2 * 2 ^ p⁻¹ * max
      (meanPower (parabolicBottomCylinder m L x t r) p u ^ p⁻¹)
      (meanPower (parabolicBottomCylinder m L x t r) p v ^ p⁻¹) := by
  have h₁ := integrableOn_rpow_parabolicBottomCylinder hm hL hr hp hu.smooth
  have h₂ := integrableOn_rpow_parabolicBottomCylinder hm hL hr hp hv.smooth
  have hv₀ : volume (parabolicBottomCylinder m L x t r) ≠ 0 := by
    rw [volume_parabolicBottomCylinder m L x hr]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr _) (parabolicTimeScale_pos hm hL))).ne'
  have hv₁ : volume (parabolicBottomCylinder m L x t r) ≠ ⊤ := by
    rw [volume_parabolicBottomCylinder m L x hr]
    exact ENNReal.ofReal_ne_top
  obtain ⟨z,hz,hz'⟩ := exists_le_setAverage hv₀ hv₁ (h₁.add h₂)
  rw [setAverage_add h₁ h₂] at hz'
  have hz'' := parabolicBottomCylinder_subset hm hL x hr hz
  exact power_sum hp (hu.nonneg z hz'') (hv.nonneg z hz'') (he z hz'') hz'

def factor (p C : ℝ) := max 2 (2 * 2 ^ p⁻¹ * C)
def contraction (p C : ℝ) := 1 - (factor p C)⁻¹

theorem contraction_mem (p C : ℝ) : contraction p C ∈ Ioo (0:ℝ) 1 := by
  have hk : 1 < factor p C := one_lt_two.trans_le (le_max_left _ _)
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hk),
    sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans hk))⟩

theorem contract_pair {a b d E : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hE : 0 ≤ E) (h : d ≤ 2 * 2 ^ p⁻¹ * max (C * (a + E)) (C * (b + E))) :
    d - a - b ≤ contraction p C * d + E := by
  have h₁ : max (C * (a + E)) (C * (b + E)) ≤ C * (a + b + E) :=
    max_le (mul_le_mul_of_nonneg_left (by linarith) hC.le)
      (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  have h₂ : d ≤ factor p C * (a + b + E) := by
    apply h.trans
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hk : 0 < factor p C := zero_lt_two.trans_le (le_max_left _ _)
  have h₃ := (inv_mul_le_iff₀ hk).mpr h₂
  unfold contraction
  linarith only [h₃]


theorem center_mem (hm : 0 < m) (hL : 0 < L) (x : E m) (t : ℝ) (hr : 0 < r) :
    (x,t) ∈ parabolicCylinder m L x t r := by
  have ht := parabolicTimeScale_pos hm hL
  rw [mem_parabolicCylinder]
  exact ⟨mem_closedBall_self (by positivity),sub_le_self _ (by positivity),le_rfl⟩

theorem Equation.upper (h : Equation S l L B D U w) : BddAbove (w.uncurry '' S) := by
  refine ⟨U,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (le_abs_self _).trans (h.bounded z hz)

theorem Equation.lower (h : Equation S l L B D U w) : BddBelow (w.uncurry '' S) := by
  refine ⟨-U,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (abs_le.mp (h.bounded z hz)).1

theorem Equation.osc (h : Equation S l L B D U w) (hs : S.Nonempty) :
    parabolicOscillation w.uncurry S ≤ 2 * U := by
  refine parabolicOscillation_le_of_forall_abs_sub_le hs fun z hz y hy => ?_
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.bounded z hz) (h.bounded y hy))

theorem Harnack.decay (H : Harnack m l L B p C R) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hrR : r ≤ R) (hD : 0 ≤ D)
    (h : Equation (parabolicCylinder m L x t r) l L B D U w) :
    parabolicOscillation w.uncurry
      (parabolicCylinder m L x t (parabolicShrinkFactor m * r)) ≤
      contraction p C * parabolicOscillation w.uncurry (parabolicCylinder m L x t r) +
        r ^ 2 * D := by
  let Q := parabolicCylinder m L x t r
  let d := parabolicOscillation w.uncurry Q
  let a := sInf (w.uncurry '' Q)
  let b := sSup (w.uncurry '' Q)
  let u := fun y s => w y s - a
  let v := fun y s => b - w y s
  have hu : Super Q l L B D u := h.above fun z hz => csInf_le h.lower (mem_image_of_mem _ hz)
  have hv : Super Q l L B D v := h.below fun z hz => le_csSup h.upper (mem_image_of_mem _ hz)
  have hh := mean_sum hm hL H.exponent.1 hr hu hv (d := d)
    (fun z _ => by unfold d; rw [parabolicOscillation_def]; change w z.1 z.2 - a + (b - w z.1 z.2) = b - a; ring)
  have hs := parabolicCylinder_shrink_subset_top hm hL x (t_c := t) hr
  have hs' := parabolicTopCylinder_subset hm hL x (t_c := t) hr
  have he (y) (hy : y ∈ parabolicTopCylinder m L x t r) (z)
      (hz : z ∈ parabolicTopCylinder m L x t r) :
      w.uncurry y - w.uncurry z ≤ contraction p C * d + r ^ 2 * D := by
    have hu' := H.estimate hr hrR hD hu z hz
    have hv' := H.estimate hr hrR hD hv y hy
    have h₀ := contract_pair H.constant (hu.nonneg z (hs' hz)) (hv.nonneg y (hs' hy))
      (show 0 ≤ r ^ 2 * D by positivity)
      (hh.trans (mul_le_mul_of_nonneg_left (max_le_max hu' hv') (by positivity)))
    have hd : d = b - a := parabolicOscillation_def _ _
    dsimp only [u,v] at h₀
    change w y.1 y.2 - w z.1 z.2 ≤ _
    linarith only [h₀,hd]
  apply parabolicOscillation_le_of_forall_abs_sub_le
    ⟨(x,t),center_mem hm hL x t (mul_pos (parabolicShrinkFactor_pos hm) hr)⟩
  intro y hy z hz
  exact abs_sub_le_iff.mpr ⟨he y (hs hy) z (hs hz),he z (hs hz) y (hs hy)⟩

end ChristoffelMinkowski.Parabolic
