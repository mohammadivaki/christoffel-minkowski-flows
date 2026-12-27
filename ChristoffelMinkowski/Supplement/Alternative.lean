module

public import ChristoffelMinkowski.Speed

/-!
# Supplementary pointwise proof of the sign in (4.2)

The proof of Lemma 4.1 in the main development follows the weighted
inequality in Andrews.lean. This separate argument uses the sign of the
normal speed. It is included for comparison and for the round examples.
-/

public section
noncomputable section
namespace ChristoffelMinkowski
open MeasureTheory

variable {X : Type*} [TopologicalSpace X] {k : ℕ} {p φ : X → ℝ}

/-- At each point, the sign of the speed is the sign of μ^k p - φ. -/
theorem sign_of_speed {m a b : ℝ} (hk : 0 < k) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    let v := m * b ^ (-(1 : ℝ) / k) - a ^ (-(1 : ℝ) / k)
    0 ≤ v * (m ^ k * a - b) ∧ (v * (m ^ k * a - b) = 0 ↔ m ^ k * a = b) ∧
      (v = 0 ↔ m ^ k * a = b) := by
  let e : ℝ := -(1 : ℝ) / k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he : e < 0 := div_neg_of_neg_of_pos (by norm_num) hk'
  have ha' : 0 < m ^ k * a := mul_pos (pow_pos hm _) ha
  have hroot : m * (m ^ k * a) ^ e = a ^ e := by
    rw [Real.mul_rpow (pow_pos hm k).le ha.le, ← Real.rpow_natCast_mul hm.le,
      show (k : ℝ) * e = -1 by unfold e; field_simp, Real.rpow_neg_one,
      ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  dsimp only
  rw [← hroot]
  rcases lt_trichotomy (m ^ k * a) b with h | h | h
  · have hv := sub_neg.mpr (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ha' h he) hm)
    have hprod := mul_pos_of_neg_of_neg hv (sub_neg.mpr h)
    exact ⟨hprod.le, iff_of_false hprod.ne' h.ne, iff_of_false hv.ne h.ne⟩
  · simp [h, e]
  · have hv := sub_pos.mpr (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hb h he) hm)
    have hprod := mul_pos hv (sub_pos.mpr h)
    exact ⟨hprod.le, iff_of_false hprod.ne' h.ne', iff_of_false hv.ne' h.ne'⟩

variable [MeasurableSpace X] (ω : Measure X)
variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure ω]

theorem pairing_sub (s v w : X → ℝ) (hs : Continuous s) (hv : Continuous v)
    (hw : Continuous w) (a : ℝ) :
    pairing ω s (fun u => a * v u - w u) = a * pairing ω s v - pairing ω s w := by
  unfold pairing
  simp_rw [mul_sub, mul_left_comm (s _) a]
  rw [integral_sub, integral_const_mul]
  · exact (integrable_cont ω (hs.mul hv)).const_mul a
  · exact integrable_cont ω (hs.mul hw)

variable [Nonempty X] [ω.IsOpenPosMeasure]

/-- Pointwise nonnegativity in the proof of (4.2) and its strict equality case. -/
theorem rate_nonpos_and_eq (hk : 0 < k) (hp : Positive p) (hφ : Positive φ) :
    rate ω k p φ ≤ 0 ∧
    (rate ω k p φ = 0 ↔ ∀ u, multiplier ω k p φ ^ k * p u = φ u) := by
  let m := multiplier ω k p φ
  let v := speed ω k p φ
  let d := fun u => v u * (m ^ k * p u - φ u)
  have hv := speed_continuous ω k hp hφ
  have hd : Continuous d := hv.mul ((continuous_const.mul hp.cont).sub hφ.cont)
  have hs (u : X) := sign_of_speed hk (multiplier_pos ω k hp hφ) (hp.pos u) (hφ.pos u)
  have hn : 0 ≤ d := fun u => (hs u).1
  have hI : (∫ u, d u ∂ω) = -rate ω k p φ := by
    change pairing ω v (fun u => m ^ k * p u - φ u) = _
    rw [pairing_sub ω v p φ hv hp.cont hφ.cont, balance ω hk hp hφ, mul_zero, zero_sub]
    rfl
  constructor
  · exact neg_nonneg.mp (hI ▸ integral_nonneg hn : 0 ≤ -rate ω k p φ)
  · rw [← neg_eq_zero, ← hI, integral_eq_zero_iff_of_nonneg hn (integrable_cont ω hd),
      hd.ae_eq_iff_eq ω continuous_zero, funext_iff]
    exact forall_congr' fun u => (hs u).2.1

theorem rate_eq_iff_stationary (hk : 0 < k) (hp : Positive p) (hφ : Positive φ) :
    rate ω k p φ = 0 ↔ ∀ u, speed ω k p φ u = 0 := by
  rw [(rate_nonpos_and_eq ω hk hp hφ).2]
  exact forall_congr' fun u =>
    (sign_of_speed hk (multiplier_pos ω k hp hφ) (hp.pos u) (hφ.pos u)).2.2.symm

/-- An alternative calculation of the equality case of (4.2). -/
theorem rate_eq_iff_proportional (hk : 0 < k) (hp : Positive p) (hφ : Positive φ) :
    rate ω k p φ = 0 ↔ ∃ γ : ℝ, 0 < γ ∧ ∀ u, p u = γ * φ u := by
  constructor
  · intro h
    have hm := pow_pos (multiplier_pos ω k hp hφ) k
    refine ⟨_, inv_pos.mpr hm, fun u => ?_⟩
    rw [← (rate_nonpos_and_eq ω hk hp hφ).2.mp h u, inv_mul_cancel_left₀ hm.ne']
  · rintro ⟨γ, hγ, he⟩
    have h := balance ω hk hp hφ
    unfold pairing at h
    simp_rw [he, mul_left_comm (speed ω k p φ _) γ] at h
    rw [integral_const_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hγ.ne'

end ChristoffelMinkowski
