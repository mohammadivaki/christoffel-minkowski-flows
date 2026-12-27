module

public import ChristoffelMinkowski.Speed

/-!
# Andrews' generalized Hölder inequality and (4.3)

We prove the decreasing case of the inequality invoked in Lemma 4.1.
The notation w denotes the density of dθ relative to the original measure.
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski.Andrews

open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [Nonempty X] (ω : Measure X) [IsFiniteMeasure ω]
    [ω.IsOpenPosMeasure]

/-- The weighted integral of a decreasing function times the difference
from the weighted mean is nonpositive. We also prove rigidity. -/
theorem generalized_holder {w z : X → ℝ} {G : ℝ → ℝ} (hw : Positive w)
    (hz : Positive z) (hg : Positive (fun u => G (z u)))
    (hG : StrictAntiOn G (Ioi 0)) :
    let D := (∫ u, w u * G (z u) * z u ∂ω) / (∫ u, w u * G (z u) ∂ω) *
      (∫ u, w u ∂ω) - (∫ u, w u * z u ∂ω)
    D ≤ 0 ∧ (D = 0 ↔ ∃ c : ℝ, ∀ u, z u = c) := by
  let W := ∫ u, w u ∂ω
  let Z := ∫ u, w u * z u ∂ω
  let B := ∫ u, w u * G (z u) ∂ω
  let A := ∫ u, w u * G (z u) * z u ∂ω
  let m := Z / W
  have hw' : 0 < W := hw.integral_pos ω
  have hb : 0 < B := (hw.mul hg).integral_pos ω
  have hm : 0 < m := div_pos ((hw.mul hz).integral_pos ω) hw'
  let d := fun u => w u * ((z u - m) * (G m - G (z u)))
  have hd : Continuous d := hw.cont.mul ((hz.cont.sub continuous_const).mul
    (continuous_const.sub hg.cont))
  have hs (u : X) : 0 ≤ d u ∧ (d u = 0 ↔ z u = m) := by
    unfold d
    rcases lt_trichotomy (z u) m with h | h | h
    · have hpos := mul_pos (hw.pos u) (mul_pos_of_neg_of_neg (sub_neg.mpr h)
        (sub_neg.mpr (hG (hz.pos u) hm h)))
      exact ⟨hpos.le, iff_of_false hpos.ne' h.ne⟩
    · simp [h]
    · have hpos := mul_pos (hw.pos u) (mul_pos (sub_pos.mpr h)
        (sub_pos.mpr (hG hm (hz.pos u) h)))
      exact ⟨hpos.le, iff_of_false hpos.ne' h.ne'⟩
  have hI : (∫ u, d u ∂ω) = m * B - A := by
    have hex : d = fun u => G m * (w u * z u - m * w u) -
        (w u * G (z u) * z u - m * (w u * G (z u))) := by
      funext u
      unfold d
      ring
    have i₁ := integrable_cont ω (hw.mul hz).cont
    have i₂ := (integrable_cont ω hw.cont).const_mul m
    have i₃ := integrable_cont ω ((hw.mul hg).mul hz).cont
    have i₄ := (integrable_cont ω (hw.mul hg).cont).const_mul m
    rw [hex, integral_sub, integral_const_mul,
      integral_sub i₁ i₂, integral_sub i₃ i₄, integral_const_mul, integral_const_mul]
    · change G m * (Z - m * W) - (A - m * B) = _
      rw [show m * W = Z from div_mul_cancel₀ _ hw'.ne', sub_self, mul_zero, zero_sub, neg_sub]
    · exact (i₁.sub i₂).const_mul _
    · exact i₃.sub i₄
  have hnon : 0 ≤ d := fun u => (hs u).1
  have hle : A / B ≤ m :=
    (div_le_iff₀ hb).mpr (sub_nonneg.mp (hI ▸ integral_nonneg hnon))
  change A / B * W - Z ≤ 0 ∧ (A / B * W - Z = 0 ↔ _)
  refine ⟨sub_nonpos.mpr ((le_div_iff₀ hw').mp hle), ?_⟩
  rw [sub_eq_zero, ← eq_div_iff hw'.ne']
  constructor
  · intro h
    have he : (∫ u, d u ∂ω) = 0 := hI.trans (sub_eq_zero.mpr ((div_eq_iff hb.ne').mp h).symm)
    have hzero := (integral_eq_zero_iff_of_nonneg hnon (integrable_cont ω hd)).mp he
    have hz' := (hd.ae_eq_iff_eq ω continuous_zero).mp hzero
    exact ⟨m, fun u => (hs u).2.mp (congrFun hz' u)⟩
  · rintro ⟨c, hc⟩
    have he : A = B * c := by
      unfold A B
      simp_rw [hc, integral_mul_const]
    have he' : Z = W * c := by
      unfold Z W
      simp_rw [hc, integral_mul_const]
    rw [he, he', mul_div_cancel_left₀ _ hb.ne', mul_div_cancel_left₀ _ hw'.ne']

variable {k : ℕ} {p φ : X → ℝ}

/-- The density of dθ in Lemma 4.1. -/
def weight (k : ℕ) (φ : X → ℝ) (u : X) := φ u ^ (((k : ℝ) - 1) / k)

/-- The function ζ in Lemma 4.1. -/
def zeta (k : ℕ) (p φ : X → ℝ) (u : X) :=
  φ u ^ ((1 : ℝ) / k) * p u ^ (-(1 : ℝ) / k)

def G (k : ℕ) (x : ℝ) := x ^ (-(k : ℝ))

theorem G_strictAnti (hk : 0 < k) : StrictAntiOn (G k) (Ioi 0) :=
  fun _ ha _ _ hab => Real.rpow_lt_rpow_of_neg ha hab (neg_neg_of_pos (Nat.cast_pos.mpr hk))

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] [Nonempty X] in
theorem G_zeta (hk : 0 < k) (hp : Positive p) (hφ : Positive φ) (u : X) :
    G k (zeta k p φ u) = p u / φ u := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold G zeta
  rw [Real.mul_rpow (Real.rpow_nonneg (hφ.pos u).le _) (Real.rpow_nonneg (hp.pos u).le _),
    ← Real.rpow_mul (hφ.pos u).le, ← Real.rpow_mul (hp.pos u).le,
    show (1 : ℝ) / k * -(k : ℝ) = -1 by field_simp,
    show -(1 : ℝ) / k * -(k : ℝ) = 1 by field_simp,
    Real.rpow_neg_one, Real.rpow_one, div_eq_mul_inv, mul_comm]

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] [Nonempty X] in
private theorem weight_eq (hk : 0 < k) (hp : Positive p) (u : X) :
    weight k p u = p u ^ (-(1 : ℝ) / k) * p u := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold weight
  rw [show ((k : ℝ) - 1) / k = -(1 : ℝ) / k + 1 by field_simp; ring,
    Real.rpow_add (hp.pos u), Real.rpow_one]

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] [Nonempty X] in
private theorem root_zeta {p : X → ℝ} (hφ : Positive φ) (u : X) :
    φ u ^ (-(1 : ℝ) / k) * zeta k p φ u = p u ^ (-(1 : ℝ) / k) := by
  unfold zeta
  rw [← mul_assoc, ← Real.rpow_add (hφ.pos u), neg_div, neg_add_cancel, Real.rpow_zero, one_mul]

omit [Nonempty X] [ω.IsOpenPosMeasure] in
/-- The two expressions in (4.3), after the substitution from Lemma 4.1. -/
theorem rate_formula (hk : 0 < k) (hp : Positive p) (hφ : Positive φ) :
    let w := weight k φ
    let z := zeta k p φ
    rate ω k p φ =
      (∫ u, w u * G k (z u) * z u ∂ω) / (∫ u, w u * G k (z u) ∂ω) *
        (∫ u, w u ∂ω) - (∫ u, w u * z u ∂ω) := by
  have h₁ (u : X) : weight k φ u * G k (zeta k p φ u) =
      φ u ^ (-(1 : ℝ) / k) * p u := by
    rw [G_zeta hk hp hφ, weight_eq hk hφ]
    have := (hφ.pos u).ne'
    field_simp
  have h₂ (u : X) : φ u ^ (-(1 : ℝ) / k) * p u * zeta k p φ u =
      p u ^ (((k : ℝ) - 1) / k) := by
    rw [mul_right_comm, root_zeta (p := p) hφ]
    exact (weight_eq hk hp u).symm
  have h₃ (u : X) : weight k φ u * zeta k p φ u = p u ^ (-(1 : ℝ) / k) * φ u := by
    rw [weight_eq hk hφ, mul_right_comm, root_zeta (p := p) hφ]
  dsimp only
  simp_rw [h₁, h₂, h₃, weight_eq hk hφ]
  unfold rate pairing speed
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub, integral_const_mul]
  · rfl
  · exact (integrable_cont ω ((hφ.power _).mul hφ).cont).const_mul _
  · exact integrable_cont ω ((hp.power _).mul hφ).cont

/-- Lemma 4.1, second part. Apply generalized Hölder to ζ and G(ζ) with
the density of dθ. Strict decrease of G transfers the equality condition. -/
theorem rate_and_equality (hk : 0 < k) (hp : Positive p) (hφ : Positive φ) :
    rate ω k p φ ≤ 0 ∧
    (rate ω k p φ = 0 ↔ ∃ γ : ℝ, 0 < γ ∧ ∀ u, p u = γ * φ u) := by
  have hw : Positive (weight k φ) := hφ.power _
  have hz : Positive (zeta k p φ) := (hφ.power _).mul (hp.power _)
  have hg : Positive (fun u => G k (zeta k p φ u)) := hz.power _
  have h := generalized_holder ω hw hz hg (G_strictAnti hk)
  rw [rate_formula ω hk hp hφ]
  refine ⟨h.1, h.2.trans ?_⟩
  let v := Classical.arbitrary X
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨G k c, hc v ▸ hg.pos v, fun u => ?_⟩
    rw [← hc u, G_zeta hk hp hφ, div_mul_cancel₀ _ (hφ.pos u).ne']
  · rintro ⟨γ, _, he⟩
    refine ⟨zeta k p φ v, fun u => (G_strictAnti hk).injOn (hz.pos u) (hz.pos v) ?_⟩
    rw [G_zeta hk hp hφ, G_zeta hk hp hφ, he u, he v,
      mul_div_cancel_right₀ _ (hφ.pos u).ne', mul_div_cancel_right₀ _ (hφ.pos v).ne']

end ChristoffelMinkowski.Andrews
