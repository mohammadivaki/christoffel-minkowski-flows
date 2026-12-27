module

public import ChristoffelMinkowski.CabreParameters

/-!
# Improvement of a weighted oscillation bound

At small radii we apply the decay inequality with a larger concentric
ball. Near the largest available radius the bound on the second
derivatives suffices.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

namespace Parameters

variable (P : Parameters n l L β) {a : E n} {B : ℝ}

def source (K : ℝ) := (4*P.σ)^2 * (2*K/P.θ^2) + K

theorem source_nonneg (hK : 0 ≤ K) : 0 ≤ P.source K := by
  unfold source
  positivity

theorem source_eq (K : ℝ) (hr : 0 < r) :
    (4*P.σ*r)^2 * (2*K*r^β/(P.θ*r)^2) + K*r^β = P.source K * r^β := by
  have ht := P.step.1
  unfold source
  field_simp

theorem scaled_decay (hR : R ≤ 1) (hρ : R ≤ P.ρ)
    (hw : Supported (closedBall a R) l L K β w) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hc : P.F.Control w a R P.α D)
    (hx : x ∈ ball a R) (hr : 0 < r) (hr' : r ≤ margin a R x) :
    P.F.osc w x (P.σ*r) ≤
      (P.q*D + P.source K) * (r / margin a R x)^P.α := by
  have h₀ := (margin_le a R x).trans hR
  have h₁ := margin_pos hx
  have h₂ : r^β ≤ (r/margin a R x)^P.α :=
    (Real.rpow_le_rpow_of_exponent_ge hr (hr'.trans h₀) P.order).trans
      (Real.rpow_le_rpow hr.le (le_div_self hr.le h₁ h₀) P.exponent.1.le)
  obtain ⟨hs,hs',hs''⟩ := P.scale hr
  obtain ⟨ht,ht'⟩ := P.diff_step hr
  have hrρ := hs'.trans (hr'.trans ((margin_le a R x).trans hρ))
  have ha := P.F.approx hw P.exponent.1 hD hc hx hr hr' P.step
  have he := P.F.decay P.dim P.upper P.harnack hs hrρ hs' hs'' (hw.mono (margin_subset hr'))
    hK P.beta_pos ht ht' (by have := P.step.1; positivity) ha
  rw [show 4*P.σ*r/4 = P.σ*r by ring,add_assoc _ ((4*P.σ*r)^2*_),P.source_eq _ hr] at he
  refine he.trans ?_
  have h₃ := mul_le_mul_of_nonneg_left (hc x hx r ⟨hr,hr'⟩)
    (P.F.ratio_mem P.p P.harnack.constant).1.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (P.source_nonneg hK)
  unfold q
  linarith only [h₃,h₄]

def data (B K : ℝ) := (P.F.N:ℝ) * (2 * B) + P.source K

theorem data_nonneg (hB : 0 ≤ B) (hK : 0 ≤ K) : 0 ≤ P.data B K :=
  add_nonneg (by positivity) (P.source_nonneg hK)

def improve (B K D : ℝ) := (P.q*D + P.data B K) / P.σ^P.α

theorem improve_nonneg (hB : 0 ≤ B) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    0 ≤ P.improve B K D :=
  div_nonneg (add_nonneg (mul_nonneg P.q_pos.le hD) (P.data_nonneg hB hK))
    (Real.rpow_nonneg P.shrink.1.le _)

theorem improvement (hR : R ≤ 1) (hρ : R ≤ P.ρ)
    (hw : Supported (closedBall a R) l L K β w) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hb : Bounded (closedBall a R) B w)
    (hD : 0 ≤ D) (hc : P.F.Control w a R P.α D) :
    P.F.Control w a R P.α (P.improve B K D) := by
  intro x hx r hr
  have hd := margin_pos hx
  have hs := P.shrink.1
  have hp := Real.rpow_pos_of_pos hs P.α
  have hq := mul_nonneg P.q_pos.le hD
  rcases le_total r (P.σ * margin a R x) with h | h
  · have h₁ := div_pos hr.1 hs
    have h₂ := (div_le_iff₀ hs).mpr (h.trans_eq (mul_comm _ _))
    have he := P.scaled_decay hR hρ hw hK hD hc hx h₁ h₂
    rw [mul_div_cancel₀ _ hs.ne',show r / P.σ / margin a R x =
      (r / margin a R x) / P.σ by ring,Real.div_rpow (by have := hr.1; positivity) hs.le,
      ← mul_div_assoc] at he
    rw [improve,div_mul_eq_mul_div]
    refine he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_right ?_ _) (Real.rpow_nonneg (div_nonneg hr.1.le hd.le) _)) hp.le)
    exact le_add_of_nonneg_left (by positivity)
  · have h₁ := Real.rpow_le_rpow hs.le ((le_div_iff₀ hd).mpr h) P.exponent.1.le
    have h₂ : (P.F.N:ℝ) * (2 * B) ≤ P.q*D + P.data B K :=
      (le_add_of_nonneg_right (P.source_nonneg hK)).trans (le_add_of_nonneg_left hq)
    exact (P.F.crude hw hb hr.1 hr.2).trans (h₂.trans ((div_mul_cancel₀ _ hp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left h₁ (P.improve_nonneg hB hK hD))))

end Parameters

end ChristoffelMinkowski.Cabre
