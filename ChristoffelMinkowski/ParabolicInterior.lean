module

public import ChristoffelMinkowski.ParabolicDecay

/-!
# Interior parabolic Hölder estimate for a linear equation

The radius and all bounds are common to the family of cylinders. In
particular, the estimate applies without a bound on any derivative of
the coefficients.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {S : Set (E m × ℝ)} {l L U B D t s p C R r α ρ : ℝ} {w : E m → ℝ → ℝ}
    {x : E m}

def ratio (m : ℕ) (L : ℝ) := max 1 (√(8 * parabolicTimeScale m L))⁻¹

theorem ratio_pos (m : ℕ) (L : ℝ) : 0 < ratio m L :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem dist_zero {z y : E m × ℝ} (hd : parabolicDist z y = 0) : z = y := by
  rw [parabolicDist_def] at hd
  have he := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).mp hd
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp he.1))
    (sub_eq_zero.mp (abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp he.2)))

theorem in_cylinder (hm : 0 < m) (hL : 0 < L)
    {z y : E m × ℝ} (ht : y.2 ≤ z.2)
    (hd : ratio m L * parabolicDist z y ≤ r) :
    y ∈ parabolicCylinder m L z.1 z.2 r := by
  have hh := parabolicTimeScale_pos hm hL
  have hs : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hm)
  have hc : 1 ≤ ratio m L := le_max_left _ _
  have hr := (le_mul_of_one_le_left (parabolicDist_nonneg z y) hc).trans hd
  have hr' := (parabolicDist_nonneg z y).trans hr
  have ht' : √|z.2 - y.2| ≤ √(8 * parabolicTimeScale m L) * r := by
    apply (inv_mul_le_iff₀ (by positivity)).mp
    refine le_trans ?_ hd
    exact mul_le_mul (le_max_right _ _) (by rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)) (Real.sqrt_nonneg _) (ratio_pos _ _).le
  have ht'' := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht' 2
  rw [Real.sq_sqrt (abs_nonneg _),abs_of_nonneg (sub_nonneg.mpr ht),mul_pow,
    Real.sq_sqrt (by positivity)] at ht''
  rw [mem_parabolicCylinder, mem_closedBall,dist_comm,dist_eq_norm]
  exact ⟨le_trans (by rw [parabolicDist_def]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _))
    (hr.trans (le_mul_of_one_le_left hr' (by linarith))),by linarith,ht⟩

def Room (S : Set (E m × ℝ)) (L ρ : ℝ) (z : E m × ℝ) :=
  ∀ r ∈ Ioc (0:ℝ) ρ, parabolicCylinder m L z.1 z.2 r ⊆ S

def Holder (T : Set (E m × ℝ)) (α H : ℝ) (w : E m → ℝ → ℝ) :=
  ∀ z ∈ T, ∀ y ∈ T, |w z.1 z.2 - w y.1 y.2| ≤ H * parabolicDist z y ^ α

theorem Harnack.interior (H : Harnack m l L B p C R) (hm : 0 < m) (hL : 0 < L)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hρ : 0 < ρ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hgap : contraction p C < parabolicShrinkFactor m ^ α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {S T : Set (E m × ℝ)} {w : E m → ℝ → ℝ},
      Equation S l L B D U w → T ⊆ S → (∀ z ∈ T, Room S L ρ z) → Holder T α K w := by
  let R₀ := min 1 (min ρ R)
  have hR : R₀ ∈ Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one (lt_min hρ H.radius),min_le_left _ _⟩
  have h₁ : R₀ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : R₀ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  have hθ : parabolicShrinkFactor m ∈ Ioo (0:ℝ) 1 :=
    ⟨parabolicShrinkFactor_pos hm,parabolicShrinkFactor_lt_one hm⟩
  obtain ⟨K,hK,hi⟩ := iterate_decay hθ (contraction_mem p C).1 hα hgap hR hD
    (show 0 ≤ 2 * U by positivity)
  have hR' := hR.1
  let K' := max K (2 * U / R₀ ^ α)
  have hK' : 0 ≤ K' := hK.trans (le_max_left _ _)
  have hc := ratio_pos m L
  refine ⟨K' * ratio m L ^ α,by positivity,?_⟩
  intro S T w he ht hroom
  have ho (z) (hz : z ∈ T) (y) (hy : y ∈ T) (ht' : y.2 ≤ z.2) :
      |w z.1 z.2 - w y.1 y.2| ≤ K' * ratio m L ^ α * parabolicDist z y ^ α := by
    let d := ratio m L * parabolicDist z y
    have hd := parabolicDist_nonneg z y
    rw [mul_assoc, ← Real.mul_rpow hc.le hd]
    change _ ≤ K' * d ^ α
    rcases hd.eq_or_lt with h | h
    · obtain rfl := dist_zero h.symm
      rw [sub_self,abs_zero]
      exact mul_nonneg hK' (Real.rpow_nonneg (mul_nonneg hc.le hd) _)
    have hd' : 0 < d := mul_pos hc h
    by_cases hr : d ≤ R₀
    · let Q := parabolicCylinder m L z.1 z.2
      have hh r (h : r ∈ Ioc (0:ℝ) R₀) : Equation (Q r) l L B D U w :=
        he.mono (hroom z hz r ⟨h.1,h.2.trans h₁⟩)
      obtain ⟨s,hs,hb⟩ := hi (fun s => parabolicOscillation w.uncurry (Q s))
        ((hh _ ⟨hR',le_rfl⟩).osc ⟨z,center_mem hm hL z.1 z.2 hR'⟩)
        (fun r hr => H.decay hm hL hr.1 (hr.2.trans h₂) hD (hh r hr)) d ⟨hd',hr⟩
      have hs' := hd'.trans_le hs.1
      have hf := hh s ⟨hs',hs.2⟩
      exact (abs_sub_le_parabolicOscillation hf.upper hf.lower
        (show z ∈ Q s from center_mem hm hL z.1 z.2 hs') (in_cylinder hm hL ht' hs.1)).trans
        (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · have h₀ : 2 * U ≤ K' * R₀ ^ α :=
        (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
      refine (abs_sub _ _).trans ((add_le_add (he.bounded z (ht hz))
        (he.bounded y (ht hy))).trans ?_)
      rw [← two_mul]
      exact h₀.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR'.le (le_of_not_ge hr) hα.1.le) hK')
  intro z hz y hy
  rcases le_total y.2 z.2 with h | h
  · exact ho z hz y hy h
  · rw [abs_sub_comm,parabolicDist_comm]
    exact ho y hy z hz h

end ChristoffelMinkowski.Parabolic
