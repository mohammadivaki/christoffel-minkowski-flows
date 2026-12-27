module

public import ChristoffelMinkowski.CabreSupport

/-!
# Simultaneous application of the weak Harnack inequality

We regard the second differences as functions constant in time.
Averaging the sum of their p-th powers selects a common point for the
finite family of directional estimates.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

def multiplicity (N : ℕ) (p C : ℝ) := (N:ℝ) ^ p⁻¹ * C

theorem simultaneous (hn : 0 < n) (hL : 0 < L)
    (H : Harnack n l L 0 p C R) (hr : 0 < r) (hrR : r ≤ R)
    (hD : 0 ≤ D) {U : ℝ} (hU : 0 ≤ U) {g : Fin N → E n → ℝ → ℝ}
    (hs : ∀ i, Super (parabolicCylinder n L x 0 r) l L 0 D (g i))
    (ht : ∀ i, ∃ z ∈ parabolicTopCylinder n L x 0 r, g i z.1 z.2 + r^2 * D ≤ U) :
    ∃ z ∈ parabolicCylinder n L x 0 r, ∀ i, g i z.1 z.2 ≤ multiplicity N p C * U := by
  let Q := parabolicBottomCylinder n L x 0 r
  have hp := H.exponent.1
  have hC := H.constant
  have hQ : Q ⊆ parabolicCylinder n L x 0 r := parabolicBottomCylinder_subset hn hL x hr
  have h₀ : volume Q ≠ 0 := by
    unfold Q
    rw [volume_parabolicBottomCylinder n L x hr]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr _) (parabolicTimeScale_pos hn hL))).ne'
  have h₁ : volume Q ≠ ⊤ := by
    unfold Q
    rw [volume_parabolicBottomCylinder n L x hr]
    exact ENNReal.ofReal_ne_top
  let f (i : Fin N) (z : E n × ℝ) := g i z.1 z.2 ^ p
  have hi (i) : IntegrableOn (f i) Q :=
    integrableOn_rpow_parabolicBottomCylinder hn hL hr hp (hs i).smooth
  have hn' (i) (z) (hz : z ∈ Q) : 0 ≤ f i z :=
    Real.rpow_nonneg ((hs i).nonneg z (hQ hz)) _
  have hb (i) : (⨍ z in Q, f i z) ≤ (C * U) ^ p := by
    obtain ⟨z,hz,hz'⟩ := ht i
    have hu := (H.estimate hr hrR hD (hs i) z hz).trans (mul_le_mul_of_nonneg_left hz' hC.le)
    have hnn : 0 ≤ meanPower Q p (g i) := by
      apply average_nonneg_of_ae
      filter_upwards [ae_restrict_mem (measurableSet_parabolicBottomCylinder n L x hr)] with z hz
      exact hn' i z hz
    have hc := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hu hp.le
    rw [Real.rpow_inv_rpow hnn hp.ne'] at hc
    exact hc
  obtain ⟨z,hz,hf⟩ := exists_le_setAverage h₀ h₁
    (integrable_finsetSum (f := f) Finset.univ (fun i _ => hi i))
  refine ⟨z,hQ hz,fun i => ?_⟩
  rw [setAverage_fun_finsetSum (f := f) (fun i _ => hi i)] at hf
  have hfi : f i z ≤ (N:ℝ) * (C * U) ^ p := by
    apply (Finset.single_le_sum (f := fun i => f i z)
      (fun i _ => hn' i z hz) (Finset.mem_univ _)).trans (hf.trans ?_)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  have he := Real.rpow_le_rpow (hn' i z hz) hfi (inv_pos.mpr hp).le
  unfold f at he
  rw [Real.rpow_rpow_inv ((hs i).nonneg z (hQ hz)) hp.ne',
    Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_rpow_inv (mul_nonneg hC.le hU) hp.ne',← mul_assoc] at he
  exact he

end ChristoffelMinkowski.Cabre
