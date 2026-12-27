module

public import ChristoffelMinkowski.ZhangTraceKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concentration at antipodal points

For fixed u the function ⟪u,y⟫² equals one precisely at ±u. On the
compact set where p differs appreciably from p(u), its maximum is a < 1.
For any b strictly between a and one, the integral of the kernel is at
least a positive constant times b^i, by integration over a cap about u.
The relative contribution of that compact set tends to zero.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Zhang.Trace

open Spherical
variable {n : ℕ} {a b B ε : ℝ} {p : Directions n → ℝ}

private theorem peak_le (u y : Directions n) : ⟪u.val,y.val⟫ ^ 2 ≤ 1 := by
  have h : |⟪u.val,y.val⟫| ≤ 1 := by simpa using abs_real_inner_le_norm u.val y.val
  simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem peak_eq {u y : Directions n} (h : ⟪u.val,y.val⟫ ^ 2 = 1) :
    y = u ∨ y = -u := by
  rcases sq_eq_one_iff.mp h with h | h
  · have hn : ‖u.val - y.val‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real,h,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere]
      norm_num
    exact Or.inl (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))).symm)
  · have hn : ‖u.val + y.val‖ ^ 2 = 0 := by
      rw [norm_add_sq_real,h,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere]
      norm_num
    exact Or.inr (Subtype.ext (neg_eq_of_add_eq_zero_right
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))).symm)

private theorem away (he : Even p) (hp : Continuous p) (u : Directions n) (hε : 0 < ε) :
    ∃ a ∈ Ico (0 : ℝ) 1, ∀ y : Directions n, a < ⟪u.val,y.val⟫ ^ 2 → ‖p y - p u‖ ≤ ε := by
  let S := {y : Directions n | ε ≤ ‖p y - p u‖}
  have hS : IsCompact S :=
    (isClosed_le continuous_const (hp.sub continuous_const).norm).isCompact
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨0,⟨le_rfl,zero_lt_one⟩,fun y _ => le_of_not_gt (fun hy => ?_)⟩
    exact (h ▸ show y ∈ S from hy.le : y ∈ (∅ : Set (Directions n))).elim
  have hc : Continuous (fun y : Directions n => ⟪u.val,y.val⟫ ^ 2) :=
    (continuous_const.inner continuous_subtypeVal).pow _
  obtain ⟨v,hv,hm⟩ := hS.exists_isMaxOn h hc.continuousOn
  have hv' : ⟪u.val,v.val⟫ ^ 2 ≠ 1 := by
    intro ht
    change ε ≤ ‖p v - p u‖ at hv
    rcases peak_eq ht with heq | heq <;> simp [heq,he u,hε.not_ge] at hv
  refine ⟨_,⟨sq_nonneg _,lt_of_le_of_ne (peak_le u v) hv'⟩,fun y hy => ?_⟩
  exact le_of_not_gt fun h => hy.not_ge (hm (show y ∈ S from h.le))

private theorem mass_lower (u : Directions n) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ d > 0, ∀ i, b ^ i * d ≤ mass i u := by
  let f := fun y : Directions n => max 0 (⟪u.val,y.val⟫ ^ 2 - b)
  have hc : Continuous f :=
    continuous_const.max (((continuous_const.inner continuous_subtypeVal).pow 2).sub continuous_const)
  have hn : 0 ≤ f := fun _ => le_max_left _ _
  have hu : f u ≠ 0 := by
    simp [f, max_eq_right (sub_nonneg.mpr hb.2.le), (sub_pos.mpr hb.2).ne']
  refine ⟨_,hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := area n) (HasCompactSupport.of_compactSpace _) hn hu, fun i => ?_⟩
  rw [← integral_const_mul,mass]
  apply integral_mono ((hc.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    ((kernel_continuous i u).integrable_of_hasCompactSupport (.of_compactSpace _))
  intro y
  change b ^ i * f y ≤ kernel i u y
  rcases le_total (⟪u.val,y.val⟫ ^ 2) b with h | h
  · have hz : f y = 0 := max_eq_left (sub_nonpos.mpr h)
    rw [hz,mul_zero]
    exact kernel_nonneg i u y
  have hy : f y ≤ 1 := max_le zero_le_one ((sub_le_self _ hb.1.le).trans (peak_le u y))
  rw [kernel,pow_mul]
  exact (mul_le_of_le_one_right (pow_nonneg hb.1.le i) hy).trans
    (pow_le_pow_left₀ hb.1.le h i)

private theorem average_error (hp : Continuous p) (hB : 0 ≤ B) (h : ∀ u, ‖p u‖ ≤ B)
    (u : Directions n) (hε : 0 < ε) (ha : 0 ≤ a)
    (ho : ∀ y : Directions n, a < ⟪u.val,y.val⟫ ^ 2 → ‖p y - p u‖ ≤ ε) (i : ℕ) :
    ‖average i p u - p u‖ * mass i u ≤
      ε * mass i u + a ^ i * ((2 * B) * (area n).real univ) := by
  have hc (y : Directions n) :
      ‖kernel i u y * (p y - p u)‖ ≤ ε * kernel i u y + a ^ i * (2 * B) := by
    rw [norm_mul,Real.norm_of_nonneg (kernel_nonneg i u y)]
    rcases lt_or_ge a (⟪u.val,y.val⟫ ^ 2) with hy | hy
    · rw [mul_comm ε]
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (ho y hy) (kernel_nonneg i u y)) (by positivity)
    · apply le_add_of_nonneg_of_le (mul_nonneg hε.le (kernel_nonneg i u y))
      rw [kernel,pow_mul,two_mul]
      exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hy i)
        ((norm_sub_le _ _).trans (add_le_add (h y) (h u))) (norm_nonneg _) (pow_nonneg ha _)
  have hi := (kernel_continuous i u).integrable_of_hasCompactSupport
    (μ := area n) (HasCompactSupport.of_compactSpace _)
  have he : (average i p u - p u) * mass i u =
      ∫ y, kernel i u y * (p y - p u) ∂area n := by
    simp only [average,sub_mul,div_mul_cancel₀ _ (mass_pos i u).ne',mul_sub]
    rw [integral_sub (kernel_integrable i u hp) (hi.mul_const _),integral_mul_const,mass,
      mul_comm (p u)]
  rw [← Real.norm_of_nonneg (mass_pos i u).le,← norm_mul,he]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi' : Integrable (fun y => kernel i u y * (p y - p u)) (area n) :=
    kernel_integrable (p := fun y => p y - p u) i u (hp.sub continuous_const)
  refine (integral_mono hi'.norm ((hi.const_mul ε).add (integrable_const (a ^ i * (2 * B)))) hc).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul ε) (integrable_const _),integral_const_mul,integral_const,
    smul_eq_mul,Real.norm_of_nonneg (mass_pos i u).le,mass]
  ring

theorem average_tendsto (he : Even p) (hp : Continuous p) (hB : 0 ≤ B) (h : ∀ u, ‖p u‖ ≤ B)
    (u : Directions n) : Tendsto (fun i => average i p u) atTop (𝓝 (p u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a,ha,ho⟩ := away he hp u (half_pos hε)
  obtain ⟨b,hab,hb⟩ := exists_between ha.2
  have hb' := ha.1.trans_lt hab
  obtain ⟨d,hd,hl⟩ := mass_lower u (show b ∈ Ioo (0 : ℝ) 1 from ⟨hb',hb⟩)
  let C := (2 * B) * (area n).real univ
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg ha.1 hb'.le) ((div_lt_one hb').mpr hab)).mul_const C
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const (mul_pos (half_pos hε) hd)] with i hi
  have ht' : a ^ i * C < ε / 2 * mass i u := by
    calc
      _ = ((a / b) ^ i * C) * b ^ i := by rw [div_pow,mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero i hb'.ne')]
      _ < ε / 2 * d * b ^ i := mul_lt_mul_of_pos_right hi (pow_pos hb' i)
      _ ≤ _ := by
        rw [mul_assoc,mul_comm d]
        exact mul_le_mul_of_nonneg_left (hl i) (half_pos hε).le
  rw [dist_eq_norm]
  apply lt_of_mul_lt_mul_right _ (mass_pos i u).le
  refine (average_error hp hB h u (half_pos hε) ha.1 ho i).trans_lt ?_
  exact (add_lt_add_right ht' _).trans_eq (by ring)

end ChristoffelMinkowski.Zhang.Trace
