module

public import ChristoffelMinkowski.AndrewsTimeHessian

/-!
# Time estimates in Lemma 6.2(ii) and (iii)

Use the equation for the difference quotients with the two steps
±√|t−s|. The coefficients are bounded by ellipticity and the Hessian
differences by the spatial estimate of part (i). The constants in both
time estimates are independent of the graph and of the interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.AndrewsTime
open Spherical


variable {n : ℕ} {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ}
    {G : Graph W z I} {e : BellmanChart.Basis n}
    {α β B C l L b h t s d M : ℝ}

/-- The constants B, C and b control the spatial Hölder seminorm of
the Hessian, the jets through order two and the forcing term in the
difference quotient equation, respectively. -/
def bound (n : ℕ) (L b B C h : ℝ) :=
  max (2 * C / (min 1 h)^2)
    (2 * (2 * C + 2 * B) + 2 * gradientBound n L b B C)

theorem bound_nonneg (n : ℕ) (L b B h : ℝ) (hC : 0 ≤ C) :
    0 ≤ bound n L b B C h := le_max_of_le_left (by positivity)

theorem long_time (hh : 0 < h) (hd : min 1 h ≤ √|t - s|)
    (hβ : β ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C) (hM : 2 * C / (min 1 h)^2 ≤ M) :
    2 * C ≤ M * |t - s| ^ β := by
  have hr : 0 < min 1 h := lt_min zero_lt_one hh
  have hr' : min 1 h ≤ 1 := min_le_left _ _
  have hx : (min 1 h)^2 ≤ |t - s| :=
    (pow_le_pow_left₀ hr.le hd 2).trans_eq (Real.sq_sqrt (abs_nonneg _))
  have hy : (min 1 h)^2 ≤ |t - s| ^ β := by
    refine le_trans ?_ (Real.rpow_le_rpow (sq_nonneg _) hx hβ.1)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      (sq_nonneg _) (pow_le_one₀ hr.le hr') hβ.1 hβ.2
  exact ((div_le_iff₀ (sq_pos_of_pos hr)).mp hM).trans
    (mul_le_mul_of_nonneg_left hy (le_trans (by positivity) hM))

theorem sqrt_power (t s α : ℝ) :
    |t - s| ^ (α/2) = √|t - s| ^ α := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (abs_nonneg _)]
  congr 1
  ring

theorem sqrt_power_succ (hd : 0 < √|t - s|) (α : ℝ) :
    |t - s| ^ ((1+α)/2) = √|t - s| ^ α * √|t - s| := by
  rw [sqrt_power,Real.rpow_add hd,Real.rpow_one,mul_comm]

theorem compare (he : ∀ y : Directions n, Newton.Frame y.val (e y))
    (hg : G.RadiallyConstant) (hI : Convex ℝ I)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hl : 0 < l) (hh : 0 < h) (hj : UniformJets G I 2 C)
    (hsp : Spatial I α B (G.jet 2))
    (heq : DifferenceEquation G (BellmanChart.map e) l L b h)
    (hM : bound n L b B C h ≤ M)
    (ht : t ∈ I) (hs : s ∈ I) (y : Directions n) :
    dist (G.jet 1 t y) (G.jet 1 s y) ≤ M * |t - s| ^ ((1+α)/2) ∧
    dist (G.jet 2 t y) (G.jet 2 s y) ≤ M * |t - s| ^ (α/2) := by
  have hm := (bound_nonneg n L b B h hC).trans hM
  by_cases hts : t = s
  · subst t
    rw [dist_self,dist_self]
    constructor <;> positivity
  have hd := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hts))
  rcases lt_or_ge (√|t - s|) (min 1 h) with hshort | hlong
  · have hd₁ : √|t - s| ∈ Ioc (0:ℝ) 1 :=
      ⟨hd,hshort.le.trans (min_le_left _ _)⟩
    have hc (r) (hr : r ∈ I) := control_of_graph hg hr hj hsp
    have h₁ (x : Directions n) := gradient_sphere he hg hI ht hs x hd₁
      (hshort.trans_le (min_le_right _ _)) (Real.sq_sqrt (abs_nonneg _)).symm hα hB hC hb hc hl heq
    have hn := gradientBound_nonneg n L hb hB hC
    have h₂ := hessian_sphere (hc t ht) (hc s hs) hα hB hC hd₁ hn h₁ y
    have h₃ := (le_max_right _ _).trans hM
    have h₄ : gradientBound n L b B C ≤ M := by linarith
    unfold Graph.jet
    rw [dist_first,dist_second,sqrt_power_succ hd,sqrt_power]
    exact ⟨(h₁ y).trans (by rw [← mul_assoc]; gcongr),h₂.trans
      (mul_le_mul_of_nonneg_right h₃ (by positivity))⟩
  · have hu (j : ℕ) (hj' : j ≤ 2) : dist (G.jet j t y) (G.jet j s y) ≤ 2*C := by
      rw [two_mul]
      exact (dist_le_norm_add_norm _ _).trans (add_le_add (hj j hj' t ht y) (hj j hj' s hs y))
    have h₁ := (le_max_left _ _).trans hM
    have hs' (β : ℝ) (hβ : β ∈ Icc (0:ℝ) 1) := long_time hh hlong hβ hC h₁
    exact ⟨(hu 1 (by decide)).trans (hs' _ ⟨by linarith [hα.1],by linarith [hα.2]⟩),
      (hu 2 le_rfl).trans (hs' _ ⟨by linarith [hα.1],by linarith [hα.2]⟩)⟩

/-- Lemma 6.2(ii) and (iii) on a radial chart. -/
theorem estimates (he : ∀ y : Directions n, Newton.Frame y.val (e y))
    (hg : G.RadiallyConstant) (hI : Convex ℝ I)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hl : 0 < l) (hh : 0 < h) (hj : UniformJets G I 2 C)
    (hsp : Spatial I α B (G.jet 2))
    (heq : DifferenceEquation G (BellmanChart.map e) l L b h)
    (hM : bound n L b B C h ≤ M) :
    Temporal I ((1+α)/2) M (G.jet 1) ∧ Temporal I (α/2) M (G.jet 2) := by
  have hc {t s} (ht : t ∈ I) (hs : s ∈ I) := compare he hg hI hα hB hC hb hl hh hj hsp heq hM ht hs
  exact ⟨fun _ ht _ hs y => (hc ht hs y).1,fun _ ht _ hs y => (hc ht hs y).2⟩

/-- Application with the geometric data in the proof. The spatial and
forcing bounds are kept separate from the final common bound M. -/
theorem of_segments {k : ℕ} {φ : Ambient n → ℝ}
    (he : ∀ y : Directions n, Newton.Frame y.val (e y))
    (hg : G.RadiallyConstant) (hI : Convex ℝ I) (hev : G.Evolves k φ)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hl : 0 < l) (hh : 0 < h) (hj : UniformJets G I 2 C)
    (hsp : Spatial I α B (G.jet 2))
    (hseg : ∀ t ∈ I, ∀ y i τ, 0 < |τ| → |τ| < h →
      Nonempty (Segment G k φ (BellmanChart.map e) l L b t y i τ))
    (hM : max B (bound n L b B C h) ≤ M) :
    Spatial I α M (G.jet 2) ∧ Temporal I ((1+α)/2) M (G.jet 1) ∧
      Temporal I (α/2) M (G.jet 2) := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hM
  have hd := differences hev (BellmanChart.map_zero e) hseg
  refine ⟨fun t ht x y => ?_,estimates he hg hI hα hB hC hb hl hh hj hsp hd h₂⟩
  exact (hsp t ht x y).trans (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg dist_nonneg _))

end ChristoffelMinkowski.Continuation.Radial.AndrewsTime
