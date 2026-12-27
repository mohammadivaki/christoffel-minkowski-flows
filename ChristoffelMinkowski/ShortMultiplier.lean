module

public import ChristoffelMinkowski.ShortCutoff

/-!
# Uniform bounds for the multiplier in (1.4)

On the region where the area density has a fixed positive lower bound,
the multiplier is Lipschitz in the uniform norm of the matrix of radii.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T d M B : ℝ} {n k : ℕ} {φ : Ambient n → ℝ}

def prescribed (k : ℕ) (φ : Ambient n → ℝ) (x : Ambient n) := φ x ^ (-(1:ℝ) / k)

theorem prescribed_smooth (hφ : WeakLimit.StrictData (area n) k φ) :
    Newton.Smooth (prescribed k φ) :=
  fun x => (hφ.smooth x).rpow_const_of_ne (hφ.positive x).ne'

theorem prescribed_pos (hφ : WeakLimit.StrictData (area n) k φ) :
    Positive (fun x : Directions n => prescribed k φ x.val) := by
  apply Positive.power (p := fun x : Directions n => φ x.val)
  exact ⟨continuous_iff_continuousAt.mpr fun x =>
    (hφ.smooth x).continuousAt.comp (continuous_subtypeVal.continuousAt),hφ.positive⟩

abbrev Profile (n : ℕ) := Directions n → State n

def admissible (k : ℕ) (d M : ℝ) (u : Profile n) :=
  Continuous u ∧ ∀ x, u x ∈ region n k d M

def coefficient (k : ℕ) (φ : Ambient n → ℝ) (u : Profile n) :=
  multiplier (area n) k (fun x => polynomial k (u x)) (fun x => φ x.val)

private theorem quotient_bound {x y a b X Y r Z : ℝ} (hZ : 0 < Z)
    (ha : Z ≤ a) (hb : Z ≤ b) (hy : |y| ≤ X) (hxy : |x - y| ≤ X * r)
    (hab : |a - b| ≤ Y * r) :
    |x / a - y / b| ≤ (X / Z + X * Y / (Z * Z)) * r := by
  have ha' := hZ.trans_le ha
  have hb' := hZ.trans_le hb
  have he : x / a - y / b = (x - y) / a + y * (b - a) / (a * b) := by
    field_simp
    ring
  rw [he,add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_assoc X Y]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos ha',abs_div,abs_of_pos (mul_pos ha' hb'),abs_mul,abs_sub_comm b a]
  exact add_le_add ((div_le_div_of_nonneg_left (abs_nonneg _) hZ ha).trans
    (div_le_div_of_nonneg_right hxy hZ.le))
    ((div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_pos hZ hZ) (mul_le_mul ha hb hZ.le ha'.le)).trans
    (div_le_div_of_nonneg_right (mul_le_mul hy hab (abs_nonneg _) ((abs_nonneg y).trans hy))
      (mul_pos hZ hZ).le))

structure CoefficientBounds (k : ℕ) (φ : Ambient n → ℝ) (d M B : ℝ) : Prop where
  bound : ∀ {u : Profile n}, admissible k d M u → |coefficient k φ u| ≤ B
  lip : ∀ {u v : Profile n}, admissible k d M u → admissible k d M v →
    ∀ {r : ℝ}, 0 ≤ r → (∀ x, dist (u x) (v x) ≤ r) →
      |coefficient k φ u - coefficient k φ v| ≤ B * r

theorem coefficient_bounds (hφ : WeakLimit.StrictData (area n) k φ) (hd : 0 < d) (M : ℝ) :
    ∃ B, 0 < B ∧ CoefficientBounds k φ d M B := by
  have := directions_nonempty n
  let ψ := fun x : Directions n => prescribed k φ x.val
  have hp : Positive ψ := prescribed_pos hφ
  let J := ∫ x, ψ x ∂area n
  have hJ : 0 < J := hp.integral_pos _
  let F := fun z : State n => polynomial k z ^ (((k:ℝ)-1) / k)
  obtain ⟨A,hA,hFA,hFL⟩ := region_bounds (F := F) (k := k) hd M fun z hz =>
    (polynomial_smooth _).contDiffAt.rpow_const_of_ne hz.ne'
  obtain ⟨C,hC,_,hPL⟩ := region_bounds (F := polynomial (n := n) k) (k := k) hd M
    fun _ _ => (polynomial_smooth _).contDiffAt
  let X := A * (area n).real univ
  let Y := J * C
  let Z := J * d
  let N := fun u : Profile n => ∫ x, F (u x) ∂area n
  let D := fun u : Profile n => ∫ x, ψ x * polynomial k (u x) ∂area n
  have hX : 0 ≤ X := mul_nonneg hA.le measureReal_nonneg
  have hY : 0 < Y := mul_pos hJ hC
  have hZ : 0 < Z := mul_pos hJ hd
  have hN {u : Profile n} (hu : admissible k d M u) :
      Integrable (fun x => F (u x)) (area n) :=
    integrable_cont _ (((polynomial_smooth k).continuous.comp hu.1).rpow_const
      fun x => .inl (hd.trans_le (hu.2 x).2).ne')
  have hD {u : Profile n} (hu : admissible k d M u) :
      Integrable (fun x => ψ x * polynomial k (u x)) (area n) :=
    integrable_cont _ (hp.cont.mul ((polynomial_smooth k).continuous.comp hu.1))
  have hX' {u : Profile n} (hu : admissible k d M u) : |N u| ≤ X := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => hFA _ (hu.2 x))
  have hZ' {u : Profile n} (hu : admissible k d M u) : Z ≤ D u := by
    unfold Z J
    rw [← integral_mul_const]
    apply integral_mono ((integrable_cont _ hp.cont).mul_const d) (hD hu)
    exact fun x => mul_le_mul_of_nonneg_left (hu.2 x).2 (hp.pos x).le
  let B := X / Z + X * Y / (Z * Z) + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,⟨?_,?_⟩⟩
  · intro u hu
    change |N u / D u| ≤ B
    rw [abs_div,abs_of_pos (hZ.trans_le (hZ' hu))]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) hZ (hZ' hu)).trans
      ((div_le_div_of_nonneg_right (hX' hu) hZ.le).trans ?_)
    exact (le_add_of_nonneg_right (show 0 ≤ X * Y / (Z * Z) by positivity)).trans
      (le_add_of_nonneg_right zero_le_one)
  · intro u v hu hv r hr h
    change |N u / D u - N v / D v| ≤ B * r
    refine le_trans (b := (X / Z + X * Y / (Z * Z)) * r) ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr)
    apply quotient_bound hZ (hZ' hu) (hZ' hv) (hX' hv)
    · unfold N X
      rw [← integral_sub (hN hu) (hN hv),← Real.norm_eq_abs,mul_right_comm A]
      apply norm_integral_le_of_norm_le_const
      refine Eventually.of_forall fun x => ?_
      rw [← dist_eq_norm]
      exact (hFL _ (hu.2 x) _ (hv.2 x)).trans (mul_le_mul_of_nonneg_left (h x) hA.le)
    · unfold D Y J
      rw [← integral_sub (hD hu) (hD hv),← Real.norm_eq_abs,mul_assoc,← integral_mul_const]
      apply norm_integral_le_of_norm_le ((integrable_cont _ hp.cont).mul_const (C*r))
      refine Eventually.of_forall fun x => ?_
      rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos (hp.pos x),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left ((hPL _ (hu.2 x) _ (hv.2 x)).trans
        (mul_le_mul_of_nonneg_left (h x) hC.le)) (hp.pos x).le

def inside (k : ℕ) (d M : ℝ) (u : States n α T) : Prop :=
  ∀ p, u p ∈ region n k d M

def timeProfile (u : States n α T) (t : Icc (0:ℝ) T) : Profile n :=
  fun x => u (slabMk x t)

def mu (k : ℕ) (φ : Ambient n → ℝ) (hT : 0 < T) (u : States n α T) (s : ℝ) :=
  coefficient k φ (timeProfile u (projIcc 0 T hT.le s))

variable {u v : States n α T}

theorem inside.profile (h : inside k d M u) (t : Icc (0:ℝ) T) :
    admissible k d M (timeProfile u t) :=
  ⟨u.continuous.comp (continuous_slabMk.comp
    (continuous_id.prodMk continuous_const)),fun _ => h _⟩

theorem CoefficientBounds.mu_bound (h : CoefficientBounds k φ d M B) (hT : 0 < T)
    (hu : inside k d M u) (s : ℝ) : |mu k φ hT u s| ≤ B :=
  h.bound (hu.profile _)

theorem CoefficientBounds.mu_lip (h : CoefficientBounds k φ d M B) (hT : 0 < T)
    (hu : inside k d M u) (hv : inside k d M v) (s : ℝ) :
    |mu k φ hT u s - mu k φ hT v s| ≤ B * ‖u - v‖ := by
  apply h.lip (hu.profile _) (hv.profile _) (norm_nonneg _)
  intro x
  rw [dist_eq_norm]
  exact (u-v).norm_apply_le _

theorem CoefficientBounds.mu_cont (h : CoefficientBounds k φ d M B) (hα : 0 < α)
    (hT : 0 < T) (hu : inside k d M u) : Continuous (mu k φ hT u) := by
  let π := projIcc 0 T hT.le
  have hc : Continuous (fun t => (π t).val) := continuous_subtypeVal.comp continuous_projIcc
  apply continuous_iff_continuousAt.mpr
  intro t
  let g := fun s => B * (‖u‖ * (√|(π s).val - (π t).val|) ^ (α:ℝ))
  have hg : Continuous g := continuous_const.mul (continuous_const.mul
    (((hc.sub continuous_const).abs.sqrt).rpow_const (fun _ => .inr α.coe_nonneg)))
  have ht : g t = 0 := by
    have ha : 0 < (α:ℝ) := hα
    simp [g,Real.zero_rpow ha.ne']
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (ht ▸ hg.continuousAt.tendsto)
  intro s
  rw [Real.dist_eq]
  apply h.lip (hu.profile (π s)) (hu.profile (π t)) (by positivity)
  intro x
  have hh := hdist u (slabMk x (π s)) (slabMk x (π t))
  rw [slab_dist,space_slabMk,space_slabMk,time_slabMk,time_slabMk,dist_self,zero_add] at hh
  exact hh

end ChristoffelMinkowski.Short

