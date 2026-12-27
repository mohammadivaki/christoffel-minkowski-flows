module

public import ChristoffelMinkowski.ZhangTraceRotate

/-!
# Even spherical averages with a common Hölder bound

The kernel is the even power ⟪u,y⟫^(2i). We divide the average by its
mass, which is positive and independent of u. Transport by isometries
preserves the mass and controls the difference of two averages by the
modulus of continuity of the original datum.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Zhang.Trace

open Spherical
variable {n : ℕ} {α B : ℝ} {p : Directions n → ℝ}

theorem continuous_of_control (hα : 0 < α) (h : Control α B p) : Continuous p := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun v : Directions n => B * ‖v.val - u.val‖ ^ α) :=
    continuous_const.mul ((Real.continuous_rpow_const hα.le).comp
      (continuous_subtypeVal.sub continuous_const).norm)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun v => h.holder v u)
    (by simpa only [sub_self,norm_zero,Real.zero_rpow hα.ne',mul_zero] using hc.tendsto u)

def kernel (i : ℕ) (u y : Directions n) := ⟪u.val,y.val⟫ ^ (2*i)

def mass (i : ℕ) (u : Directions n) := ∫ y, kernel i u y ∂area n

def average (i : ℕ) (p : Directions n → ℝ) (u : Directions n) :=
  (∫ y, kernel i u y * p y ∂area n) / mass i u

theorem kernel_continuous (i : ℕ) (u : Directions n) : Continuous (kernel i u) :=
  (continuous_const.inner continuous_subtypeVal).pow _

theorem kernel_nonneg (i : ℕ) (u y : Directions n) : 0 ≤ kernel i u y := by
  rw [kernel,pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem kernel_integrable (i : ℕ) (u : Directions n) (hp : Continuous p) :
    Integrable (fun y => kernel i u y * p y) (area n) :=
  ((kernel_continuous i u).mul hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem mass_pos (i : ℕ) (u : Directions n) : 0 < mass i u :=
  (kernel_continuous i u).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := u) (HasCompactSupport.of_compactSpace _) (kernel_nonneg i u) (by simp [kernel])

private theorem kernel_map (i : ℕ) {u v : Directions n}
    {R : Ambient n ≃ₗᵢ[ℝ] Ambient n} (hr : R u.val = v.val) (y : Directions n) :
    kernel i v (Newton.sphereIso R y) = kernel i u y := by
  change ⟪v.val,R y.val⟫ ^ (2*i) = _
  rw [← hr,R.inner_map_map,kernel]

theorem mass_eq (i : ℕ) (u v : Directions n) : mass i v = mass i u := by
  obtain ⟨R,hr,_⟩ := rotation u v
  have he := (Newton.sphereIso_preserving R).integral_comp
    (Newton.sphereIso R).measurableEmbedding (kernel i v)
  simp_rw [kernel_map i hr] at he
  exact he.symm

theorem average_bound (hp : Continuous p) (h : ∀ u, ‖p u‖ ≤ B) (i : ℕ) (u : Directions n) :
    ‖average i p u‖ ≤ B := by
  rw [average,norm_div,Real.norm_of_nonneg (mass_pos i u).le,div_le_iff₀ (mass_pos i u),
    mul_comm B,mass,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (kernel_integrable i u hp).norm (kernel_integrable i u continuous_const) (fun y => ?_))
  rw [norm_mul,Real.norm_of_nonneg (kernel_nonneg i u y)]
  exact mul_le_mul_of_nonneg_left (h y) (kernel_nonneg i u y)

theorem average_sub (hp : Continuous p) (i : ℕ) {u v : Directions n}
    {R : Ambient n ≃ₗᵢ[ℝ] Ambient n} (hr : R u.val = v.val) :
    average i p u - average i p v =
      average i (fun y => p y - p (Newton.sphereIso R y)) u := by
  have he := (Newton.sphereIso_preserving R).integral_comp
    (Newton.sphereIso R).measurableEmbedding (fun y => kernel i v y * p y)
  simp_rw [kernel_map i hr] at he
  simp only [average,mul_sub]
  rw [mass_eq i u v,← he,← sub_div,integral_sub (kernel_integrable i u hp)
    (kernel_integrable (p := fun y => p (Newton.sphereIso R y)) i u
      (hp.comp (Newton.sphereIso R).continuous))]

theorem average_control (hα : 0 < α) (hB : 0 ≤ B) (h : Control α B p) (i : ℕ) :
    Control α (max 1 (max B (B * (4 : ℝ) ^ α))) (average i p) := by
  have hc := continuous_of_control hα h
  refine ⟨fun u => (average_bound hc h.bound i u).trans
    ((le_max_left _ _).trans (le_max_right _ _)),fun u v => ?_⟩
  obtain ⟨R,hr,hd⟩ := rotation u v
  rw [average_sub hc i hr]
  apply average_bound (hc.sub (hc.comp (Newton.sphereIso R).continuous))
  intro y
  refine (h.holder y (Newton.sphereIso R y)).trans ?_
  change B * ‖y.val - R y.val‖ ^ α ≤ _
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hd y) hα.le) hB).trans ?_
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (Real.rpow_nonneg (norm_nonneg _) _)

end ChristoffelMinkowski.Zhang.Trace
