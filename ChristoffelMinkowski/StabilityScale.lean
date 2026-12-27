module

public import ChristoffelMinkowski.StabilityBounds
public import ChristoffelMinkowski.Main

/-!
# The deficit at fixed mixed volume

Let D solve (6.6) with the same conserved integral as B. The comparison
is first made with aD, where the normal speed can be written as a
difference of negative powers of the two densities. We use the squared
difference of the conserved quantities to remove a.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Stability

open NewtonInequality

variable {n k : ℕ} {B D : WeakLimit.Support (Ambient n) n} {u : Directions n}
    {c R a b p q x y g h : ℝ}

theorem power_distance (ha : 0 < a) {j m : ℕ} (hj : j ≤ m) :
    |a^j - 1| ≤ |a^m - 1| := by
  rcases le_total a 1 with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ ha.le h)),
      abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ ha.le h))]
    exact neg_le_neg (sub_le_sub (pow_le_pow_of_le_one ha.le h hj) le_rfl)
  · rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ h)),
      abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ h))]
    exact sub_le_sub (pow_le_pow_right₀ h hj) le_rfl

theorem power_deficit (ha : 0 < a) (k : ℕ) :
    1-((k:ℝ)+1)*a^k + k*a^(k+1) ≤ k*(1-a^(k+1))^2 := by
  have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ a-1 by linarith) k
  rw [add_sub_cancel] at hh
  have h₀ : |a-1| ≤ |a^(k+1)-1| := by
    simpa using power_distance ha (show 1 ≤ k+1 by omega)
  have he : (a-1) * (a^k-1) ≤ (1-a^(k+1))^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,sub_sq_comm,←sq_abs,pow_two]
    exact mul_le_mul h₀ (power_distance ha (Nat.le_succ k)) (abs_nonneg _) (abs_nonneg _)
  have h' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)
  rw [pow_succ a k] at h' ⊢
  linarith only [h',hh]

theorem P_dilate (k : ℕ) (D : Body n) (ha : 0 < a) :
    P k (dilate D a ha) = fun u => a^k * P k D u :=
  funext fun _ => pk_scale k a _

theorem mixed_dilate (k : ℕ) (B D : Body n) (ha : 0 < a) :
    mixed k B (dilate D a ha) = a^k * mixed k B D := by
  unfold mixed
  rw [P_dilate,pairing_scale]

theorem mass_dilate (k : ℕ) (D : Body n) (ha : 0 < a) :
    mixed k (dilate D a ha) (dilate D a ha) = a^(k+1) * mixed k D D := by
  rw [mixed_dilate, pow_succ, mul_assoc]
  have he : support (dilate D a ha) = fun u => a * support D u := rfl
  unfold mixed pairing
  simp only [he,mul_assoc,integral_const_mul]

variable {V : ℝ}

theorem deficit (hk : 0 < k) (hkn : k ≤ n) (hc : 0 < c) (hR : 0 < R)
    (hV : 0 < V) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B D : Body n} {a : ℝ} (ha : 0 < a),
      b ≤ a → Bounded k c R B → Bounded k c R (dilate D a ha) →
      mixed k B B = V → mixed k D D = V →
      mixed k B D - V ≤ C * err k B (dilate D a ha) := by
  obtain ⟨A,hA,h⟩ := first_error hk hkn hc hR
  obtain ⟨M,hM,hm⟩ := mass_error hk hkn hc hR
  refine ⟨(A + k*M/V)/(((k:ℝ)+1)*b^k),by positivity,?_⟩
  intro B D a ha hab hB hD h₁ h₂
  have hf := h hB hD
  have hg := hm hB hD
  rw [h₁,mass_dilate,h₂] at hg
  rw [h₁,mass_dilate,h₂,mixed_dilate] at hf
  let e := err k B (dilate D a ha)
  have hg' : k * (1-a^(k+1))^2 * V ≤ (k*M/V)*e := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hV]
    change (V-a^(k+1)*V)^2 ≤ M * e at hg
    linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg k)]
  let d := mixed k B D - V
  have hu : ((k:ℝ)+1)*a^k*d ≤ (A + k*M/V)*e := by
    change a^k * mixed k B D - V + k * (a^k * mixed k B D - a^(k+1)*V) ≤ A*e at hf
    unfold d
    linarith only [hf,hg',mul_le_mul_of_nonneg_right (power_deficit ha k) hV.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  rcases le_total d 0 with h'|h'
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h').trans
      (mul_nonneg (by positivity) (err_nonneg _ _ _))
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb.le hab k) (by positivity)) h').trans hu

end ChristoffelMinkowski.Spherical.Stability
