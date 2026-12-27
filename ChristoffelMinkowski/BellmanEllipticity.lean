module

public import ChristoffelMinkowski.BellmanShape
public import ChristoffelMinkowski.ChartGeometry

/-!
# Uniform ellipticity of the radial equation

The cosine estimate and the two bounds for the radius control the
coefficient of the Hessian. We use the same ellipticity constants
for the elliptic equation and for the difference quotients.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

open RadialSlice

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {u y : Directions n} {v w : Ambient n} {P : Continuation.Bounds} {e : Basis n}


variable {l L U : ℝ} {I J : Set ℝ} {A : Mat n}

def cosine (P : Continuation.Bounds) := 2 * P.δ / P.D

theorem cosine_pos (P : Continuation.Bounds) : 0 < cosine P :=
  div_pos (mul_pos zero_lt_two P.radius_pos) P.diameter_pos

def lower (P : Continuation.Bounds) (l : ℝ) :=
  cosine P / P.D ^ 2 * (l * cosine P ^ 2)

def upper (P : Continuation.Bounds) (L : ℝ) :=
  max 1 (vBound P) * (1 / (2 * P.δ) ^ 2 * L)

theorem lower_pos (P : Continuation.Bounds) (hl : 0 < l) : 0 < lower P l :=
  mul_pos (div_pos (cosine_pos _) (sq_pos_of_pos P.diameter_pos))
    (mul_pos hl (sq_pos_of_pos (cosine_pos _)))

theorem upper_pos (P : Continuation.Bounds) (hL : 0 < L) : 0 < upper P L :=
  mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (mul_pos (one_div_pos.mpr (sq_pos_of_pos (mul_pos zero_lt_two P.radius_pos))) hL)

theorem angle_le (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (u : Directions n) :
    angle W z t u ≤ 1 := by
  simpa only [norm_eq_of_mem_sphere,one_mul] using
    real_inner_le_norm u.val ((W t).ν (label W z t u)).val

structure Geometry (k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds)
    (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) : Prop where
  regular : Regular W z t
  solves : SolvesAt k φ W t
  pinching : ∀ u i, P.ε * (∑ j, (W t).κ u j) ≤ (W t).κ u i
  radii : ∀ u : Directions n, radius W z t u.val ∈ Icc (2 * P.δ) P.D
  cosine_bound : ∀ u, cosine P ≤ angle W z t u
  multiplier : |mu k φ W t| ≤ P.M

theorem geometry_of_data (d : Data k φ P W J U) (ht : t ∈ J)
    (hz : closedBall z (2 * P.δ) ⊆ body (W t)) (h : Regular W z t) :
    Geometry k φ P W z t := by
  have hp := (mul_pos zero_lt_two P.radius_pos).le
  have hd := d.diameter t ht z (hz (mem_closedBall_self hp))
  have hs := d.solves t ht
  refine ⟨h,hs,d.pinching t ht,fun u => ⟨h.radius_lower hs hp hz u,?_⟩,
    cosine_lower h hs P.radius_pos P.diameter_pos hz hd,d.multiplier t ht⟩
  rw [radius,direction_unit]
  exact hd _

theorem Geometry.factor_mem (g : Geometry k φ P W z t) (u : Directions n) :
    factor W z t u ∈ Icc 1 (max 1 (vBound P)) := by
  have hp := (cosine_pos _).trans_le (g.cosine_bound u)
  exact ⟨(one_le_inv₀ hp).mpr (angle_le _ _ _ _),
    (inv_anti₀ (cosine_pos _) (g.cosine_bound u)).trans (le_max_right _ _)⟩

theorem Geometry.center (g : Geometry k φ P W z t) (he : Newton.Frame y.val (e y)) :
    chartShape W z t e y 0 (chartHessian W z t e y 0) ∈ cone P.ε n ∧
    matrixSpeed k (chartShape W z t e y 0 (chartHessian W z t e y 0)) =
      speedF k W t (label W z t y) := by
  have hh : 1 + ⟪y.val,outer W z t (map e y 0)⟫ ≠ 0 := by
    rw [map_zero]
    exact (add_pos zero_lt_one (g.regular.angle y)).ne'
  simpa only [map_zero] using chartShape_admissible g.regular g.solves g.pinching he hh


private theorem scale_bounds {r c Q T D V : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : r ∈ Icc (2 * P.δ) P.D) (hc : c ∈ Icc (cosine P) 1) (hq : 0 ≤ Q)
    (ht : T ∈ Icc (c ^ 2 * Q) Q) (hd : D ∈ Icc (l * T) (L * T))
    (hv : V ∈ Icc 1 (max 1 (vBound P))) :
    V * (c / r ^ 2 * D) ∈ Icc (lower P l * Q) (upper P L * Q) := by
  have hp := mul_pos zero_lt_two P.radius_pos
  have hr' := hp.trans_le hr.1
  have hc' := (cosine_pos _).trans_le hc.1
  have ht' := (mul_nonneg (sq_nonneg _) hq).trans ht.1
  have hd' := (mul_nonneg hl.le ht').trans hd.1
  have h₁ : cosine P / P.D ^ 2 ≤ c / r ^ 2 :=
    div_le_div₀ hc'.le hc.1 (sq_pos_of_pos hr') (pow_le_pow_left₀ hr'.le hr.2 2)
  have h₂ : c / r ^ 2 ≤ 1 / (2 * P.δ) ^ 2 :=
    div_le_div₀ zero_le_one hc.2 (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hr.1 2)
  have h₃ : l * (cosine P ^ 2 * Q) ≤ D :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (cosine_pos _).le hc.1 2) hq).trans ht.1) hl.le).trans hd.1
  have h₄ : D ≤ L * Q := hd.2.trans (mul_le_mul_of_nonneg_left ht.2 hL.le)
  have h₅ := div_nonneg hc'.le (sq_nonneg r)
  constructor
  · rw [lower,mul_assoc,mul_assoc l]
    refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg h₅ hd') hv.1)
    exact mul_le_mul h₁ h₃ (by positivity) h₅
  · rw [upper,mul_assoc,mul_assoc (1 / (2 * P.δ) ^ 2)]
    exact mul_le_mul hv.2 (mul_le_mul h₂ h₄ hd' (by positivity))
      (mul_nonneg h₅ hd') (zero_le_one.trans (le_max_left _ _))

theorem Geometry.elliptic (g : Geometry k φ P W z t) (b : Bounds n k P.ε l L)
    (he : Newton.Frame y.val (e y)) (hA : A ∈ cone P.ε n) (q : Fin n → ℝ)
    {V : ℝ} (hv : V ∈ Icc 1 (max 1 (vBound P))) :
    V * fderiv ℝ (matrixSpeed k) A (chartLeading W z t e y (rankOne q)) ∈
      Icc (lower P l * ∑ i, q i ^ 2) (upper P L * ∑ i, q i ^ 2) := by
  let N := outer W z t y
  have ha : Newton.Frame N (transport y.val N (e y)) :=
    transport_frame he (norm_eq_of_mem_sphere _) (add_pos zero_lt_one (g.regular.angle y)).ne'
  rw [chartLeading,leading,smul_apply,one_pow,mul_one,congruence_rankOne,map_smul,smul_eq_mul]
  exact scale_bounds b.lower b.upper (g.radii y) ⟨g.cosine_bound y,angle_le _ _ _ _⟩
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (transition_bounds he ha q)
    (b.elliptic hA _) hv

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
