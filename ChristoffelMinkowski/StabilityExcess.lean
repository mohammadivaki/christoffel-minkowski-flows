module

public import ChristoffelMinkowski.StabilityGap
public import ChristoffelMinkowski.Stokes
public import ChristoffelMinkowski.RadiusContinuity
public import ChristoffelMinkowski.Moment

/-!
# Comparison of two nearby area densities

We integrate the two supporting inequalities at B and D. The error
terms are quadratic in the difference of the densities. Their sum
controls the squared difference of the traces.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Stability

open NewtonInequality

variable {n k : ℕ} {B D : WeakLimit.Support (Ambient n) n} {u : Directions n}
    {c R a b p q x y g h : ℝ}

abbrev Body (n : ℕ) := WeakLimit.Support (Ambient n) n

def support (B : Body n) (u : Directions n) := B.s u.val
def P (k : ℕ) (B : Body n) (u : Directions n) := pk k (B.radii u)
def mixed (k : ℕ) (B D : Body n) := pairing (area n) (support B) (P k D)
def sq (f : Directions n → ℝ) := ∫ u, f u ^ 2 ∂area n
def diff (k : ℕ) (B D : Body n) (u : Directions n) := P k D u - P k B u
def err (k : ℕ) (B D : Body n) := sq (diff k B D)
def cross (k : ℕ) (B D : Body n) :=
  mixed k B D - mixed k B B + (mixed k D B - mixed k D D)

theorem support_cont (B : Body n) : Continuous (support B) :=
  continuous_iff_continuousAt.mpr fun u =>
    (B.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt

theorem P_cont (k : ℕ) (B : Body n) : Continuous (P k B) :=
  (continuous_pk k).comp B.continuous_radii

theorem diff_cont (k : ℕ) (B D : Body n) : Continuous (diff k B D) :=
  (P_cont k D).sub (P_cont k B)

theorem sq_nonneg' (f : Directions n → ℝ) : 0 ≤ sq f := integral_nonneg fun _ => sq_nonneg _

theorem err_nonneg (k : ℕ) (B D : Body n) : 0 ≤ err k B D := sq_nonneg' _

theorem err_symm (k : ℕ) (B D : Body n) : err k B D = err k D B := by
  simp only [err,diff,sq,sub_sq_comm (P k D _) (P k B _)]

theorem density_moment (hk : 0 < k) (hB : B.Strict) (z : Ambient n) :
    (∫ u : Directions n, ⟪z,u.val⟫ * P k B u ∂area n) = 0 := by
  classical
  let φ := fun x : Ambient n => if h : x ∈ sphere (0 : Ambient n) 1 then P k B ⟨x,h⟩ else 0
  have he : B.Solves k φ := fun u => by simp [φ,P]
  have h := first_moment hk hB he
  have hc : Continuous (fun u : Directions n => P k B u • u.val) :=
    (P_cont k B).smul continuous_subtypeVal
  have hi := hc.integrable_of_hasCompactSupport (μ := area n) (HasCompactSupport.of_compactSpace _)
  have hz : (∫ u : Directions n, P k B u • u.val ∂area n) = 0 := by simpa [φ] using h
  have hh := integral_inner (𝕜 := ℝ) hi z
  rw [hz,inner_zero_right] at hh
  simpa only [real_inner_smul_right,mul_comm (P k B _)] using hh

structure Bounded (k : ℕ) (c R : ℝ) (B : Body n) : Prop where
  strict : B.Strict
  size : ∀ u, support B u ∈ Icc c R
  density : ∀ u, P k B u ∈ Icc c R
  trace : ∀ u, P 1 B u ∈ Ioc 0 R

theorem excess (hk : 0 < k) (hkn : k ≤ n) (hc : 0 < c) (hR : 0 < R)
    (hB : Bounded k c R B) (hD : Bounded k c R D)
    (A : AFJ.Variation B D k) (G : AFJ.Variation D B k) (u : Directions n) :
    support B u * diff k B D u + c^2 * gap 1 (B.radii u) (D.radii u) ≤
      A.excess u + (R/c) * diff k B D u ^ 2 := by
  rw [AFJ.Variation.excess,A.left]
  apply lower hR hc (hB.size u) (hB.density u) (hD.density u)
    (gap_nonneg (hk.trans_le hkn) (hB.strict u) (hD.strict u)).1
  rw [AFJ.Variation.difference,A.mixed G,A.radial]
  unfold P
  have h := comparison hk hkn (hB.strict u) (hD.strict u)
    (transition_stochastic (A.N.frame u) (G.N.frame u))
  linarith only [h]

theorem trace_excess (hk : 0 < k) (hkn : k ≤ n) (hc : 0 < c) (hR : 0 < R)
    (hB : Bounded k c R B) (hD : Bounded k c R D)
    (A : AFJ.Variation B D k) (G : AFJ.Variation D B k) (u : Directions n) :
    c^2 / R^2 * diff 1 B D u ^ 2 + (support B u * diff k B D u + support D u * diff k D B u) ≤
      (A.excess u + G.excess u) + (2*(R/c)) * diff k B D u ^ 2 := by
  have h := trace_lower hc hR (hD.trace u) (hB.trace u)
  have hh := excess hk hkn hc hR hB hD A G u
  have hh' := excess hk hkn hc hR hD hB G A u
  rw [gap_base] at hh hh'
  have he : diff k D B u ^ 2 = diff k B D u ^ 2 := sub_sq_comm _ _
  rw [he] at hh'
  unfold diff P at *
  linarith only [hh,hh',h]

theorem int_diff (k : ℕ) (B D : Body n) :
    (∫ u, support B u * diff k B D u ∂area n) = mixed k B D - mixed k B B := by
  simp only [diff,mul_sub]
  exact integral_sub (integrable_cont _ ((support_cont B).mul (P_cont k D)))
    (integrable_cont _ ((support_cont B).mul (P_cont k B)))

theorem integrated (hk : 0 < k) (hkn : k ≤ n) (hc : 0 < c) (hR : 0 < R)
    (hB : Bounded k c R B) (hD : Bounded k c R D) :
    mixed k B D - mixed k B B ≤ k * (mixed k D B - mixed k B B) + (R/c)*err k B D ∧
    c^2/R^2 * err 1 B D ≤ ((k:ℝ)-1) * cross k B D + (2*(R/c))*err k B D := by
  have H := (Newton.stokes n).afj_data hk
  obtain ⟨A⟩ := H B D hB.strict hD.strict
  obtain ⟨G⟩ := H D B hD.strict hB.strict
  have hi : Integrable (fun u => support B u * diff k B D u) (area n) := integrable_cont (area n) ((support_cont B).mul (diff_cont k B D))
  have hj : Integrable (fun u => support D u * diff k D B u) (area n) := integrable_cont (area n) ((support_cont D).mul (diff_cont k D B))
  have he (m : ℕ) : Integrable (fun u => diff m B D u ^ 2) (area n) := integrable_cont (area n) ((diff_cont m B D).pow 2)
  have ha := integrable_cont (area n) A.excess_cont
  have hg := integrable_cont (area n) G.excess_cont
  have h₀ : (∫ u, A.excess u ∂area n) = k * mixed k D B - k * mixed k B B := A.integral_excess
  have h₁ : (∫ u, G.excess u ∂area n) = k * mixed k B D - k * mixed k D D := G.integral_excess
  constructor
  · have hm (u : Directions n) : support B u * diff k B D u ≤ A.excess u + (R/c)*diff k B D u ^ 2 :=
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
        (gap_nonneg (hk.trans_le hkn) (hB.strict u) (hD.strict u)).1)).trans
        (excess hk hkn hc hR hB hD A G u)
    have h := integral_mono hi (ha.add ((he k).const_mul (R/c))) hm
    simp only [Pi.add_apply] at h
    rw [int_diff,integral_add ha ((he k).const_mul _),integral_const_mul,h₀,←mul_sub] at h
    exact h
  · have hm := integral_mono (((he 1).const_mul (c^2/R^2)).add (hi.add hj))
      ((ha.add hg).add ((he k).const_mul (2*(R/c)))) (trace_excess hk hkn hc hR hB hD A G)
    simp only [Pi.add_apply] at hm
    have hi' : Integrable (fun u => support B u * diff k B D u + support D u * diff k D B u) (area n) := hi.add hj
    have ha' : Integrable (fun u => A.excess u + G.excess u) (area n) := ha.add hg
    rw [integral_add ((he 1).const_mul _) hi',integral_add hi hj,
      integral_add ha' ((he k).const_mul _),integral_add ha hg,
      integral_const_mul,integral_const_mul,int_diff,int_diff,h₀,h₁] at hm
    unfold cross err sq
    linarith only [hm]

end ChristoffelMinkowski.Spherical.Stability
