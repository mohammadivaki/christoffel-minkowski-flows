module

public import ChristoffelMinkowski.BellmanCompact

/-!
# Variation of the lower order factors

We use the first jet representation of the anisotropy and the
reciprocal cosine. Uniform Lipschitz bounds on these factors control
the forcing and the derivative of v in the integral on page 2388.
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


variable {C K M L : ℝ} {I : Set ℝ}

def weight (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (z : Ambient n)
    (t : ℝ) (u : Directions n) := φ (outer W z t u) ^ (-(1 : ℝ) / k)

def along (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (e : Basis n) (y : Directions n)
    (i : Fin n) (r : ℝ) := factor W z t (shifted (map e) y i r)

theorem lower_identity (g : Geometry k φ P W z t) (u : Directions n) :
    FirstOrder.lower k φ (FirstOrder.coords (radius W z t) u.val) =
      (weight k φ W z t u,factor W z t u) := by
  change FirstOrder.lower k φ (dataAt (radius W z t) u).1 = _
  rw [FirstOrder.lower,Shape.normal_at g.regular u g.radii]
  rfl

theorem shift_smooth (he : Newton.Frame y.val (e y)) (i : Fin n) :
    ContDiff ℝ ∞ (fun r => (shifted (map e) y i r).val) := by
  let p := fun r : ℝ => point e y (r • Continuation.direction i)
  have heq : (fun r => (shifted (map e) y i r).val) = unit ∘ p := by
    funext r
    rw [shifted,map,directionOf,dite_eq_right (point_ne he _)]
    rfl
  rw [heq]
  refine contDiff_iff_contDiffAt.mpr fun r =>
    (unit_smooth (point_ne he _)).comp (f := p) r ?_
  unfold p point
  fun_prop

theorem along_smooth (hd : WeakLimit.StrictData (area n) k φ)
    (g : Geometry k φ P W z t) (he : Newton.Frame y.val (e y)) (i : Fin n) :
    ContDiff ℝ ∞ (along W z t e y i) := by
  let f := radius W z t
  let u := fun r => shifted (map e) y i r
  let p := fun r => FirstOrder.coords f (u r).val
  have heq : along W z t e y i = fun r => (FirstOrder.lower k φ (p r)).2 := by
    funext r
    exact congrArg Prod.snd (lower_identity g (u r)).symm
  rw [heq]
  refine contDiff_iff_contDiffAt.mpr fun r => ContDiffAt.snd ?_
  have h₀ : ContDiffAt ℝ ∞ f (u r).val := g.regular.spatial _
  have hp : ContDiffAt ℝ ∞ p r := by
    have hu : ContDiffAt ℝ ∞ (fun s => (u s).val) r := (shift_smooth he i).contDiffAt
    exact hu.prodMk ((h₀.comp (g := f) r hu).prodMk ((h₀.fderiv_right (m := ∞) (by simp)).comp (g := fderiv ℝ f) r hu))
  have hs : ContDiffAt ℝ ∞ (FirstOrder.lower k φ) (p r) :=
    FirstOrder.lower_smooth hd (u r).prop (g.regular.positive _)
  exact hs.comp r hp

structure Factors (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (z : Ambient n)
    (t M K : ℝ) : Prop where
  bound_nonneg : 0 ≤ M
  nonneg : 0 ≤ K
  bound : ∀ u, |weight k φ W z t u| ≤ M ∧ |factor W z t u| ≤ M
  lipschitz : ∀ u v, dist (weight k φ W z t u) (weight k φ W z t v) ≤ K * dist u v ∧
    dist (factor W z t u) (factor W z t v) ≤ K * dist u v

theorem exists_factors (hd : WeakLimit.StrictData (area n) k φ)
    (P : Continuation.Bounds) (C : ℝ) (hl : 0 ≤ L) :
    ∃ M K, ∀ {W : ℝ → Slice n} {z : Ambient n} {t : ℝ}, Geometry k φ P W z t →
      (∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C) →
      coordsBound W z t L → Factors k φ W z t M K := by
  obtain ⟨K,hK,M,hM,hb,hs⟩ := FirstOrder.lower_lipschitz hd P C
  have hk := zero_le_one.trans hK
  refine ⟨M,K*L,?_⟩
  intro W z t g hj hh
  have hm (u : Directions n) : FirstOrder.coords (radius W z t) u.val ∈ FirstOrder.jets n P C :=
    (hj u).1
  refine ⟨hM,mul_nonneg hk hl,fun u => ?_,fun u v => ?_⟩
  · have h := hb _ (hm u)
    rwa [lower_identity g,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
  · have h := (hs _ (hm u) _ (hm v)).trans (mul_le_mul_of_nonneg_left (hh u v) hk)
    rwa [lower_identity g,lower_identity g,Prod.dist_eq,max_le_iff,← mul_assoc] at h

theorem Factors.along_deriv (b : Factors k φ W z t M K)
    (he : Newton.Frame y.val (e y)) (i : Fin n) (r : ℝ) :
    |deriv (along W z t e y i) r| ≤ K * 2 := by
  rw [← Real.norm_eq_abs]
  refine norm_deriv_le_of_lip' (mul_nonneg b.nonneg zero_le_two) (Eventually.of_forall fun s => ?_)
  rw [← dist_eq_norm,← dist_eq_norm,mul_assoc]
  exact (b.lipschitz _ _).2.trans (mul_le_mul_of_nonneg_left (map_dist he i s r) b.nonneg)

theorem Factors.product (b : Factors k φ W z t M K) (u v : Directions n) :
    |weight k φ W z t u * factor W z t u - weight k φ W z t v * factor W z t v| ≤
      (M * K + M * K) * dist u v := by
  obtain ⟨h₁,h₂⟩ := b.lipschitz u v
  rw [Real.dist_eq] at h₁ h₂
  rw [show ∀ a b c d : ℝ, a*b-c*d = a*(b-d) + d*(a-c) by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul (b.bound u).1 h₂ (abs_nonneg _) b.bound_nonneg)
    (mul_le_mul (b.bound v).2 h₁ (abs_nonneg _) b.bound_nonneg)

theorem Factors.quotient_bound {τ : ℝ} (b : Factors k φ W z t M K)
    (he : Newton.Frame y.val (e y)) (i : Fin n) (ht : 0 < |τ|) :
    |(weight k φ W z t (shifted (map e) y i τ) * along W z t e y i (1 * τ) -
      weight k φ W z t y * along W z t e y i (0 * τ)) / τ| ≤ (M * K + M * K) * 2 := by
  simp only [one_mul,zero_mul,along,shifted_zero]
  rw [abs_div,div_le_iff₀ ht,mul_assoc]
  have h := mul_nonneg b.bound_nonneg b.nonneg
  exact (b.product _ _).trans (mul_le_mul_of_nonneg_left (near_center he i τ) (add_nonneg h h))

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
