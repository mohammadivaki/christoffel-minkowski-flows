module

public import ChristoffelMinkowski.GuanMaError
public import ChristoffelMinkowski.Stokes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Guan–Ma full rank in the setting of Section 7

We prove the conclusion of [GM03, Theorem 1.2] for the smooth limit
support functions used in Corollary 1.2. We use the strong minimum
principle for the least principal radius, with the reciprocal root and
the Minkowski identities. This proof works directly on the support
Hessian. It avoids differentiating any ordered eigenvalue.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open Finset hiding diag
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Newton Homotopy Pinching Evolution

variable {n k : ℕ} {φ : Ambient n → ℝ} {B : WeakLimit.Support (Ambient n) n}

theorem scale_euler {x : Fin n → ℝ} (hk : 0 < k) (hx : 0 < pk k x) :
    scale k x * fderiv ℝ (pk k) x x = (pk k x) ^ (-(1 : ℝ) / k) := by
  have hd := (differentiable_pk k x).hasFDerivAt
  have he := hd.apply_self_eq_smul_of_eventuallyEq ((hasDerivAt_id' (1 : ℝ)).pow k)
    (Eventually.of_forall fun a => pk_scale k a x)
  simp only [one_pow,mul_one,smul_eq_mul] at he
  rw [scale,he,div_mul_cancel₀ _ (mul_pos (Nat.cast_pos.mpr hk) hx).ne']

namespace Parallel

theorem root_along (he : B.Solves k φ) (u : Directions n) (j : Fin n) (r : ℝ) :
    reciprocal k (pathMatrix B u j r) = Approximation.root k φ (point B u j r) := by
  rw [reciprocal,(principal B u j r).matrixPk_eq,he]
  rfl

theorem root_test (hk : 0 < k) (hp : ∀ u : Directions n, 0 < φ u.val)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (Approximation.root k φ) r)
    (he : B.Solves k φ) (u : Directions n) (j : Fin n) :
    (∑ i, fderiv ℝ (pk k) (B.radii u) (Pi.single i 1) *
        (second B u i j - B.radii u j)) ≤
      normalizedHessian k (B.radii u) (covariant B u j) (covariant B u j) := by
  have hx : 0 < pk k (B.radii u) := (hp u).trans_eq (he u).symm
  obtain ⟨r,hr,d,hd,hd'⟩ := hweak u (axis B u j) (perpendicular B u j)
  let A := pathMatrix B u j
  have he₁ : deriv (fun t => reciprocal k (A t)) =ᶠ[𝓝 (0 : ℝ)] d := by
    filter_upwards [hd] with t ht
    simp only [A,root_along he]
    exact ht.deriv
  have he₂ : twice (fun t => reciprocal k (A t)) = r - Approximation.root k φ u :=
    he₁.deriv_eq.trans hd'.deriv
  have ha : ContDiffAt ℝ ∞ A 0 := path_smooth B u j
  have ha₀ : A 0 = diag (B.radii u) := path_initial B u j
  have hf : ContDiffAt ℝ ∞ (reciprocal k) (A 0) := by rw [ha₀]; exact reciprocal_smooth hx
  have ha₁ : deriv A 0 = covariant B u j := (path_differential B u j).deriv
  have ha₂ : Newton.diagonal (deriv (deriv A) 0) = second B u j := by
    funext i
    exact twice_entry ha i i
  rw [twice_comp hf ha,ha₀,ha₁,reciprocal_derivative hx,ha₂] at he₂
  have he₃ : Approximation.root k φ u = scale k (B.radii u) *
      fderiv ℝ (pk k) (B.radii u) (B.radii u) := by
    rw [scale_euler hk hx,he]; rfl
  rw [he₃] at he₂
  have hw (i) : second B u i j - B.radii u j = second B u j i - B.radii u i := by
    unfold second
    linarith only [commutator B u j i]
  simp_rw [hw]
  have hsum := derivative_sum (fderiv ℝ (pk k) (B.radii u)) (second B u j - B.radii u)
  simp only [Pi.sub_apply] at hsum
  rw [← hsum]
  simp only [normalizedHessian,smul_apply,smul_eq_mul,map_sub]
  apply (le_inv_mul_iff₀ (scale_pos hk hx)).mpr
  linarith only [he₂,hr]

end Parallel

theorem least_radius_test (hk : 0 < k) (hkn : k ≤ n)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (Approximation.root k φ) r)
    (hs : ∀ u i, 0 ≤ B.radii u i) (he : B.Solves k φ) :
    LeastRadiusTest B k := by
  have had := admissible hp hs he
  obtain ⟨C,hC,herr⟩ := error_bound hk hkn had
  obtain ⟨a,b,ha,hb⟩ := ellipticity hk hs had
  have hbp : 0 ≤ b := by
    obtain ⟨u⟩ := directions_nonempty n
    have hh := hb u ⟨0,hk.trans_le hkn⟩
    exact ha.le.trans (hh.1.trans hh.2)
  refine ⟨C,(n : ℝ)*b,hC,by positivity,?_⟩
  intro u j hpos f hf hz hm
  let L := fun i => fderiv ℝ (pk k) (B.radii u) (Pi.single i 1)
  let Q := fun i => 2 * ∑ p ∈ univ.erase j, (covariant B u j i p)^2 / B.radii u p
  have h (i) : covariant B u j i j = deriv (f i) 0 := by
    rw [Parallel.interchange B u j i j]
    exact Barrier.first_at_contact (hf i) (hz i) (hm i)
  have he' := (Parallel.root_test hk hp hweak he u j).trans (herr u j hpos)
  simp_rw [h] at he'
  have him (i) : L i * twice (f i) ≤ L i * (Parallel.second B u i j - B.radii u j) -
      L i * Q i + b * B.radii u j := by
    have h₁ := mul_le_mul_of_nonneg_left (Parallel.variation B u j i hpos (hf i) (hz i) (hm i))
      (ha.le.trans (hb u i).1)
    have h₂ := mul_le_mul_of_nonneg_right (hb u i).2 (hs u j)
    unfold L Q
    linarith only [h₁,h₂]
  refine (sum_le_sum (s := Finset.univ) fun i _ => him i).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold L Q
  linarith only [he']

/-- The constant rank conclusion for the smooth support functions of §7. -/
theorem full_rank_smooth (hk : 0 < k) (hkn : k ≤ n)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (Approximation.root k φ) r)
    (hmink : Minkowski n) : WeakLimit.FullRank n k φ := by
  intro S hs he
  exact strict_of_test hk hkn hs (admissible hp hs he) hmink
    (least_radius_test hk hkn hp hweak hs he)

/-- The version of [GM03, Theorem 1.2] used in the proof of Corollary 1.2. -/
theorem constant_rank (hk : 0 < k) (hkn : k ≤ n)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (Approximation.root k φ) r) :
    WeakLimit.FullRank n k φ :=
  full_rank_smooth hk hkn hp hweak (minkowski_of_newton (Newton.stokes n).guanMa)

end ChristoffelMinkowski.GuanMa
