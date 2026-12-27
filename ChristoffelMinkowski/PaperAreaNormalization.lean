module

public import ChristoffelMinkowski.PaperArea
public import ChristoffelMinkowski.SurfaceNormalize
public import ChristoffelMinkowski.SurfaceScale

/-!
# Uniqueness for the two normalizations of the prescribed measure
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy


open Introduction ConvexBody
open scoped Pointwise ENNReal

variable {n k : ℕ} {φ : Directions n → ℝ} {K L : ConvexBody (Ambient n)}
    {a γ δ V : ℝ} {Y : C(Directions n, Ambient n)}

/-- The area measure in the convention of the first variation in
Section 1 for the unnormalized right hand side of (1.1). -/
def prescribedMeasure (k : ℕ) (φ : Directions n → ℝ) : Measure (Directions n) :=
  (area n).withDensity (fun u => ENNReal.ofReal (φ u / (n.choose k : ℝ)))

theorem centroid_vadd (hK : Full K) (z : Ambient n) :
    centroid ((z +ᵥ K : ConvexBody (Ambient n)) : Set (Ambient n)) =
      centroid (K : Set (Ambient n)) + z := by
  rw [coe_vadd]
  have he : z +ᵥ (K : Set (Ambient n)) = (fun x => x + z) '' (K : Set (Ambient n)) := by
    change (fun x => z + x) '' _ = _
    simp only [add_comm z]
  rw [he,centroid_translate K.isCompact hK]

theorem centered_unique (hk : 0 < k) (hkn : k ≤ n) (hK : Full K) (hL : Full L)
    (h₀ : centroid (K : Set (Ambient n)) = centroid (L : Set (Ambient n)))
    (h : areaMeasure k K = areaMeasure k L) : K = L := by
  have he : areaMeasure (n-(n-k)) K = areaMeasure (n-(n-k)) L := by
    rwa [Nat.sub_sub_self hkn]
  obtain ⟨z,rfl⟩ := solution_translate (i := n-k) (by omega) hK hL he
  rw [centroid_vadd hL] at h₀
  rw [add_eq_left.mp h₀,zero_vadd]

theorem measure_dilate (hkn : k ≤ n) (ha : 0 < a)
    (he : areaMeasure k K = prescribedMeasure k φ) :
    areaMeasure k (a • K) = prescribedMeasure k (fun u => a^k * φ u) := by
  have hh := area_measure_scale ha.le (Nat.sub_le n k) K
  rw [Nat.sub_sub_self hkn] at hh
  rw [hh,he,prescribedMeasure,prescribedMeasure,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext u
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (pow_nonneg ha.le k),mul_div_assoc]

/-- At fixed $W_{n-k}$ the coefficient in (6.6) and the body of
centroid zero are uniquely determined, even among Borel measure
solutions without an a priori smoothness assumption. -/
theorem unique_6_6 (hk : 0 < k) (hkn : k ≤ n) (hK : Full K) (hL : Full L)
    (h₀ : centroid (K : Set (Ambient n)) = centroid (L : Set (Ambient n)))
    (hw : quermassintegralMixed (n-k) K = quermassintegralMixed (n-k) L)
    (hg : 0 < γ) (hd : 0 < δ)
    (he : areaMeasure k K = prescribedMeasure k (fun u => γ * φ u))
    (hf : areaMeasure k L = prescribedMeasure k (fun u => δ * φ u)) :
    γ = δ ∧ K = L := by
  let a := (γ/δ) ^ (k : ℝ)⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hg hd) _
  have hp : a^k = γ/δ := Real.rpow_inv_natCast_pow (div_pos hg hd).le hk.ne'
  have heq : areaMeasure k K = areaMeasure k (a • L) := by
    rw [he,measure_dilate hkn ha hf,hp]
    congr 1
    funext u
    rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
  have hu : areaMeasure (n-(n-k)) K = areaMeasure (n-(n-k)) (a • L) := by
    rwa [Nat.sub_sub_self hkn]
  obtain ⟨z,hz⟩ := solution_translate (i := n-k) (by omega) hK (hL.smul ha) hu
  rw [hz,quermassintegralMixed_vadd,quermassintegralMixed_smul (by omega) ha.le] at hw
  have hl := quermassintegralMixed_pos_of_nonempty_interior (n-k) hL
  have h1 : a = 1 := by
    apply (pow_left_inj₀ ha.le zero_le_one (by omega : n+1-(n-k) ≠ 0)).mp
    rw [one_pow]
    exact (mul_eq_right₀ hl.ne').mp hw
  rw [h1,one_pow] at hp
  rw [h1,one_smul] at heq
  exact ⟨(div_eq_one_iff_eq hd.ne').mp hp.symm,centered_unique hk hkn hK hL h₀ heq⟩

end ChristoffelMinkowski.Paper

