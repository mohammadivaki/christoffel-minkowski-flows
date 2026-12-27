module

public import ChristoffelMinkowski.SmoothAreaDiscriminant
public import ChristoffelMinkowski.SmoothAreaBody
public import ChristoffelMinkowski.Comparison

/-!
# Principal radii for a body of class $C^2_+$

We differentiate the homogeneous support function along a great circle.
The term from the acceleration is the negative support function, so the
restriction of the Euclidean Hessian to the tangent space is precisely
the radius form in (1.1). This identification is independent of the
choice of origin.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Introduction

open Spherical ConvexBody

variable {n k : ℕ}

namespace Area

open Homotopy

variable {K : ConvexBody (Ambient n)}

theorem hasRadius (hK : ContDiffOn ℝ 2 K.innerSupportFun {0}ᶜ)
    (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) :
    HasRadius u v ho (fun x => K.innerSupportFun x.val)
      ⟪tangentialHessian K.innerSupportFun u.val (tangentVector u v ho), tangentVector u v ho⟫ := by
  let c := fun t => (circle u v ho t).val
  let d := fun t => -Real.sin t • u.val + Real.cos t • v.val
  have hc : ∀ t, HasDerivAt c (d t) t := fun t =>
    ((Real.hasDerivAt_cos t).smul_const u.val).add ((Real.hasDerivAt_sin t).smul_const v.val)
  have hc₀ : c 0 = u.val := by simp [c, circle]
  have hd₀ : d 0 = v.val := by simp [d]
  have hd : HasDerivAt d (-u.val) 0 := by
    simpa [d] using! (((Real.hasDerivAt_sin 0).neg.smul_const u.val).add
      ((Real.hasDerivAt_cos 0).smul_const v.val))
  have hn (w : Directions n) : w.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have h (w : Directions n) : ContDiffAt ℝ 2 K.innerSupportFun w.val :=
    hK.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (hn w))
  refine ⟨fun t => ⟪gradient K.innerSupportFun (c t), d t⟫, ?_, ?_⟩
  · refine Eventually.of_forall fun t => ?_
    have ht := ((h (circle u v ho t)).differentiableAt (by simp)).hasFDerivAt
    exact (ht.comp_hasDerivAt t (hc t)).congr_deriv toDual_symm_apply.symm
  · have hg : DifferentiableAt ℝ (gradient K.innerSupportFun) (c 0) := by
      rw [hc₀]
      let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
      exact L.differentiableAt.comp u.val
        (((h u).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    refine ((hg.hasFDerivAt.comp_hasDerivAt 0 (hc 0)).inner ℝ hd).congr_deriv ?_
    have he := inner_gradient_self_eq hK (fun x _ hy => K.innerSupportFun_smul_of_nonneg x hy)
      (hn u)
    simp only [Function.comp_apply, hc₀, hd₀, inner_neg_right, he, sub_eq_add_neg,
      inner_tangentialHessian_eq, tangentVector]
    ring

/-- Positive principal radii in the sense of the support equation give
positive definiteness of the tangential Hessian. -/
theorem isC2Plus_of_prescribed (hK : ContDiffOn ℝ 2 K.innerSupportFun {0}ᶜ)
    {p : Directions n → ℝ} (hp : Prescribed k (fun x => K.innerSupportFun x.val) p) :
    K.IsC2Plus := by
  refine isC2Plus_iff.mpr ⟨hK, fun u w hw => ?_⟩
  let a := ‖w‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hw)
  have hn : ‖a • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let v : Directions n := ⟨(a • w).val, by rw [mem_sphere, dist_zero_right]; exact hn⟩
  have ho : ⟪u.val, v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (a • w).prop
  obtain ⟨r, ⟨hr, e, he⟩, _⟩ := hp u
  have ht := radius_unique (hasRadius hK u v ho) (he v ho)
  have hpos : 0 < ⟪tangentialHessian K.innerSupportFun u.val (a • w), a • w⟫ := by
    apply lt_of_lt_of_eq _ ht.symm
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hr i).le (sq_nonneg _))
    have hj : ∃ i, ⟪e i, a • w⟫ ≠ 0 := by
      by_contra! h
      have hz := e.sum_sq_inner_right (a • w)
      simp [hn, h] at hz
    obtain ⟨j, hj⟩ := hj
    exact ⟨j, Finset.mem_univ _, mul_pos (hr j) (sq_pos_of_ne_zero hj)⟩
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    inner_tangentialHessian_eq] at hpos
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos ha.le) ha.le

private theorem spectrum (hK : K.IsC2Plus) (u : Directions n) :
    ∃ (r : Fin n → ℝ) (e : OrthonormalBasis (Fin n) ℝ (Tangent u)),
      (∀ i, tangentialHessian K.innerSupportFun u.val (e i) = r i • e i) ∧
      PrincipalRadii (fun x => K.innerSupportFun x.val) u r := by
  let A := tangentialHessian K.innerSupportFun u.val
  have hs : A.IsSymmetric :=
    tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (norm_ne_zero_iff.mp (by simp))
  have hn : Module.finrank ℝ (Tangent u) = n := finrank_orth_span_sphere (Nat.succ_pos n) u
  let e := hs.eigenvectorBasis hn
  let r := hs.eigenvalues hn
  have he (i : Fin n) : A (e i) = r i • e i := hs.apply_eigenvectorBasis hn i
  refine ⟨r, e, he, ?_, e, fun v ho => ?_⟩
  · intro i
    have h : 0 < ⟪A (e i), e i⟫ := hK.tangentialHessian_pos u
      (norm_ne_zero_iff.mp (by rw [e.norm_eq_one]; exact one_ne_zero))
    rwa [he i, real_inner_smul_left, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, mul_one] at h
  · let w := tangentVector u v ho
    have hw : ⟪A w, w⟫ = ∑ i, r i * ⟪e i, w⟫ ^ 2 := by
      rw [← e.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs w (e i), he, real_inner_smul_right, real_inner_comm w (e i), sq, mul_assoc]
    rw [← hw]
    exact hasRadius (isC2Plus_iff.mp hK).1 u v ho

/-- The $k$ bodies and $n-k$ unit balls in the Steiner normalization. -/
def tuple (k : ℕ) (K : ConvexBody (Ambient n)) (i : Fin ((n + 1) - 1)) :=
  if i.val < k then K else closedUnitBall (Ambient n)

theorem smooth_tuple (hK : K.IsC2Plus) (k : ℕ) (i : Fin ((n + 1) - 1)) :
    (tuple k K i).IsC2Plus := by
  unfold tuple
  split
  · exact hK
  · exact isC2Plus_closedUnitBall (n+1)

/-- The normalized density in the mixed area formula. -/
def density (k : ℕ) (K : ConvexBody (Ambient n)) (u : Directions n) :=
  LinearMap.mixedDiscriminant (fun j => tangentialHessian
    (tuple k K (finCongr (finrank_orth_span_sphere (Nat.succ_pos n) u) j)).innerSupportFun u.val)

theorem continuous_density (hK : K.IsC2Plus) (k : ℕ) : Continuous (density k K) :=
  continuous_mixedDiscriminant_tangentialHessian (Nat.succ_pos n)
    (F := fun i => (tuple k K i).innerSupportFun)
    (fun i => (isC2Plus_iff.mp (smooth_tuple hK k i)).1)
    (fun i x _ hc => (tuple k K i).innerSupportFun_smul_of_nonneg x hc)

theorem density_eq (hkn : k ≤ n) (u : Directions n)
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (r : Fin n → ℝ)
    (he : ∀ i, tangentialHessian K.innerSupportFun u.val (e i) = r i • e i) :
    density k K u = pk k r / (n.choose k : ℝ) := by
  have hd : Module.finrank ℝ (Tangent u) = n := finrank_orth_span_sphere (Nat.succ_pos n) u
  have h := mixed hd hkn e.toBasis (tangentialHessian K.innerSupportFun u.val) r
    (by simpa only [OrthonormalBasis.coe_toBasis] using he)
  rw [density, ← h]
  congr 1
  funext j
  change tangentialHessian (if j.val < k then K else closedUnitBall (Ambient n)).innerSupportFun
    u.val = _
  by_cases hj : j.val < k
  · rw [ite_eq_left hj, ite_eq_left hj]
  · rw [ite_eq_right hj, ite_eq_right hj, tangentialHessian_closedUnitBall u]

theorem prescribed (hK : K.IsC2Plus) (hkn : k ≤ n) :
    Prescribed k (fun x => K.innerSupportFun x.val)
      (fun u => (n.choose k : ℝ) * density k K u) := by
  intro u
  obtain ⟨r, e, he, hr⟩ := spectrum hK u
  refine ⟨r, hr, ?_⟩
  dsimp only
  rw [density_eq hkn u e r he, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')]

theorem density_pos (hK : K.IsC2Plus) (hkn : k ≤ n) (u : Directions n) :
    0 < density k K u := by
  obtain ⟨r, e, he, hr⟩ := spectrum hK u
  rw [density_eq hkn u e r he]
  exact div_pos (pk_pos hkn hr.1) (Nat.cast_pos.mpr (Nat.choose_pos hkn))

theorem area_eq (hK : K.IsC2Plus) (k : ℕ) :
    areaMeasure k K = (area n).withDensity (fun u => ENNReal.ofReal (density k K u)) := by
  rw [areaMeasure_def]
  exact mixedAreaMeasure_eq_withDensity_of_isC2Plus (Nat.succ_pos n) (smooth_tuple hK k)

end Area
end ChristoffelMinkowski.Introduction

