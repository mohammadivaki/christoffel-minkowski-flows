module

public import ChristoffelMinkowski.SpeedRegularitySpatial

/-!
# Time regularity of the rate and spatial regularity of the normal speed

At a fixed time we translate the support path by the centroid at that
time. The area density is unchanged. The differential of the density
therefore acts at a point of the centered orbit, where it is bounded
by compactness. Its argument is the original normal speed, which has
uniform bounds through order two.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {A : SupportSpace E n k}

namespace SpeedRegularity

theorem derivative_value (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (F : SupportPath A W) (t : Time)
    (x : Directions n) :
    A.S (deriv F.x t) x = speed (area n) k (W t).p (fun v => φ v.val) x := by
  obtain ⟨v,hv,he⟩ := ((F.translated hkn hd hw).flow t t.prop).motion
  rw [hv.deriv,he,F.density t.prop (hw _ t.prop)]

theorem extended_derivative (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (F : SupportPath A W) (H : A.Bounds F.orbit) :
    JetBound (tube n) (fun t : Time => Spherical.extend (A.S (deriv F.x t))) 2 := by
  have hn : JetBound (tube n) (fun (_ : Time) (x : Ambient n) => ‖x‖) 2 :=
    tube_fixed (fun _ hx => contDiffAt_norm ℝ hx) 2
  have h := (hn.pair (velocity_bounds hkn hd hw F H 2)).smooth_comp
    (show ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1 * z.2) from contDiff_fst.mul contDiff_snd)
  apply h.congr (tube_open n)
  intro t x hx
  rw [Spherical.extend,dite_eq_right (tube_ne hx),derivative_value hkn hd hw F]
  simp only [velocity,directionOf,dite_eq_right (tube_ne hx),unit]

theorem derivative_bound (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (F : SupportPath A W) (H : A.Bounds F.orbit) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → ‖deriv F.x t‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := (extended_derivative hkn hd hw F H).uniform
  have hB' := zero_lt_one.trans_le hB
  have hz : Spherical.extend (0 : C(Directions n,ℝ)) = 0 := by
    funext x
    obtain ⟨a,u,he⟩ := extend_eval x
    simp [he]
  refine ⟨B,hB',fun t ht => ?_⟩
  rw [← dist_zero_right]
  apply A.norm_bound _ _ B hB'
  intro j hj x
  rw [map_zero,hz,iteratedFDeriv_zero,Pi.zero_apply,dist_zero_right]
  exact h j hj ⟨t,ht⟩ _ (tube_sphere n x.prop)

theorem density_derivative (hP : ContDiff ℝ ∞ A.P) (F : SupportPath A W) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun r => A.P (F.x r)) (fderiv ℝ A.P (F.z t) (deriv F.x t)) t := by
  let c := -centroid (A.J (F.x t))
  have he (r) : A.P (F.x r) = A.P (F.x r + A.L c) := (A.invariant _ _).symm
  have hv := (F.path t ht).hasDerivAt.add_const (A.L c)
  have hp := ((hP.differentiable (by simp) (F.x t + A.L c)).hasFDerivAt).comp_hasDerivAt t hv
  exact hp.congr_of_eventuallyEq (Eventually.of_forall he)

theorem density_lip (hP : ContDiff ℝ ∞ A.P) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t)
    (F : SupportPath A W) (H : A.Bounds F.orbit) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ∀ r : ℝ, 0 ≤ r →
      dist (W t).p (W r).p ≤ B * |t-r| := by
  obtain ⟨B,hB,hv⟩ := derivative_bound hkn hd hw F H
  obtain ⟨M,hM⟩ := (compact_orbit F H).exists_bound_of_continuousOn
    (hP.continuous_fderiv (by simp)).continuousOn
  let V := fun t => fderiv ℝ A.P (F.z t) (deriv F.x t)
  have hr (t) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (fun r => A.P (F.x r)) (V t) (Ici 0) t :=
    (density_derivative hP F t ht).hasDerivWithinAt
  have hb (t) (ht : t ∈ Ici (0:ℝ)) : ‖V t‖ ≤ |M| * B :=
    ((fderiv ℝ A.P (F.z t)).le_opNorm _).trans
      (mul_le_mul ((hM _ (subset_closure (F.mem_orbit ht))).trans (le_abs_self _))
        (hv _ ht) (norm_nonneg _) (abs_nonneg _))
  refine ⟨|M| * B,by positivity,fun t ht r hr' => ?_⟩
  rw [← F.density ht (hw t ht),← F.density hr' (hw r hr'),dist_eq_norm,← Real.norm_eq_abs]
  exact (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hr hb hr' ht

theorem time_lip (hP : ContDiff ℝ ∞ A.P) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t)
    (F : SupportPath A W) (H : A.Bounds F.orbit) :
    ∃ L : ℝ, 0 < L ∧ ∀ t > 0, ∀ r > 0,
      |rate (area n) k (W t).p (fun u => φ u.val) -
        rate (area n) k (W r).p (fun u => φ u.val)| ≤ L * |t-r| := by
  have := directions_nonempty n
  obtain ⟨B,hB,h⟩ := density_lip hP hkn hd hw F H
  obtain ⟨M,hM⟩ := rate_lip (area n) (compact_densities F H) (positive_densities hkn F H)
    (positive_data hd) k
  refine ⟨M * B + 1,by positivity,fun t ht r hr => ?_⟩
  have hh := hM.dist_le_mul _ (density_mem F ht.le (hw _ ht.le))
    _ (density_mem F hr.le (hw _ hr.le))
  rw [← Real.dist_eq]
  refine hh.trans ((mul_le_mul_of_nonneg_left (h t ht.le r hr.le) M.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)

end SpeedRegularity

open SpeedRegularity

theorem speed_regularity (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (F : SupportPath (Space.model n k hk) W)
    (H : (Space.model n k hk).Bounds F.orbit) :
    (∃ L : ℝ, 0 < L ∧ ∀ t > 0, ∀ r > 0,
      |rate (area n) k (W t).p (fun u => φ u.val) -
        rate (area n) k (W r).p (fun u => φ u.val)| ≤ L * |t-r|) ∧
    ∃ w : ℝ → Ambient n → ℝ,
      (∀ t > 0, ∀ u : Directions n,
        w t u.val = speed (area n) k (W t).p (fun v => φ v.val) u) ∧
      (∀ t > 0, ∀ x ∈ Continuation.tube n, ContDiffAt ℝ ∞ (w t) x) ∧
      (∀ t > 0, ∀ x ∈ Continuation.tube n, w t x = w t (directionOf x).val) ∧
      (∀ j : ℕ, ∃ A : ℝ, ∀ᶠ t in atTop, ∀ x ∈ Continuation.tube n,
        ‖iteratedFDeriv ℝ j (w t) x‖ ≤ A) := by
  have hh := velocity_bounds hkn hd hw F H
  refine ⟨time_lip (Space.contDiff_P n k) hkn hd hw F H,velocity k φ W,
    fun t _ => velocity_value _ _ _ t,fun t ht => (hh 0).smooth ⟨t,ht.le⟩,?_,?_⟩
  · intro t _ x _
    rw [velocity_value]
    rfl
  · intro j
    obtain ⟨A,hA⟩ := (hh j).bound j le_rfl
    exact ⟨A,(eventually_ge_atTop (0:ℝ)).mono fun t ht => hA ⟨t,ht⟩⟩

end ChristoffelMinkowski.Spherical

