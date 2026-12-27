module

public import ChristoffelMinkowski.NormalDriftField
public import ChristoffelMinkowski.LabelLimitEstimates

/-!
# Exponential decay of the motion of the normals

We use the centered convergence of Section 6 to bound derivatives of the
coefficient in the equation for the normal. For each fixed order its
product with the differential of the speed has exponential decay. This
argument applies to the original labels without any time-dependent
change in the parametrization.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.NormalDrift

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ}
  {w : ℝ → Ambient n → ℝ} {B D : WeakLimit.Support (Ambient n) n}

theorem scalar_bounds (hb : ∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
    ∀ u : Directions n, ‖iteratedFDeriv ℝ j (w t) u.val‖ ≤ A * Real.exp (-c * t))
    (m : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop, ∀ j ≤ m, ∀ u : Directions n,
      ‖iteratedFDeriv ℝ j (w t) u.val‖ ≤ A * Real.exp (-c * t) := by
  induction m with
  | zero =>
    obtain ⟨c,A,hc,ha,h⟩ := hb 0
    refine ⟨c,A,hc,ha,?_⟩
    filter_upwards [h] with t ht j hj
    exact (Nat.eq_zero_of_le_zero hj).symm ▸ ht
  | succ m ih =>
    obtain ⟨c,A,hc,ha,h⟩ := ih
    obtain ⟨d,C,hd,hC,h'⟩ := hb (m+1)
    refine ⟨min c d,max A C,lt_min hc hd,lt_max_of_lt_left ha,?_⟩
    filter_upwards [h,h',eventually_ge_atTop 0] with t ht ht' ht₀ j hj u
    rcases hj.eq_or_lt with rfl | hj'
    · exact (ht' u).trans (LabelFlow.Decay.weaken ht₀ hC.le (le_max_right _ _) (min_le_right _ _))
    exact (ht j (Nat.le_of_lt_succ hj') u).trans
      (LabelFlow.Decay.weaken ht₀ ha.le (le_max_left _ _) (min_le_left _ _))

theorem gauss_bounds {P : ℝ → WeakLimit.Support (Ambient n) n}
    (hlim : ∀ j : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ j (P t).gauss)
      (iteratedFDeriv ℝ j D.gauss) atTop (sphere (0 : Ambient n) 1)) (m : ℕ) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∀ j ≤ m, ∀ u : Directions n,
      ‖iteratedFDeriv ℝ j (P t).gauss u.val‖ ≤ C := by
  have hd : JetBound (sphere (0 : Ambient n) 1) (fun _ : Unit => D.gauss) m :=
    JetBound.fixed (isCompact_sphere _ _) Subset.rfl (fun x hx => D.gauss_smooth ⟨x,hx⟩)
  obtain ⟨C,_,hb⟩ := hd.uniform
  have hv : ∀ᶠ t in atTop, ∀ j : Iic m, ∀ u : Directions n,
      dist (iteratedFDeriv ℝ j.val D.gauss u.val)
        (iteratedFDeriv ℝ j.val (P t).gauss u.val) < 1 := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim j.val) 1 one_pos] with t ht u
    exact ht _ u.prop
  refine ⟨1+C,?_⟩
  filter_upwards [hv] with t ht j hj u
  have h := (ht ⟨j,hj⟩ u).le
  rw [dist_comm,dist_eq_norm] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h (hb j hj () _ u.prop))

theorem rescale {b A c t : ℝ} :
    Real.exp (c * t) * b ≤ A ↔ b ≤ A * Real.exp (-c * t) := by
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]

/-- At each derivative order rescale the speed by the reciprocal of a
common exponential factor before estimating the composition. -/
theorem field_decay {P : ℝ → WeakLimit.Support (Ambient n) n}
    (hp : ∀ t > 0, (P t).Strict) (hD : D.Strict)
    (hlim : ∀ j : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ j (P t).gauss)
      (iteratedFDeriv ℝ j D.gauss) atTop (sphere (0 : Ambient n) 1))
    (hs : ∀ t > 0, ∀ u : Directions n, ContDiffAt ℝ ∞ (w t) u.val)
    (hb : ∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      ∀ u : Directions n, ‖iteratedFDeriv ℝ j (w t) u.val‖ ≤ A * Real.exp (-c * t))
    (m : ℕ) : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      ∀ u : Directions n, ‖iteratedFDeriv ℝ m (field (P t) (w t)) u.val‖ ≤
        A * Real.exp (-c * t) := by
  obtain ⟨K,hK,hi,hmap⟩ := compact_data hD (hlim 1)
  obtain ⟨c,A,hc,_,hb'⟩ := scalar_bounds hb (m+1)
  obtain ⟨C,hC⟩ := gauss_bounds hlim (m+1)
  let S := sphere (0 : Ambient n) 1
  let T := {t : ℝ | 0 < t ∧ MapsTo (data (P t)) S K ∧
    (∀ j ≤ m+1, ∀ u : Directions n,
      ‖iteratedFDeriv ℝ j (w t) u.val‖ ≤ A * Real.exp (-c * t)) ∧
    (∀ j ≤ m+1, ∀ u : Directions n, ‖iteratedFDeriv ℝ j (P t).gauss u.val‖ ≤ C)}
  have hT : ∀ᶠ t in atTop, t ∈ T := by
    filter_upwards [eventually_gt_atTop 0,hmap,hb',hC] with t h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  have hP : JetBound S (fun t : T => (P t).gauss) (m+1) :=
    ⟨fun t x hx => (P t).gauss_smooth ⟨x,hx⟩,fun j hj =>
      ⟨C,fun t x hx => t.prop.2.2.2 j hj ⟨x,hx⟩⟩⟩
  have hf : JetBound S (fun t : T => Real.exp (c * t.val) • w t) (m+1) := by
    refine ⟨fun t x hx => (hs t t.prop.1 ⟨x,hx⟩).const_smul (Real.exp (c * t.val)),fun j hj => ⟨A,?_⟩⟩
    intro t x hx
    rw [iteratedFDeriv_const_smul_apply ((hs t t.prop.1 ⟨x,hx⟩).of_le (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),rescale]
    exact t.prop.2.2.1 j hj ⟨x,hx⟩
  have hV := field_bound (P := fun t : T => P t) hK hi (fun t => t.prop.2.1) hP hf
  obtain ⟨R,hR,hr⟩ := hV.uniform
  refine ⟨c,R,hc,one_pos.trans_le hR,?_⟩
  filter_upwards [hT] with t ht u
  have h := hr m le_rfl ⟨t,ht⟩ _ u.prop
  have hsm := smooth_field (hp t ht.1) u (hs t ht.1 u)
  rw [field_smul,iteratedFDeriv_const_smul_apply' (hsm.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),rescale] at h
  exact h

end ChristoffelMinkowski.Spherical.NormalDrift

namespace ChristoffelMinkowski.Spherical

open Continuation NormalDrift

/-- In the original parametrization the outward normal solves a
nonautonomous equation on the sphere. Exponential decay of all spatial
derivatives of the speed gives the same conclusion for its vector field,
with the constants allowed to depend on the order. -/
theorem normal_drift {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ}
    {w : ℝ → Ambient n → ℝ} (_hk : 0 < k) (hkn : k ≤ n)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hlim : Converges k φ W)
    (hs : ∀ t > 0, ∀ y : Directions n, ContDiffAt ℝ ∞ (w t) y.val)
    (he : ∀ t > 0, ∀ y : Directions n,
      w t y.val = speed (area n) k (W t).p (fun v => φ v.val) y)
    (hb : ∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      ∀ y : Directions n, ‖iteratedFDeriv ℝ j (w t) y.val‖ ≤ A * Real.exp (-c * t)) :
    (∀ t > 0, ∀ u : Directions n,
      ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => ((W p.1).ν (directionOf p.2)).val)
        (t,u.val)) ∧
    ∃ V : ℝ → Ambient n → Ambient n,
      (∀ t > 0, ∀ u : Directions n, ContDiffAt ℝ ∞ (V t) u.val) ∧
      (∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
        ∀ u : Directions n, ‖iteratedFDeriv ℝ j (V t) u.val‖ ≤ A * Real.exp (-c * t)) ∧
      (∀ t > 0, ∀ y, HasDerivAt (fun s => ((W s).ν y).val) (V t ((W t).ν y).val) t) := by
  obtain ⟨P,D,hP,hD,_,hG,_⟩ := hlim
  have hp (t : ℝ) (ht : 0 < t) := (hP t ht.le).1
  refine ⟨fun _ ht => smooth_normal hw ht,fun t => field (P t) (w t),
    fun t ht u => smooth_field (hp t ht) u (hs t ht u),
    field_decay hp hD hG hs hb,?_⟩
  exact fun t ht => equation hkn hw ht (hp t ht) (hP t ht.le).2 (hs t ht) (he t ht)

end ChristoffelMinkowski.Spherical

