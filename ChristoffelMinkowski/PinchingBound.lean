module

public import ChristoffelMinkowski.OrderedSupport

/-!
# A single pinching constant on all time intervals

The anisotropy in (1.3) has a positive lower bound on the unit tangent
bundle. The initial curvature bounds and this lower bound determine
one pinching constant before we choose the end time.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Pinching
variable {n k : ℕ} {φ : Ambient n → ℝ}

theorem anisotropy_bounds (hn : 0 < n) (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (r : ℝ),
        Homotopy.HasRadius u v ho (Approximation.root k φ) r → r ∈ Icc a b := by
  let T : Set (Directions n × Directions n) := {p | ⟪p.1.val, p.2.val⟫ = 0}
  have hc : IsClosed T := isClosed_eq ((continuous_subtypeVal.comp continuous_fst).inner
    (continuous_subtypeVal.comp continuous_snd)) continuous_const
  have : CompactSpace T := isCompact_iff_compactSpace.mp hc.isCompact
  have : Nonempty T := by
    obtain ⟨u⟩ := directions_nonempty n
    obtain ⟨e, _⟩ := (principal_constant u zero_lt_one).2
    let i : Fin n := ⟨0, hn⟩
    let v : Directions n := ⟨e i, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
    exact ⟨⟨(u, v), Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop⟩⟩
  let f := fun y => φ y ^ (-(1 : ℝ) / k)
  have hf (u : Directions n) : ContDiffAt ℝ ∞ f u.val :=
    (hd.smooth u).rpow_const_of_ne (hd.positive u).ne'
  let Q : T → ℝ := fun p => WeakLimit.radius f p.val.1 p.val.2.val
  have hQ : Continuous Q := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hu : ContinuousAt (fun z : T => z.val.1.val) p :=
      (continuous_subtypeVal.comp continuous_subtypeVal.fst).continuousAt
    have hv : ContinuousAt (fun z : T => z.val.2.val) p :=
      (continuous_subtypeVal.comp continuous_subtypeVal.snd).continuousAt
    have hD := (hf p.val.1).fderiv_right (m := ∞) (by simp)
    have hDD := hD.fderiv_right (m := ∞) (by simp)
    exact ((((hDD.continuousAt.comp_of_eq hu rfl).clm_apply hv).clm_apply hv).sub
      ((hD.continuousAt.comp_of_eq hu rfl).clm_apply hu)).add
        ((hf p.val.1).continuousAt.comp_of_eq hu rfl)
  have hp (p : T) : 0 < Q p := by
    obtain ⟨r, hr, he⟩ := hd.strict p.val.1 p.val.2 p.prop
    exact hr.trans_eq (radius_unique he
      (WeakLimit.hasRadius_ambient _ _ p.prop (hf p.val.1)))
  obtain ⟨a, b, ha, hb, h⟩ := positive_bounds hQ hp
  refine ⟨a, b, ha, hb, fun u v ho r hr => ?_⟩
  rw [radius_unique hr (WeakLimit.hasRadius_ambient u v ho (hf u))]
  exact h ⟨(u, v), ho⟩

/-- Local geometric inputs to Proposition 3.1 in the normal coordinates
of the smooth family. The tensor maximum principle and Andrews's inequality
are required only on finite time intervals. -/
structure PinchingData (k : ℕ) (φ : Ambient n → ℝ)
    (B : ℝ → WeakLimit.Support (Ambient n) n) where
  A : ℝ → Directions n → Frame n
  curvatures : ∀ t, 0 ≤ t → ∀ u i, (A t u).κ i = ((B t).radii u i)⁻¹
  multiplier_eq : ∀ t, 0 ≤ t → ∀ u, (A t u).μ =
    multiplier (area n) k (fun v => pk k ((B t).radii v)) (fun v => φ v.val)
  smooth : ∀ T > 0, ContinuousOn
    (fun p : ℝ × Directions n × Fin n => (A p.1 p.2.1).κ p.2.2) (Ico 0 T ×ˢ univ)
  derivative : ∀ t > 0, ∀ u i, ∃ (v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
    Homotopy.HasRadius u v ho (Approximation.root k φ) ((A t u).f + (A t u).q i)
  maximum : ∀ T > 0, TensorMaximumPrinciple A T
  andrews : ∀ T > 0, AndrewsInequality A T

theorem PinchingData.bound {B : ℝ → WeakLimit.Support (Ambient n) n}
    (G : PinchingData k φ B) (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hs : ∀ t, 0 ≤ t → (B t).Strict) :
    ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → ∀ u i,
      ε * (∑ j, ((B t).radii u j)⁻¹) ≤ ((B t).radii u i)⁻¹ := by
  have hn := hk.trans_le hkn
  have := directions_nonempty n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hφ : Positive (fun u : Directions n => φ u.val) :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hd.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  have hκ (t : ℝ) (ht : 0 ≤ t) (u : Directions n) (i : Fin n) : 0 < (G.A t u).κ i :=
    (inv_pos.mpr (hs t ht u i)).trans_eq (G.curvatures t ht u i).symm
  have hc : Continuous (fun p : Directions n × Fin n => (G.A 0 p.1).κ p.2) :=
    (G.smooth 1 zero_lt_one).comp_continuous ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
      (fun p => ⟨⟨le_rfl, zero_lt_one⟩, mem_univ p⟩)
  obtain ⟨m, M, hm, hM, h₀⟩ := positive_bounds hc (fun p => hκ 0 le_rfl _ _)
  obtain ⟨a, b, ha, hb, hQ⟩ := anisotropy_bounds hn hd
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (div_pos hm (mul_pos hM hn'))
    (div_pos ha (mul_pos hb hn')))
  have he := (lt_div_iff₀ (mul_pos hb hn')).mp (lt_min_iff.mp hlt).2
  have hi (u) (i) : 0 < (G.A 0 u).S ε i := by
    apply sub_pos.mpr
    have hsum : (G.A 0 u).H ≤ M * n := by
      calc
        _ ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun j _ => (h₀ (u, j)).2
        _ = M * n := by simp [mul_comm]
    exact (mul_le_mul_of_nonneg_left hsum hε.le).trans_lt
      (((lt_div_iff₀ (mul_pos hM hn')).mp (lt_min_iff.mp hlt).1).trans_le (h₀ (u, i)).1)
  refine ⟨ε, hε, fun t ht u i => ?_⟩
  have hT : 0 < t + 1 := by positivity
  have h := preserve_pinching (G.smooth _ hT)
    (fun s hs u => Finset.sum_pos (fun j _ => hκ s hs.1.le u j) Finset.univ_nonempty)
    (fun s ht u => by
      rw [G.multiplier_eq _ ht.1.le]
      exact multiplier_pos (area n) k
        ⟨(continuous_pk k).comp (B s).continuous_radii, fun v => pk_pos hkn (hs s ht.1.le v)⟩ hφ)
    hb (fun s ht u j => by
      obtain ⟨v, ho, hr⟩ := G.derivative s ht.1 u j
      exact hQ u v ho _ hr) (G.maximum _ hT) (G.andrews _ hT) hε he hi
    t ⟨ht, lt_add_one _⟩ u i
  simpa only [Frame.H, G.curvatures t ht] using h.le

end ChristoffelMinkowski.Spherical
