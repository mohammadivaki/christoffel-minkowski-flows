module

public import ChristoffelMinkowski.QuarticComparison

/-!
# Nonnecessity of the Guan–Ma condition

The origin-symmetric quartic support furnishes a smooth example
in each dimension and degree. The strict inequality at three normals
persists in an open neighborhood of its density. Zhang's theorem
then applies to the whole neighborhood.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Paper.Quartic

open Spherical Homotopy TauCeti.PDE

variable {n k : ℕ} (a : Directions n)

/-- The solution in the inverse Gauss parametrization has a smooth boundary
and positive principal radii. -/
theorem solution (hk : 0 < k) (hkn : k ≤ n) :
    ∃ B : WeakLimit.Support (Ambient n) n,
      B.s = Paper.radial (support a) ∧ SmoothSolution k (Paper.radial (datum a k)) B := by
  choose r hr he using prescribed a hk hkn
  let B : WeakLimit.Support (Ambient n) n := {
    s := Paper.radial (support a)
    smooth := Paper.smooth_iff.mp (smooth_support a)
    positive := fun u => by rw [Paper.radial_val]; exact support_pos a u
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => by
      simp only [Paper.radial_val]
      exact ((hr u).reorder (Tuple.sort _)).2 }
  refine ⟨B,rfl,smooth_solution (fun u i => (hr u).1 _) ?_⟩
  intro u
  rw [Paper.radial_val]
  exact (pk_perm k (r u) (Tuple.sort _)).trans (he u)

variable {α : ℝ}

theorem continuous_value (u : Directions n) :
    Continuous (fun q : Zhang.EvenData n α => q.val u) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [NNReal.coe_one,one_mul,dist_eq_norm]
  exact (Zhang.EvenData.control p q).bound u

theorem neighborhood (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1) :
    ∃ U : Set (Zhang.EvenData n α), IsOpen U ∧ (∃ p ∈ U, p.val = datum a k) ∧
      ∀ q ∈ U, (∀ u, 0 < q.val u) ∧
        (∃! K : ConvexBody (Ambient n), Zhang.GaugeBoundary α K ∧ Zhang.Prescribes k K q.val) ∧
        ¬ ∃ L : Set (Ambient n), Support.IsSupport L (root k q.val) := by
  obtain ⟨K,hK,_,hp⟩ := body a hk hkn hα ha
  obtain ⟨N,hN,⟨q,hq,he⟩,h⟩ := Zhang.zhang_6_8 hk hkn hα ha hK hp
  obtain ⟨u,v,hs,hu,hv⟩ := pair a (hk.trans_le hkn)
  let A (w : Directions n) : Set (Zhang.EvenData n α) :=
    {p | (2:ℝ)^k * p.val a < p.val w}
  have ho (w) : IsOpen (A w) :=
    isOpen_lt (continuous_const.mul (continuous_value a)) (continuous_value w)
  have hc (w) (hw : ⟪a.val,w.val⟫ = 1/2) : q ∈ A w := by
    change (2:ℝ)^k * q.val a < q.val w
    rw [he]
    exact latitude a hk hkn hw
  refine ⟨N ∩ (A u ∩ A v),hN.inter ((ho u).inter (ho v)),
    ⟨q,⟨hq,hc u hu,hc v hv⟩,he⟩,?_⟩
  rintro p ⟨h₁,h₂,h₃⟩
  obtain ⟨L,hL,hp⟩ := (h p h₁).exists
  have hb := (Zhang.bodyClass_iff_gauge_boundary hα ha).mpr hL
  have hpos := (hb.density hk hkn hp).2.1
  exact ⟨hpos,h p h₁,no_support a hk (hpos a) hs h₂ h₃⟩

end ChristoffelMinkowski.Paper.Quartic

namespace ChristoffelMinkowski.Paper

open Spherical

variable {n k : ℕ} {α : ℝ}

/-- The inequality in Corollary 1.2 is not necessary for a smooth
solution. The same obstruction to convexity of the reciprocal root
holds in an open set of admissible even data. -/
theorem guan_ma_not_necessary (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1) :
    ∃ (φ s : Directions n → ℝ) (B : WeakLimit.Support (Ambient n) n),
      Smooth φ ∧ (∀ u, 0 < φ u) ∧ Function.Even φ ∧
      (∫ u : Directions n, φ u • u.val ∂area n) = 0 ∧
      Smooth s ∧ Function.Even s ∧ B.s = radial s ∧
      SmoothSolution k (radial φ) B ∧ Prescribed k s φ ∧
      (∃ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), radius (root k φ) u v ho < 0) ∧
      ∃ U : Set (Zhang.EvenData n α), IsOpen U ∧ (∃ p ∈ U, p.val = φ) ∧
        ∀ q ∈ U, (∀ u, 0 < q.val u) ∧
          (∃! K : ConvexBody (Ambient n), Zhang.GaugeBoundary α K ∧ Zhang.Prescribes k K q.val) ∧
          ¬ ∃ L : Set (Ambient n), Support.IsSupport L (root k q.val) := by
  obtain ⟨a⟩ := directions_nonempty n
  obtain ⟨B,hB,h⟩ := Quartic.solution a hk hkn
  have he := Quartic.fails a hk hkn
  push Not at he
  exact ⟨Quartic.datum a k,Quartic.support a,B,Quartic.smooth_datum a k,Quartic.datum_pos a hk hkn,
    Zhang.P_even k (Quartic.regular a),Quartic.moment a k,Quartic.smooth_support a,
    Quartic.even_support a,hB,h,Quartic.prescribed a hk hkn,he,Quartic.neighborhood a hk hkn hα ha⟩

end ChristoffelMinkowski.Paper

