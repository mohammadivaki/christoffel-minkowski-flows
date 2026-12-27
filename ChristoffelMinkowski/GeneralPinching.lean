module

public import ChristoffelMinkowski.GeneralPinchingExamples
public import ChristoffelMinkowski.NewtonCodazzi

/-!
# Remark 3.2

The initial principal curvatures and the bounds of
$\bar\nabla^2 f+f\bar g$ on the unit tangent bundle determine the pinching
constant. The multiplier can be any nonnegative function of time. The
curvature function enters through ellipticity, the gradient inequality
of Andrews and the sign of its radial derivative minus its value.
The last difference is zero for every speed homogeneous of degree one.

As in Section 2, the derivatives of the anisotropy in the normal
coordinates refer to its extension homogeneous of degree zero.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Pinching Evolution

variable {n : ℕ} {X : Type*} {A : ℝ → X → Frame n} {t T : ℝ} {x : X}
    {f : Ambient n → ℝ} {ν : X → Directions n} {F : Entries n → ℝ}

namespace Anisotropy

/-- The unit tangent bundle of the sphere in ambient coordinates. -/
def bundle (n : ℕ) : Set (Directions n × Directions n) :=
  {p | ⟪p.1.val, p.2.val⟫ = 0}

instance compact_bundle (n : ℕ) : CompactSpace (bundle n) := by
  have hc : IsClosed (bundle n) := isClosed_eq ((continuous_subtypeVal.comp continuous_fst).inner
    (continuous_subtypeVal.comp continuous_snd)) continuous_const
  exact isCompact_iff_compactSpace.mp hc.isCompact

theorem nonempty_bundle (hn : 0 < n) : Nonempty (bundle n) := by
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨e, _⟩ := (principal_constant u zero_lt_one).2
  let i : Fin n := ⟨0, hn⟩
  let v : Directions n := ⟨e i, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
  exact ⟨⟨(u, v), Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop⟩⟩

/-- The support Hessian of $f$ on unit tangent vectors. -/
def Q (f : Ambient n → ℝ) (p : bundle n) :=
  Newton.form f p.val.1.val p.val.2.val p.val.2.val

theorem continuous_Q (hf : ∀ u : Directions n, ContDiffAt ℝ 2 f u.val) :
    Continuous (Q f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hu : ContinuousAt (fun z : bundle n => z.val.1.val) p :=
    (continuous_subtypeVal.comp continuous_subtypeVal.fst).continuousAt
  have hv : ContinuousAt (fun z : bundle n => z.val.2.val) p :=
    (continuous_subtypeVal.comp continuous_subtypeVal.snd).continuousAt
  have hD := (hf p.val.1).fderiv_right (m := 1) le_rfl
  have hDD := hD.fderiv_right (m := 0) le_rfl
  exact (((hDD.continuousAt.comp_of_eq hu rfl).clm_apply hv).clm_apply hv).add
    ((((hf p.val.1).continuousAt.comp_of_eq hu rfl).sub
      ((hD.continuousAt.comp_of_eq hu rfl).clm_apply hu)).mul (hv.inner hv))

theorem diagonal (P : GeneralCoordinates A t x F f (fun y => (ν y).val)) (i : Fin n) :
    (A t x).f + (A t x).q i ∈ Set.range (Q f) := by
  let v : Directions n := ⟨P.N.e i, by
    rw [mem_sphere, dist_zero_right]
    have hi := P.N.orthogonal i i
    rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at hi
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])⟩
  have ho : ⟪(ν x).val, v.val⟫ = 0 := by rw [P.normal]; exact P.N.tangent i
  refine ⟨⟨(ν x, v), ho⟩, ?_⟩
  simp only [Q, Newton.form, P.normal, P.gradient, P.hessian, v, P.N.radial,
    P.N.diagonal, P.value, P.N.orthogonal, ite_true, sub_zero, mul_one, add_comm]

end Anisotropy

/-- Remark 3.2 at the level of the tensor evolution. On any interval of
positive mean curvature, the same $\varepsilon$ works for every admissible
curvature function and every nonnegative time-dependent multiplier. -/
theorem remark_3_2 [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (hn : 0 < n) {κ₀ : X → Fin n → ℝ}
    (hc₀ : Continuous fun p : X × Fin n => κ₀ p.1 p.2)
    (hp₀ : ∀ x j, 0 < κ₀ x j)
    (hf : ∀ u : Directions n, ContDiffAt ℝ 2 f u.val)
    (hstrict : ∀ u v : Directions n, ⟪u.val, v.val⟫ = 0 →
      0 < Newton.form f u.val v.val v.val) :
    ∃ ε > 0, ∀ {T : ℝ} {A : ℝ → X → Frame n}
      {μ : ℝ → ℝ} {F : Entries n → ℝ} {ν : ℝ → X → Directions n},
      (∀ x, (A 0 x).κ = κ₀ x) →
      ContinuousOn (fun p : ℝ × X × Fin n => (A p.1 p.2.1).κ p.2.2)
        (Ico 0 T ×ˢ univ) →
      (∀ s ∈ Ioo 0 T, ∀ y, 0 < (A s y).H) →
      (∀ s ∈ Ioo 0 T, 0 ≤ μ s) →
      (∀ s ∈ Ioo 0 T, ∀ y, (A s y).μ = μ s) →
      AndrewsSpeed F →
      (∀ s ∈ Ioo 0 T, ∀ y, Nonempty
        (GeneralCoordinates A s y F f (fun z => (ν s z).val))) →
      ∀ t ∈ Ico 0 T, ∀ x i, ε * (A t x).H < (A t x).κ i := by
  have := Anisotropy.nonempty_bundle hn
  obtain ⟨ε, hε, h⟩ := uniform_pinching_nonneg hn hc₀ hp₀ (Anisotropy.continuous_Q hf)
    (fun p => hstrict _ _ p.prop)
  refine ⟨ε, hε, ?_⟩
  intro T A μ F ν hinit hc hH hμ hm hF hcoords
  obtain ⟨hev, hand⟩ := hF.applies (ν := fun s z => (ν s z).val)
    (fun s _ y => hf (ν s y)) hH hcoords
  refine h hinit hc hH (fun s hs y => (hμ s hs).trans_eq (hm s hs y).symm) ?_ hev hand
  intro s hs y i
  obtain ⟨P⟩ := hcoords s hs y
  exact Anisotropy.diagonal (ν := ν s) P i

end ChristoffelMinkowski.Spherical
