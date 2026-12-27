module

public import ChristoffelMinkowski.ZhangMetric
public import ChristoffelMinkowski.ZhangPolarNeighborhood

/-!
# Zhang's neighborhood theorem as quoted in Section 1
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

open ConvexBody

variable {K : ConvexBody (Ambient n)}

/-- In the metric of even Hölder functions a single open set covers
all the admissible data, with uniqueness in the symmetric class. -/
theorem zhang_6_8 (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hK : GaugeBoundary α K) (hp : Prescribes k K p) :
    ∃ N : Set (EvenData n α), IsOpen N ∧ (∃ z ∈ N, z.val = p) ∧
      ∀ q ∈ N, ∃! L : ConvexBody (Ambient n), GaugeBoundary α L ∧ Prescribes k L q.val := by
  have hb := (bodyClass_iff_gauge_boundary hα ha).mpr hK
  obtain ⟨he,_,hC⟩ := hb.density hk hkn hp
  refine ⟨realizable n k α,isOpen_realizable hk hkn hα ha,
    ⟨⟨p,he,hC⟩,⟨K,hb,hp⟩,rfl⟩,?_⟩
  rintro q ⟨L,hL,hq⟩
  refine ⟨L,⟨(bodyClass_iff_gauge_boundary hα ha).mp hL,hq⟩,?_⟩
  rintro M ⟨hM,hm⟩
  exact BodyClass.unique hk hkn ((bodyClass_iff_gauge_boundary hα ha).mpr hM) hL hm hq

end ChristoffelMinkowski.Zhang
