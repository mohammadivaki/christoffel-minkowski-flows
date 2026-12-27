module

public import ChristoffelMinkowski.StabilitySpeed
public import ChristoffelMinkowski.NormalDrift
public import ChristoffelMinkowski.LabelLimit

/-!
# Limit of the Gauss maps in the initial parametrization

After the convergence in Section 6, differentiate the position in
inverse Gauss coordinates along the moving normal. Decay of the
normal speed makes the tangential motion of the normal integrable.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n}
    {X : C(Directions n, Ambient n)} {D : WeakLimit.Support (Ambient n) n}
    {ν : Directions n ≃ₜ Directions n}

theorem normal_limit (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial (W 0).X)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hl : Converges k φ W) :
    ∃ ν : Directions n ≃ₜ Directions n, SmoothOnSphere ν ∧ SmoothOnSphere ν.symm ∧
      ∀ m : ℕ, TendstoUniformlyOn
        (fun t => iteratedFDeriv ℝ m (fun x => ((W t).ν (directionOf x)).val))
        (iteratedFDeriv ℝ m (fun x => (ν (directionOf x)).val)) atTop
        (sphere (0 : Ambient n) 1) := by
  obtain ⟨G,⟨H⟩⟩ := Stability.orbit hk hkn hd hx hw
  obtain ⟨w,hs,he,hb⟩ := Stability.velocity_decay hk hkn hd hw G H
  obtain ⟨hn,V,hV,hdec,hode⟩ := normal_drift hk hkn hw hl hs he hb
  refine LabelFlow.label_limit (N := fun t => (W t).ν) ?_ hn hV hdec hode
  obtain ⟨B,_,hB,_⟩ := hl
  intro t ht
  have hh : range (B t).embedding =
      range (fun y => (1 : ℝ) • ((W t).X y - centroid (body (W t)))) := by
    simp only [one_smul]
    exact (hB t ht.le).2.symm
  obtain ⟨η,hη,_,hi,_⟩ :=
    smooth_normal_parameters (hB t ht.le).1 (hw t ht.le) zero_lt_one hh
  exact ⟨η,hη,hi⟩

end ChristoffelMinkowski.Spherical
