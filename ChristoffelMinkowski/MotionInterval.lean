module

public import ChristoffelMinkowski.PaperLift
public import ChristoffelMinkowski.EndpointConvex

/-!
# The first time of loss of strict convexity in Remark 3.3
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy


variable {n k : ℕ} {φ : Directions n → ℝ} {Y : C(Directions n, Ambient n)}
  {X V : Motion n} {T : Time}

theorem continuous_time : Continuous time := by
  exact (continuous_id.max continuous_const).subtype_mk _

/-- All the components of a classical solution on the half-open interval.
The extension at the upper endpoint is used only for the position. -/
theorem SmoothMotion.lift_before (hx : SmoothMotion X) (hkn : k ≤ n)
    (hc : ∀ s < T, InitialHypersurface (X s))
    (he : ∀ s < T, EquationAt k φ X s) :
    ∃ W : ℝ → Slice n, motion W = X ∧ SmoothMotionAt W T.val ∧ SolvesOn k (radial φ) W 0 T.val := by
  obtain ⟨Z,hz⟩ := hx
  obtain ⟨W,hw,hs,h⟩ := lift_on hz (φ := φ) hkn (Iio T) hc
    (fun s ht => (he s ht).velocity hz)
  refine ⟨W,hw,hs _ T.prop,fun r hr => h r hr.1 ?_⟩
  apply Subtype.coe_lt_coe.mp
  rw [time_of_nonneg hr.1]
  exact hr.2

/-- At the first possible failure the equation has only been imposed
at earlier times. Proposition 3.1 and Lemma 5.3 preclude the failure. -/
theorem SmoothMotion.convexity_at (hx : SmoothMotion X) (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k (radial φ))
    (hi : InitialHypersurface (X (time 0)))
    (ho : IsOpen {s : Time | InitialHypersurface (X s)})
    (he : ∀ s < T, InitialHypersurface (X s) → EquationAt k φ X s) :
    InitialHypersurface (X T) := by
  by_contra hb
  let F : Set ℝ := Icc 0 T.val ∩ time ⁻¹' {s : Time | InitialHypersurface (X s)}ᶜ
  have hc : IsCompact F := isCompact_Icc.inter_right (ho.isClosed_compl.preimage continuous_time)
  have ht : T.val ∈ F := ⟨⟨T.prop,le_rfl⟩,by simpa only [mem_preimage,mem_compl_iff,
    mem_ofPred_eq,time_val] using hb⟩
  obtain ⟨r,⟨hr,hr'⟩,hm⟩ := hc.exists_isLeast ⟨T.val,ht⟩
  change ¬ InitialHypersurface (X (time r)) at hr'
  have hp : 0 < r := hr.1.lt_of_ne (by rintro rfl; exact hr' hi)
  have hu : time r ≤ T := Subtype.coe_le_coe.mp (by rw [time_of_nonneg hp.le]; exact hr.2)
  have ha (s : Time) (hs : s < time r) : InitialHypersurface (X s) := by
    by_contra h
    have hlt : s.val < r := by
      simpa only [time_of_nonneg hp.le] using Subtype.coe_lt_coe.mpr hs
    exact hlt.not_ge (hm (show s.val ∈ F from
      ⟨⟨s.prop,hlt.le.trans hr.2⟩,by simpa only [mem_preimage,mem_compl_iff,mem_ofPred_eq,time_val] using h⟩))
  obtain ⟨W,hw,hs,h⟩ := hx.lift_before hkn ha
    (fun s ht => he s (ht.trans_le hu) (ha s ht))
  have hz : 0 < (time r).val := by rwa [time_of_nonneg hp.le]
  have hlim := Spherical.remark_3_3 hk hkn hd hz h hs
  rw [← hw] at hr'
  exact hr' hlim

end ChristoffelMinkowski.Paper

