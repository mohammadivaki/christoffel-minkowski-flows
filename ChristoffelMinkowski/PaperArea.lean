module

public import ChristoffelMinkowski.PaperEmbeddings
public import ChristoffelMinkowski.SmoothArea
public import ChristoffelMinkowski.SurfaceNecessity

/-!
# Quermassintegrals of the embedded hypersurfaces

The Steiner normalization and the use of unnormalized elementary
symmetric polynomials differ by a binomial coefficient. We identify
the integral in (4.1) for the actual body enclosed by an embedding.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy

open ConvexBody Introduction
open scoped ENNReal

variable {n k : ℕ} {Y : C(Directions n, Ambient n)}

/-- The compact convex body enclosed by the embedding. -/
def bodyOf (h : InitialHypersurface Y) : ConvexBody (Ambient n) :=
  ⟨enclosed Y,Approximation.convex_body _,h.strictInitial.boundary.1,
    h.strictInitial.boundary.2.2.1.mono interior_subset⟩

theorem bodyOf_full (h : InitialHypersurface Y) : Full (bodyOf h) :=
  h.strictInitial.boundary.2.2.1

theorem bodyOf_support (h : InitialHypersurface Y) (u : Directions n) :
    (bodyOf h).innerSupportFun u.val = Embedding.support Y u := by
  have := directions_nonempty n
  obtain ⟨x,hx,he⟩ := (bodyOf h).exists_mem_inner_eq_innerSupportFun u.val
  obtain ⟨y,hy⟩ := (Embedding.support_max Y u).1
  have hm : Y y ∈ bodyOf h := fun v => (Embedding.support_max Y v).2 (mem_range_self y)
  exact le_antisymm (he.ge.trans (hx u)) (hy.ge.trans (inner_le_innerSupportFun _ hm))

theorem bodyOf_smooth (h : InitialHypersurface Y) :
    ContDiffOn ℝ ∞ (bodyOf h).innerSupportFun {0}ᶜ := by
  have hs := smooth_support (density_principal 1 h).1 h.strictInitial.injective
    h.strictInitial.immersion
  have he : (bodyOf h).innerSupportFun =
      fun x => ‖x‖ * extend (Embedding.support Y) (unit x) := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    have e := (bodyOf h).innerSupportFun_smul_of_nonneg (unit x) (norm_nonneg x)
    let u : Directions n := ⟨unit x,unit_mem hx⟩
    rw [Cone.norm_unit hx,bodyOf_support h u] at e
    change (bodyOf h).innerSupportFun x = ‖x‖ * extend (Embedding.support Y) u.val
    rw [extend_dir]
    exact e
  rw [he]
  intro x hx
  exact ((contDiffAt_norm ℝ hx).mul
    ((hs ⟨_,unit_mem hx⟩).comp (f := unit) _ (unit_smooth hx))).contDiffWithinAt

theorem bodyOf_prescribed (k : ℕ) (h : InitialHypersurface Y) :
    Prescribed k (fun u => (bodyOf h).innerSupportFun u.val) (density k Y) := by
  simp only [bodyOf_support]
  exact (density_principal k h).1

theorem areaOf (hkn : k ≤ n) (h : InitialHypersurface Y) :
    (n.choose k : ℝ≥0∞) • areaMeasure k (bodyOf h) =
      (area n).withDensity (fun u => ENNReal.ofReal (density k Y u)) := by
  have he := areaMeasure_scaled_of_prescribed (Nat.sub_le n k)
    ((bodyOf_smooth h).of_le (by simp)) (bodyOf_prescribed (n-(n-k)) h)
  simpa only [Nat.sub_sub_self hkn,Nat.choose_symm hkn] using he

theorem integral_density (hkn : k ≤ n) (h : InitialHypersurface Y) (f : Directions n → ℝ) :
    (∫ u, f u * density k Y u ∂area n) =
      (n.choose k : ℝ) * ∫ u, f u ∂areaMeasure k (bodyOf h) := by
  have hp (u) : 0 < density k Y u := by
    obtain ⟨r,hr,he⟩ := (density_principal k h).1 u
    exact (pk_pos hkn hr.1).trans_eq he
  have he := congrArg (fun μ : Measure (Directions n) => ∫ u, f u ∂μ) (areaOf hkn h)
  rw [integral_smul_measure, ENNReal.toReal_natCast,smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul (density_principal k h).2.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at he
  rw [he]
  exact integral_congr_ae (ae_of_all _ fun u => by
    simp only [ENNReal.toReal_ofReal (hp u).le,smul_eq_mul,mul_comm])

/-- The factor relating (4.1) to the Steiner coefficient Wₙ₋ₖ. -/
theorem quermass_identity (hkn : k ≤ n) (h : InitialHypersurface Y) :
    (∫ u, Embedding.support Y u * density k Y u ∂area n) =
      ((n:ℝ)+1) * (n.choose k : ℝ) * quermassintegralMixed (n-k) (bodyOf h) := by
  rw [integral_density hkn h,← mixedQuermassintegral_self,
    mixed_quermass_integral _ _ (Nat.sub_le n k),Nat.sub_sub_self hkn]
  simp only [bodyOf_support]
  field_simp

end ChristoffelMinkowski.Paper
