module

public import ChristoffelMinkowski.SupportModel
public import ChristoffelMinkowski.Centered
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Necessary conditions in the regular Christoffel–Minkowski problem

Translation leaves the area density unchanged. The linearization therefore
annihilates linear functions, and its symmetry and Euler's identity imply
(1.2). For the measure with this density we also obtain (1.6) and (1.7).
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {B : WeakLimit.Support (Ambient n) n}

/-- The homogeneous extension of the restriction of a smooth function is
smooth near each unit vector. -/
theorem extend_smooth_of_smooth {s : C(Directions n, ℝ)} {g : Ambient n → ℝ}
    (hg : Newton.Smooth g) (hs : ∀ u : Directions n, s u = g u.val) :
    Newton.Smooth (extend s) := by
  intro u
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc : ContDiffAt ℝ ∞ (fun w : Ambient n => ‖w‖⁻¹ • w) u.val :=
    ((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  have hf : ContDiffAt ℝ ∞ g (‖u.val‖⁻¹ • u.val) := by
    simpa only [norm_eq_of_mem_sphere, inv_one, one_smul] using hg u
  refine ((contDiffAt_norm ℝ hn).mul (hf.comp (f := fun w : Ambient n => ‖w‖⁻¹ • w)
    _ hc)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hn] with w hw
  rw [extend, dite_eq_right hw, hs]
  rfl

/-- Pair the variation along a dilation with the variation along each
translation. The latter vanishes by translation invariance. -/
theorem SupportSpace.first_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SupportSpace E n k) (hk : 0 < k) {y : E} (hp : ∀ u, 0 < A.S y u)
    {p : Directions n → ℝ} (he : Prescribed k (A.S y) p) :
    (∫ u : Directions n, p u • u.val ∂area n) = 0 := by
  obtain ⟨D, hD, ⟨N⟩⟩ := A.newton y ⟨p, he⟩
    ⟨0, fun u => by simpa only [inner_zero_left, sub_zero] using hp u⟩
  have h (c : Ambient n) : pairing (area n) (linear n c) (A.P y) = 0 := by
    have ht (a : ℝ) : A.P (y + a • A.L c) = A.P y := by
      rw [← map_smul, A.invariant]
    have hsym := N.symmetricVariation (A.L c) y
    rw [euler_density hD (A.homogeneous y), translation_kernel hD ht, A.restrict] at hsym
    have h₀ : pairing (area n) (A.S y) (0 : C(Directions n, ℝ)) = 0 := by simp [pairing]
    have hw : pairing (area n) (linear n c) ((k : ℝ) • A.P y : C(Directions n, ℝ)) =
        (k : ℝ) * pairing (area n) (linear n c) (A.P y) := pairing_scale _ _ _ _
    rw [h₀, hw] at hsym
    exact (mul_eq_zero.mp hsym).resolve_left (Nat.cast_ne_zero.mpr hk.ne')
  rw [← A.prescribed y p he]
  have hi : Integrable (fun u : Directions n => A.P y u • u.val) (area n) :=
    ((A.P y).continuous.smul continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz (c : Ambient n) : ⟪c, ∫ u : Directions n, A.P y u • u.val ∂area n⟫ = 0 := by
    rw [← integral_inner (𝕜 := ℝ) hi c]
    simp_rw [real_inner_smul_right, mul_comm (A.P y _)]
    exact h c
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hz _)

/-- The necessity of (1.2) for every smooth strictly convex solution of (1.1). -/
theorem first_moment (hk : 0 < k) (hs : B.Strict) (he : B.Solves k φ) :
    (∫ u : Directions n, φ u.val • u.val ∂area n) = 0 := by
  let s : C(Directions n, ℝ) := ⟨fun u => B.s u.val, continuous_iff_continuousAt.mpr fun u =>
    (B.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt⟩
  let A := Space.model n k hk
  obtain ⟨y, hy⟩ := A.lift s (extend_smooth_of_smooth B.smooth fun _ => rfl)
  apply A.first_moment hk (y := y) (p := fun u => φ u.val)
  · rw [hy]
    exact B.positive
  · rw [hy]
    exact prescribed_of_solution hs he

/-- Condition (1.7) holds for every positive continuous density. -/
theorem hemisphere_mass_pos {p : Directions n → ℝ} (hc : Continuous p)
    (hp : ∀ u, 0 < p u) (v : Directions n) :
    0 < ((area n).withDensity fun u => ENNReal.ofReal (p u))
      {u : Directions n | 0 < ⟪u.val, v.val⟫} := by
  have ha := withDensity_absolutelyContinuous' (μ := area n) hc.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun u => (ENNReal.ofReal_pos.mpr (hp u)).ne')
  have ho : IsOpen {u : Directions n | 0 < ⟪u.val, v.val⟫} :=
    isOpen_lt continuous_const (continuous_subtypeVal.inner continuous_const)
  have hv : 0 < ⟪v.val, v.val⟫ := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    exact one_pos
  exact pos_iff_ne_zero.mpr fun h => (ho.measure_pos (area n) ⟨v, hv⟩).ne' (ha h)

/-- The measure in the regular problem satisfies (1.6) and (1.7). -/
theorem measure_conditions (hk : 0 < k) (hkn : k ≤ n) (hs : B.Strict) (he : B.Solves k φ) :
    let μ := (area n).withDensity fun u : Directions n => ENNReal.ofReal (φ u.val)
    (∫ u : Directions n, u.val ∂μ) = 0 ∧
    ∀ v : Directions n, 0 < μ {u : Directions n | 0 < ⟪u.val, v.val⟫} := by
  have hp (u : Directions n) : 0 < φ u.val := (pk_pos hkn (hs u)).trans_eq (he u)
  have hc : Continuous (fun u : Directions n => φ u.val) := by
    rw [← funext he]
    exact (continuous_pk k).comp B.continuous_radii
  refine ⟨?_, hemisphere_mass_pos hc hp⟩
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _).le]
  exact first_moment hk hs he

end ChristoffelMinkowski.Spherical
