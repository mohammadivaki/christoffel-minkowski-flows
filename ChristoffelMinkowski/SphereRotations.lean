module

public import ChristoffelMinkowski.NewtonGeometry
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Differentiating the rotation invariance of spherical area

A rotation of an orthonormal pair preserves spherical area by the cone formula.
We differentiate the integral of a smooth function along this one-parameter
group. Compactness gives a uniform bound for the differentiated integrand.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski.Spherical.Newton

variable {n : ℕ}

def sphereIso (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) : Directions n ≃ₜ Directions n where
  toFun u := ⟨R u.val, by
    rw [mem_sphere, dist_zero_right, R.norm_map]
    simp⟩
  invFun u := ⟨R.symm u.val, by
    rw [mem_sphere, dist_zero_right, R.symm.norm_map]
    simp⟩
  left_inv u := Subtype.ext (R.symm_apply_apply _)
  right_inv u := Subtype.ext (R.apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem sphereIso_preserving (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) :
    MeasurePreserving (sphereIso R) (area n) (area n) := by
  refine ⟨(sphereIso R).continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (sphereIso R).continuous.measurable hs, area,
    Measure.toSphere_apply' _ ((sphereIso R).continuous.measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  let C := (Set.Ioo (0 : ℝ) 1) • Subtype.val '' s
  have he : volume (R ⁻¹' C) = volume C := by
    exact (R.toHomeomorph.measurableEmbedding.map_apply volume C).symm.trans
      (congrArg (fun μ : Measure (Ambient n) => μ C) R.measurePreserving.map_eq)
  refine Eq.trans ?_ he
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
    exact Set.mem_smul.mpr ⟨t, ht, _, ⟨sphereIso R u, hu, rfl⟩, (map_smul R t u.val).symm⟩
  · intro hx
    obtain ⟨t, ht, _, ⟨u, hu, rfl⟩, htu⟩ := Set.mem_smul.mp (show R x ∈ C from hx)
    refine Set.mem_smul.mpr ⟨t, ht, _, ⟨(sphereIso R).symm u, ?_, rfl⟩, ?_⟩
    · simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hu
    · apply R.injective
      change R (t • R.symm u.val) = R x
      rw [map_smul, R.apply_symm_apply, htu]

variable (a b : Ambient n)

def rotate (t : ℝ) (x : Ambient n) : Ambient n :=
  x + ((cos t - 1) * ⟪a,x⟫ - sin t * ⟪b,x⟫) • a +
    ((cos t - 1) * ⟪b,x⟫ + sin t * ⟪a,x⟫) • b

def velocity (t : ℝ) (x : Ambient n) : Ambient n :=
  (-sin t * ⟪a,x⟫ - cos t * ⟪b,x⟫) • a + (-sin t * ⟪b,x⟫ + cos t * ⟪a,x⟫) • b

def generator (x : Ambient n) := ⟪a,x⟫ • b - ⟪b,x⟫ • a

@[simp] theorem rotate_zero (x : Ambient n) : rotate a b 0 x = x := by simp [rotate]

theorem rotate_deriv (t : ℝ) (x : Ambient n) :
    HasDerivAt (fun s => rotate a b s x) (velocity a b t x) t := by
  simpa only [zero_add] using!
    ((hasDerivAt_const t x).add ((((Real.hasDerivAt_cos t).sub_const 1).mul_const ⟪a,x⟫).sub
      ((Real.hasDerivAt_sin t).mul_const ⟪b,x⟫) |>.smul_const a)).add
        ((((Real.hasDerivAt_cos t).sub_const 1).mul_const ⟪b,x⟫).add
          ((Real.hasDerivAt_sin t).mul_const ⟪a,x⟫) |>.smul_const b)

@[simp] theorem velocity_zero (x : Ambient n) : velocity a b 0 x = generator a b x := by
  simp [velocity, generator, sub_eq_neg_add]

variable {a b}

def rotation (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) (t : ℝ) :
    Ambient n ≃ₗᵢ[ℝ] Ambient n :=
  LinearIsometry.toLinearIsometryEquiv {
    toFun := rotate a b t
    map_add' := by
      intro x y
      simp only [rotate, inner_add_right]
      module
    map_smul' := by
      intro c x
      simp only [rotate, real_inner_smul_right, RingHom.id_apply]
      module
    norm_map' := by
      intro x
      change ‖rotate a b t x‖ = ‖x‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [rotate, norm_add_sq_real, norm_smul, Real.norm_eq_abs, ha, hb, mul_one, sq_abs,
        inner_add_left, real_inner_smul_left, real_inner_smul_right, hab, real_inner_comm a x,
        real_inner_comm b x]
      linear_combination (⟪a,x⟫ ^ 2 + ⟪b,x⟫ ^ 2) * Real.cos_sq_add_sin_sq t
  } rfl

theorem integral_generator (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    {f : Ambient n → ℝ} (hf : Smooth f) :
    (∫ u : Directions n, fderiv ℝ f u.val (generator a b u.val) ∂area n) = 0 := by
  let R := rotation ha hb hab
  let F := fun (t : ℝ) (u : Directions n) => f (rotate a b t u.val)
  let D := fun (t : ℝ) (u : Directions n) =>
    fderiv ℝ f (rotate a b t u.val) (velocity a b t u.val)
  have hs (t) (u : Directions n) : ContDiffAt ℝ ∞ f (rotate a b t u.val) :=
    hf (sphereIso (R t) u)
  have hF (t) : Continuous (F t) := hf.cont.comp (sphereIso (R t)).continuous
  have hD : Continuous D.uncurry := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    have hc : Continuous (fun w : ℝ × Directions n => rotate a b w.1 w.2.val) := by
      unfold rotate
      fun_prop
    have hv : Continuous (fun w : ℝ × Directions n => velocity a b w.1 w.2.val) := by
      unfold velocity
      fun_prop
    exact (((hs w.1 w.2).continuousAt_fderiv (by simp)).comp
      (f := fun w : ℝ × Directions n => rotate a b w.1 w.2.val) hc.continuousAt).clm_apply
        hv.continuousAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ).exists_bound_of_continuousOn
    hD.continuousOn
  have hd : HasDerivAt (fun t => ∫ u, F t u ∂area n) (∫ u, D 0 u ∂area n) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := area n) (F := F) (F' := D) (bound := fun _ => M)
      (closedBall_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
      ((hF 0).integrable_of_hasCompactSupport (.of_compactSpace _))
      ?_ ?_ (integrable_const _) ?_).2
    · exact (hD.comp (continuous_const.prodMk continuous_id : Continuous
        (fun u : Directions n => ((0 : ℝ),u)))).aestronglyMeasurable
    · exact Eventually.of_forall fun u s hs' => hM (s, u) ⟨hs', mem_univ _⟩
    · exact Eventually.of_forall fun u s _ =>
        ((hs s u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
          (rotate_deriv a b s u.val)
  have he : (fun t => ∫ u, F t u ∂area n) = fun _ => ∫ u : Directions n, f u.val ∂area n :=
    funext fun t => (sphereIso_preserving (R t)).integral_comp
      (sphereIso (R t)).measurableEmbedding (fun u => f u.val)
  rw [he] at hd
  simpa only [D, rotate_zero, velocity_zero] using hd.unique (hasDerivAt_const _ _)

end ChristoffelMinkowski.Spherical.Newton
