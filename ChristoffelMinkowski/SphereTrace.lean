module

public import ChristoffelMinkowski.SphereRotations
import Mathlib.Tactic.Ring

/-!
# The divergence theorem for a smooth tangent field on the sphere

Fix an ambient orthonormal basis. Apply the infinitesimal rotation identity
to the product of a coordinate of the position and a component of the field.
After summing, the zeroth order term vanishes by tangency. The remaining
trace agrees with the trace in any tangent orthonormal frame.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Newton

variable {n : ℕ}

def project (x y : Ambient n) := y - ⟪x,y⟫ • x

structure Frame (x : Ambient n) (a : Fin n → Ambient n) : Prop where
  unit : ‖x‖ = 1
  normal : ∀ i, ⟪x,a i⟫ = 0
  orth : ∀ i j, ⟪a i,a j⟫ = if i = j then 1 else 0
  expansion : ∀ y, (∑ i, ⟪a i,y⟫ • a i) = project x y

variable {x : Ambient n} {a : Fin n → Ambient n}

theorem Frame.map (h : Frame x a) (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) :
    Frame (R x) (fun i => R (a i)) := by
  refine ⟨by rw [R.norm_map, h.unit], fun i => by rw [R.inner_map_map, h.normal],
    fun i j => by rw [R.inner_map_map, h.orth], ?_⟩
  intro y
  obtain ⟨z, rfl⟩ := R.surjective y
  simpa only [project, R.inner_map_map, map_sum, map_smul, map_sub] using
    congrArg R (h.expansion z)

theorem Frame.of_basis (B : WeakLimit.Support (Ambient n) n) (u : Directions n) :
    Frame u.val (direction B u) := by
  refine ⟨norm_eq_of_mem_sphere u, perpendicular B u, (basis B u).inner_eq_ite, ?_⟩
  intro y
  let v : Tangent u := ⟨project u.val y, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by simp [project, inner_sub_right, real_inner_smul_right])⟩
  have he (i) : ⟪basis B u i,v⟫ = ⟪direction B u i,y⟫ := by
    change ⟪direction B u i,project u.val y⟫ = _
    rw [project, inner_sub_right, real_inner_smul_right, real_inner_comm u.val (direction B u i),
      perpendicular B u i, mul_zero, sub_zero]
  have h := (basis B u).sum_repr' v
  simp only [he] at h
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, direction] using!
    congrArg (fun z : Tangent u => z.val) h

abbrev axes (n : ℕ) := EuclideanSpace.basisFun (Fin (n+1)) ℝ

def sphereTrace (x : Ambient n) (L : Ambient n →L[ℝ] Ambient n) : ℝ :=
  ∑ j, ⟪L (project x (axes n j)),axes n j⟫

theorem Frame.trace (h : Frame x a) (L : Ambient n →L[ℝ] Ambient n) :
    sphereTrace x L = ∑ i, ⟪L (a i),a i⟫ := by
  simp only [sphereTrace, ← h.expansion, map_sum, map_smul, sum_inner, real_inner_smul_left]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simpa only [real_inner_comm (L (a i)) (a i), real_inner_comm (L (a i)) (axes n _)] using
      (axes n).sum_inner_mul_inner (a i) (L (a i))

variable (X : Ambient n → Ambient n)

def pairTerm (a b : Ambient n) (u : Directions n) : ℝ :=
  ⟪a,generator a b u.val⟫ * ⟪X u.val,b⟫ +
  ⟪a,u.val⟫ * ⟪fderiv ℝ X u.val (generator a b u.val),b⟫

variable {X}

theorem pair_integral (hX : ∀ u : Directions n, ContDiffAt ℝ ∞ X u.val)
    {a b : Ambient n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) :
    (∫ u, pairTerm X a b u ∂area n) = 0 := by
  let F := fun x => ⟪a,x⟫ * ⟪X x,b⟫
  have hf : Smooth F := fun u =>
    (contDiffAt_const.inner ℝ contDiffAt_id).mul ((hX u).inner ℝ contDiffAt_const)
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
    (integral_generator ha hb hab hf)
  let v := generator a b u.val
  have hp : HasDerivAt (fun t : ℝ => u.val + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u.val
  have h := ((hasDerivAt_const (0 : ℝ) a).inner ℝ hp).mul
    ((along (hX u) v).inner ℝ (hasDerivAt_const (0 : ℝ) b))
  simpa only [zero_smul, add_zero, inner_zero_right, inner_zero_left, zero_add] using!
    h.unique (along (hf u) v)

theorem sum_generator (u : Directions n) (b : Ambient n) :
    (∑ i, ⟪axes n i,u.val⟫ • generator (axes n i) b u.val) = project u.val b := by
  have he (i) : ⟪axes n i,u.val⟫ • generator (axes n i) b u.val =
      (⟪axes n i,u.val⟫ ^ 2) • b - ⟪b,u.val⟫ • (⟪axes n i,u.val⟫ • axes n i) := by
    rw [generator, smul_sub, smul_smul, sq, smul_comm]
  simp only [he, sum_sub_distrib, ← sum_smul, ← smul_sum, (axes n).sum_repr',
    (axes n).sum_sq_inner_right, norm_eq_of_mem_sphere, one_pow, one_smul,
    project, real_inner_comm u.val b]

theorem sum_pair (X : Ambient n → Ambient n) (u : Directions n) (b : Ambient n) :
    (∑ i, pairTerm X (axes n i) b u) =
      -(n : ℝ) * (⟪u.val,b⟫ * ⟪X u.val,b⟫) +
      ⟪fderiv ℝ X u.val (project u.val b),b⟫ := by
  unfold pairTerm
  rw [sum_add_distrib, ← sum_mul]
  congr 1
  · have hs : (∑ i, ⟪axes n i,generator (axes n i) b u.val⟫) =
        -(n : ℝ) * ⟪u.val,b⟫ := by
      simp only [generator, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        (axes n).norm_eq_one, one_pow, mul_one, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, real_inner_comm u.val b,
        real_inner_comm u.val (axes n _), (axes n).sum_inner_mul_inner]
      ring
    rw [hs, mul_assoc]
  · rw [← sum_generator]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]

theorem sum_pairs (X : Ambient n → Ambient n) (u : Directions n) (ht : ⟪u.val,X u.val⟫ = 0) :
    (∑ j, ∑ i, pairTerm X (axes n i) (axes n j) u) = sphereTrace u.val (fderiv ℝ X u.val) := by
  simp only [sum_pair, sum_add_distrib, ← mul_sum, real_inner_comm (axes n _) (X u.val),
    (axes n).sum_inner_mul_inner, ht, mul_zero, zero_add, sphereTrace]

theorem integral_trace (hX : ∀ u : Directions n, ContDiffAt ℝ ∞ X u.val)
    (ht : ∀ u : Directions n, ⟪u.val,X u.val⟫ = 0) :
    Continuous (fun u : Directions n => sphereTrace u.val (fderiv ℝ X u.val)) ∧
    (∫ u : Directions n, sphereTrace u.val (fderiv ℝ X u.val) ∂area n) = 0 := by
  have hc : Continuous (fun u : Directions n => X u.val) := continuous_iff_continuousAt.mpr fun u =>
    (hX u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hd : Continuous (fun u : Directions n => fderiv ℝ X u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((hX u).continuousAt_fderiv (by simp)).comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hp (i j) : Continuous (pairTerm X (axes n i) (axes n j)) := by
    have hv : Continuous (fun u : Directions n => generator (axes n i) (axes n j) u.val) := by
      unfold generator
      fun_prop
    exact ((continuous_const.inner hv).mul (hc.inner continuous_const)).add
      ((continuous_const.inner continuous_subtypeVal).mul ((hd.clm_apply hv).inner continuous_const))
  have hs (j) : Continuous (fun u => ∑ i, pairTerm X (axes n i) (axes n j) u) :=
    continuous_finsetSum _ fun i _ => hp i j
  simp_rw [← fun u => sum_pairs X u (ht u)]
  refine ⟨continuous_finsetSum _ fun j _ => hs j, ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hs j).integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => (hp i j).integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine sum_eq_zero fun i _ => ?_
  by_cases h : i = j
  · simp [pairTerm, generator, h]
  · exact pair_integral hX ((axes n).norm_eq_one i) ((axes n).norm_eq_one j)
      (by rw [OrthonormalBasis.inner_eq_ite, ite_eq_right h])

end ChristoffelMinkowski.Spherical.Newton
