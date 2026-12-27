module

public import ChristoffelMinkowski.Circle
public import ChristoffelMinkowski.Limit
public import ChristoffelMinkowski.Bounds
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The support equation on the round sphere

At u the tangent space is the orthogonal complement of u. We evaluate the
quadratic form of the spherical Hessian plus the support function times the
metric by taking second derivatives on great circles. A principal frame can
be chosen separately at each u.
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski.Spherical
open MeasureTheory Metric Set Filter Topology Homotopy
open scoped RealInnerProductSpace

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Directions (n : ℕ) := ↥(sphere (0 : Ambient n) 1)
abbrev area (n : ℕ) := (volume : Measure (Ambient n)).toSphere

variable {n k : ℕ} {u v : Directions n} {ho : ⟪(u : Ambient n), (v : Ambient n)⟫ = 0}
    {s p φ : Directions n → ℝ} {a b : ℝ}

theorem directions_nonempty (n : ℕ) : Nonempty (Directions n) :=
  Set.nonempty_coe_sort.mpr (NormedSpace.sphere_nonempty.mpr zero_le_one)

abbrev Tangent (u : Directions n) := (ℝ ∙ (u : Ambient n))ᗮ

def tangentVector (u v : Directions n) (ho : ⟪(u : Ambient n), (v : Ambient n)⟫ = 0) :
    Tangent u := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ho⟩

/-- A positive principal radius in each direction of an orthonormal eigenbasis.
The equality for every unit tangent vector specifies all cross terms. -/
def PrincipalRadii (s : Directions n → ℝ) (u : Directions n) (r : Fin n → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∃ e : OrthonormalBasis (Fin n) ℝ (Tangent u),
    ∀ (v : Directions n) (ho : ⟪(u : Ambient n), (v : Ambient n)⟫ = 0),
      HasRadius u v ho s (∑ i, r i * ⟪e i, tangentVector u v ho⟫ ^ 2)

/-- The strictly convex support equation (1.1) in principal frames. -/
def Prescribed (k : ℕ) (s p : Directions n → ℝ) : Prop :=
  ∀ u, ∃ r : Fin n → ℝ, PrincipalRadii s u r ∧ pk k r = p u

theorem radius_unique {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : ↥(sphere (0 : V) 1)} {ho : ⟪u.val, v.val⟫ = 0} {s : ↥(sphere (0 : V) 1) → ℝ}
    (ha : HasRadius u v ho s a) (hb : HasRadius u v ho s b) : a = b := by
  obtain ⟨da, hda, ha'⟩ := ha
  obtain ⟨db, hdb, hb'⟩ := hb
  have he : da =ᶠ[𝓝 (0 : ℝ)] db := by
    filter_upwards [hda, hdb] with t ht hu
    exact ht.unique hu
  exact sub_left_inj.mp (ha'.unique (hb'.congr_of_eventuallyEq he))

theorem radius_scale (b : ℝ) (ha : HasRadius u v ho s a) :
    HasRadius u v ho (fun w => b * s w) (b * a) := by
  obtain ⟨d, hd, hd'⟩ := ha
  refine ⟨fun t => b * d t, ?_, ?_⟩
  · filter_upwards [hd] with t ht
    exact ht.const_mul b
  · rw [← mul_sub]
    exact hd'.const_mul b

theorem PrincipalRadii.scale {r : Fin n → ℝ} (h : PrincipalRadii s u r) (ha : 0 < a) :
    PrincipalRadii (fun w => a * s w) u (fun i => a * r i) := by
  obtain ⟨hp, e, he⟩ := h
  refine ⟨fun i => mul_pos ha (hp i), e, fun v hv => ?_⟩
  simpa only [Finset.mul_sum, mul_assoc] using radius_scale a (he v hv)

theorem Prescribed.scale (h : Prescribed k s p) (ha : 0 < a) :
    Prescribed k (fun w => a * s w) (fun w => a ^ k * p w) := by
  intro u
  obtain ⟨r, hr, he⟩ := h u
  exact ⟨_, hr.scale ha, by rw [pk_scale, he]⟩

theorem Prescribed.normalize (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ)
    (h : Prescribed k s (fun w => γ * φ w)) :
    Prescribed k (fun w => γ ^ (-(1 : ℝ) / k) * s w) φ := by
  intro u
  obtain ⟨r, hr, he⟩ := h u
  exact ⟨_, hr.scale (Real.rpow_pos_of_pos hγ _), pk_rescale hk hγ he⟩

theorem Prescribed.translate (h : Prescribed k s p) (c : Ambient n) :
    Prescribed k (fun w => s w - ⟪c, (w : Ambient n)⟫) p := by
  intro u
  obtain ⟨r, ⟨hp, e, he⟩, hpk⟩ := h u
  refine ⟨r, ⟨hp, e, fun v hv => ?_⟩, hpk⟩
  simpa only [interpolate_one, sub_self, zero_add, one_mul] using! radius_interpolate u v hv (τ := 1) c (he v hv)

theorem radius_constant (a : ℝ) : HasRadius u v ho (fun _ => a) a := by
  refine ⟨fun _ => 0, Eventually.of_forall (fun t => hasDerivAt_const t a), ?_⟩
  rw [sub_self]
  exact hasDerivAt_const _ _

theorem principal_constant (u : Directions n) (ha : 0 < a) :
    PrincipalRadii (fun _ => a) u (fun _ => a) := by
  have : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨by simp [Ambient]⟩
  have hu : (u : Ambient n) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere]; norm_num)
  let e : OrthonormalBasis (Fin n) ℝ (Tangent u) :=
    OrthonormalBasis.fromOrthogonalSpanSingleton n hu
  refine ⟨fun _ => ha, e, fun v hv => ?_⟩
  have hnorm : ‖tangentVector u v hv‖ = 1 := norm_eq_of_mem_sphere v
  rw [← Finset.mul_sum, e.sum_sq_inner_right, hnorm, one_pow, mul_one]
  exact radius_constant a

theorem principal_constant_unique {r : Fin n → ℝ}
    (h : PrincipalRadii (fun _ => a) u r) : r = fun _ => a := by
  obtain ⟨_, e, he⟩ := h
  funext i
  let w : Directions n :=
    ⟨e i, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
  have hw : ⟪(u : Ambient n), (w : Ambient n)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  have ht : tangentVector u w hw = e i := rfl
  have hi := radius_unique (he w hw) (radius_constant a)
  rw [ht] at hi
  simpa only [e.inner_eq_ite, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hi

theorem round_equation_iff (ha : 0 < a) :
    Prescribed k (fun _ => a) p ↔ ∀ u, p u = (n.choose k : ℝ) * a ^ k := by
  constructor
  · intro h u
    obtain ⟨r, hr, he⟩ := h u
    rw [← he, principal_constant_unique hr, pk_const]
  · intro h u
    exact ⟨_, principal_constant u ha, (pk_const n k a).trans (h u).symm⟩

end ChristoffelMinkowski.Spherical
