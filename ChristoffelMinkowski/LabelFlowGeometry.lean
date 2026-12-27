module

public import ChristoffelMinkowski.LabelFlowScalar
public import ChristoffelMinkowski.PrincipalFrame
public import ChristoffelMinkowski.FamilyEstimates
public import ChristoffelMinkowski.GaussEmbedding

/-!
# The hypersurface determined by the scalar equation

We diagonalize the support Hessian, order the radii, and identify the area
density with the Newton polynomial. Translation to the original center and
the change of labels preserve the radii.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}

theorem ScalarSolution.spatial (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T) :
    Newton.Smooth (s t) := fun u =>
  (h.smooth t ht u).comp (f := fun x => (t,x)) u.val
    (contDiffAt_const.prodMk contDiffAt_id)

theorem ScalarSolution.radii (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T)
    (u : Directions n) : ∃ r, PrincipalRadii (fun v => s t v.val) u r := by
  obtain ⟨r,e,he⟩ := diagonalize_radius (h.spatial ht) u
  refine ⟨r, ?_, e, ?_⟩
  · intro i
    let v : Directions n := ⟨e i, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
    have ho : ⟪u.val,v.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
    have hf : Newton.form (s t) u.val v.val v.val = WeakLimit.radius (s t) u v.val := by
      rw [Newton.form, WeakLimit.radius, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
      ring
    have hi := (h.strict t ht u v ho).trans_eq (hf.trans (he (e i) (e.norm_eq_one i)))
    simpa only [e.inner_eq_ite, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hi
  · intro v ho
    have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
    rw [← he (tangentVector u v ho) hn]
    exact WeakLimit.hasRadius_ambient u v ho (h.spatial ht u)

theorem ScalarSolution.model (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.s = s t ∧ B.Strict := by
  choose r hr using h.radii ht
  let B : WeakLimit.Support (Ambient n) n := {
    s := s t
    smooth := h.spatial ht
    positive := h.positive t ht
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => ((hr u).reorder (Tuple.sort _)).2 }
  exact ⟨B, rfl, fun u i => (hr u).1 _⟩

variable {B : WeakLimit.Support (Ambient n) n} {X : C(Directions n, Ambient n)}
  {ν : Directions n → Directions n}

theorem initial_gauss (h : ScalarSolution k φ Z T z s) (hB : B.Strict) (he : B.s = s 0)
    (ho : Embedding.Outward Z.X Z.ν) (y : Directions n) :
    Z.X y - z = B.embedding (Z.ν y) := by
  have : Nonempty (Directions n) := directions_nonempty _
  apply B.eq_gauss (B.body_support hB)
  · intro u
    change ⟪Z.X y - z,u.val⟫ ≤ B.s u.val
    rw [inner_sub_left, he, h.initial]
    exact sub_le_sub ((Embedding.support_max Z.X u).2 (mem_range_self y)) le_rfl
  · rw [inner_sub_left, he, h.initial, Embedding.contact_value (ho.supporting y)]

theorem translated_support (hB : B.Strict) (hb : Function.Bijective ν)
    (he : ∀ y, X y = z + B.embedding (ν y)) :
    (∀ y, Embedding.Contact X (ν y) y) ∧
    ∀ u, Embedding.support X u = B.s u.val + ⟪z,u.val⟫ := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hc : ∀ y, Embedding.Contact X (ν y) y := by
    intro y w
    rw [he w, he y, inner_add_left, inner_add_left]
    exact add_le_add_right (B.embedding_contact hB (ν y) (ν w)) _
  refine ⟨hc,fun u => ?_⟩
  obtain ⟨y,rfl⟩ := hb.2 u
  rw [Embedding.contact_value (hc y), he, inner_add_left, add_comm, ← B.gauss_normal (ν y)]
  rfl

theorem translated_geometry (hB : B.Strict) (hb : Function.Bijective ν)
    (he : ∀ y, X y = z + B.embedding (ν y)) :
    Embedding.Outward X ν ∧ Function.Injective X := by
  obtain ⟨hc,hs⟩ := translated_support hB hb he
  refine ⟨⟨hc, ?_, ?_⟩, ?_⟩
  · intro u
    rw [hs, hs, coe_neg_sphere, inner_neg_right]
    have hn : 0 < B.s (-u.val) := B.positive (-u)
    linarith [B.positive u]
  · intro y w hw
    obtain ⟨c,hc₀,hd⟩ := (B.embedding_outward hB).tangent (ν y) w hw
    let e := Equiv.ofBijective ν hb
    refine ⟨fun r => e.symm (c r), ?_, ?_⟩
    · change e.symm (c 0) = y
      rw [hc₀]
      exact e.symm_apply_apply y
    · apply (hd.const_add z).congr_of_eventuallyEq
      filter_upwards with r
      rw [he, show ν (e.symm (c r)) = c r from e.apply_symm_apply _]
  · intro x y hxy
    rw [he, he] at hxy
    exact hb.1 (B.embedding_injective hB (add_left_cancel hxy))

theorem translated_curvature (k : ℕ) (hB : B.Strict) (hb : Function.Bijective ν)
    (he : ∀ y, X y = z + B.embedding (ν y)) :
    ∃ (κ : Directions n → Fin n → ℝ) (p : C(Directions n, ℝ)),
      (∀ y, PrincipalRadii (Embedding.support X) (ν y) (fun i => (κ y i)⁻¹)) ∧
      Prescribed k (Embedding.support X) p ∧ (∀ y, Monotone (κ y)) ∧
      ⇑p = Newton.density k B.s := by
  have hs : ⇑(Embedding.support X) = fun v => B.s v.val - ⟪-z,v.val⟫ := by
    funext u
    rw [(translated_support hB hb he).2 u, inner_neg_left, sub_neg_eq_add]
  have hr (u : Directions n) : PrincipalRadii (Embedding.support X) u (B.radii u) := by
    rw [hs]
    exact PrincipalRadii.translate (s := fun v => B.s v.val) ⟨hB u,B.principal u⟩ (-z)
  let c := fun y i => (B.radii (ν y) i)⁻¹
  let p : C(Directions n, ℝ) := ⟨fun u => pk k (B.radii u),
    (continuous_pk k).comp B.continuous_radii⟩
  refine ⟨fun y => c y ∘ Tuple.sort (c y), p, ?_,
    fun u => ⟨_, hr u, rfl⟩, fun y => Tuple.monotone_sort _, ?_⟩
  · intro y
    simpa only [Function.comp_def, c, inv_inv] using (hr (ν y)).reorder (Tuple.sort (c y))
  · funext u
    exact (Newton.density_eq k B.smooth ⟨hB u,B.principal u⟩).symm

end ChristoffelMinkowski.LabelFlow
