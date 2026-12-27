module

public import ChristoffelMinkowski.Main
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Comparison of principal radii

At a maximum of a difference of support functions, the difference of the
spherical Hessians is nonpositive on every unit tangent vector. We compare
ordered principal radii without assuming a common principal frame.
-/

public section
noncomputable section
namespace ChristoffelMinkowski.Spherical

open Homotopy WeakLimit Metric Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A unit vector orthogonal to the first j vectors of e and the last
n − j − 1 vectors of f, with indices starting at zero. -/
theorem common_direction [FiniteDimensional ℝ V]
    (e f : OrthonormalBasis (Fin n) ℝ V) (j : Fin n) :
    ∃ w : V, ‖w‖ = 1 ∧ (∀ i < j, ⟪e i, w⟫ = 0) ∧ (∀ i > j, ⟪f i, w⟫ = 0) := by
  let d (i : Fin n) := if i < j then e i else if j < i then f i else 0
  let L : V →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => innerₛₗ ℝ (d i)
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_eq_card_basis e.toBasis, Module.finrank_pi]
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro h
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (LinearMap.ker_eq_bot.mp h) (fun _ => 1)
    have h₀ : ⟪d j, v⟫ = 1 := congrFun hv j
    simp [d] at h₀
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have he (i : Fin n) : ⟪d i, v⟫ = 0 := congrFun (LinearMap.mem_ker.mp hv) i
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · simp [norm_smul, hne]
  · intro i hi
    have := he i
    simp only [d, ite_eq_left hi] at this
    rw [real_inner_smul_right, this, mul_zero]
  · intro i hi
    have := he i
    simp only [d, ite_eq_right hi.not_gt, ite_eq_left hi] at this
    rw [real_inner_smul_right, this, mul_zero]

theorem compare_diagonal [FiniteDimensional ℝ V]
    (e f : OrthonormalBasis (Fin n) ℝ V) {r q : Fin n → ℝ} {a : ℝ}
    (hr : Monotone r) (hq : Monotone q)
    (h : ∀ w : V, ‖w‖ = 1 →
      (∑ i, r i * ⟪e i, w⟫ ^ 2) ≤ (∑ i, q i * ⟪f i, w⟫ ^ 2) + a) (j : Fin n) :
    r j ≤ q j + a := by
  obtain ⟨w, hw, he, hf⟩ := common_direction e f j
  calc
    r j = ∑ i, r j * ⟪e i, w⟫ ^ 2 := by rw [← Finset.mul_sum, e.sum_sq_inner_right, hw]; ring
    _ ≤ ∑ i, r i * ⟪e i, w⟫ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases lt_or_ge i j with hi | hi
      · simp [he i hi]
      · exact mul_le_mul_of_nonneg_right (hr hi) (sq_nonneg _)
    _ ≤ (∑ i, q i * ⟪f i, w⟫ ^ 2) + a := h w hw
    _ ≤ (∑ i, q j * ⟪f i, w⟫ ^ 2) + a := by
      refine add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
      rcases lt_or_ge j i with hi | hi
      · simp [hf i hi]
      · exact mul_le_mul_of_nonneg_right (hq hi) (sq_nonneg _)
    _ = q j + a := by rw [← Finset.mul_sum, f.sum_sq_inner_right, hw]; ring

theorem radius_difference {s z : Sphere V → ℝ} {u v : Sphere V} {a b : ℝ}
    {ho : ⟪u.val, v.val⟫ = 0}
    (hs : HasRadius u v ho s a) (hz : HasRadius u v ho z b)
    (hm : ∀ w, s w - z w ≤ s u - z u) :
    a ≤ b + (s u - z u) := by
  obtain ⟨d, hd, hd'⟩ := hs
  obtain ⟨e, he, he'⟩ := hz
  have h0 : circle u v ho 0 = u := by ext; simp [circle]
  have h : 0 ≤ (b - z u) - (a - s u) := by
    refine second_nonneg (f := fun t => z (circle u v ho t) - s (circle u v ho t))
      (d := fun t => e t - d t) ?_ ?_ (he'.sub hd')
    · intro t
      rw [h0]
      linarith [hm (circle u v ho t)]
    · filter_upwards [hd, he] with t ht ht'
      exact ht'.sub ht
  linarith

theorem radii_at_maximum [FiniteDimensional ℝ V] (A B : Support V n)
    (u : Sphere V) (hm : ∀ w : Sphere V, A.s w.val - B.s w.val ≤ A.s u.val - B.s u.val)
    (j : Fin n) : A.radii u j ≤ B.radii u j + (A.s u.val - B.s u.val) := by
  obtain ⟨e, he⟩ := A.principal u
  obtain ⟨f, hf⟩ := B.principal u
  refine compare_diagonal e f (A.ordered u) (B.ordered u) ?_ j
  intro w hw
  let v : Sphere V := ⟨w.val, by rw [mem_sphere, dist_zero_right]; exact hw⟩
  have ho : ⟪u.val, v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
  exact radius_difference (he v ho) (hf v ho) hm

variable {s z p q : Directions n → ℝ} {r R : Fin n → ℝ} {u : Directions n} {k : ℕ}

theorem PrincipalRadii.reorder (h : PrincipalRadii s u r) (σ : Equiv.Perm (Fin n)) :
    PrincipalRadii s u (r ∘ σ) := by
  obtain ⟨hp, e, he⟩ := h
  refine ⟨fun i => hp _, e.reindex σ.symm, fun v hv => ?_⟩
  have heq : (∑ i, (r ∘ σ) i * ⟪(e.reindex σ.symm) i, tangentVector u v hv⟫ ^ 2) =
      ∑ i, r i * ⟪e i, tangentVector u v hv⟫ ^ 2 := by
    simpa only [OrthonormalBasis.reindex_apply, Equiv.symm_symm, Function.comp_apply] using
      Equiv.sum_comp σ (fun i => r i * ⟪e i, tangentVector u v hv⟫ ^ 2)
  rw [heq]
  exact he v hv

theorem PrincipalRadii.compare (hr : PrincipalRadii s u r) (hR : PrincipalRadii z u R)
    (hm : ∀ w, s w - z w ≤ s u - z u) (j : Fin n) :
    r (Tuple.sort r j) ≤ R (Tuple.sort R j) + (s u - z u) := by
  obtain ⟨e, he⟩ := (hr.reorder (Tuple.sort r)).2
  obtain ⟨f, hf⟩ := (hR.reorder (Tuple.sort R)).2
  refine compare_diagonal e f (Tuple.monotone_sort r) (Tuple.monotone_sort R) ?_ j
  intro w hw
  let v : Directions n := ⟨w.val, by rw [mem_sphere, dist_zero_right]; exact hw⟩
  have ho : ⟪u.val, v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
  exact radius_difference (he v ho) (hf v ho) hm

/-- The area density in the support equation is independent of every
choice of principal frame, including at a repeated eigenvalue. -/
theorem Prescribed.density_unique (hp : Prescribed k s p) (hq : Prescribed k s q) : p = q := by
  funext u
  obtain ⟨r, hr, he⟩ := hp u
  obtain ⟨R, hR, he'⟩ := hq u
  have hm : ∀ w, s w - s w ≤ s u - s u := by simp
  have h : (fun i => r (Tuple.sort r i)) = fun i => R (Tuple.sort R i) := by
    funext j
    exact le_antisymm (by simpa using hr.compare hR hm j) (by simpa using hR.compare hr hm j)
  rw [← he, ← he', ← pk_perm k r (Tuple.sort r), h, pk_perm]

theorem Prescribed.translation_iff (hp : Prescribed k s p) (c : Ambient n) :
    Prescribed k (fun w => s w - ⟪c, (w : Ambient n)⟫) q ↔ p = q := by
  exact ⟨fun hq => (hp.translate c).density_unique hq, fun he => he ▸ hp.translate c⟩

end ChristoffelMinkowski.Spherical
