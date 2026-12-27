module

public import ChristoffelMinkowski.QuarticSupport

/-!
# Failure of the weak inequality in the introduction

The pole a is the sum of two unit vectors u and v. Each makes
angle π/3 with a. The density at each of these directions exceeds
2^k times the density at the pole. Thus its negative k-th root
violates the support function inequality at this triple.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Paper.Quartic

open Spherical Homotopy TauCeti.PDE

variable {n k : ℕ} (a : Directions n)

theorem eigenvalue {u : Directions n} {r : Fin n → ℝ}
    (hr : PrincipalRadii (support a) u r) (i : Fin n) :
    ∃ v : Directions n, ∃ ho : ⟪u.val,v.val⟫ = 0, r i = radius (support a) u v ho := by
  obtain ⟨_,e,he⟩ := hr
  let v : Directions n := ⟨(e i).val,by
    rw [mem_sphere,dist_zero_right]; exact e.norm_eq_one i⟩
  have ht : ⟪u.val,v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  refine ⟨v,ht,?_⟩
  rw [radius_eq (he v ht),show tangentVector u v ht = e i from rfl]
  simp only [e.inner_eq_ite,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem pole (hk : 0 < k) (hkn : k ≤ n) :
    datum a k a = (n.choose k : ℝ) * (1/4:ℝ)^k := by
  obtain ⟨r,hr,he⟩ := prescribed a hk hkn a
  have hv : r = fun _ => 1/4 := by
    funext i
    obtain ⟨v,hv,hi⟩ := eigenvalue a hr i
    rw [hi,support_radius,hv,real_inner_self_eq_norm_sq]
    norm_num
  rw [← he,hv,pk_const]

theorem latitude (hk : 0 < k) (hkn : k ≤ n) {u : Directions n} (hu : ⟪a.val,u.val⟫ = 1/2) :
    (2:ℝ)^k * datum a k a < datum a k u := by
  obtain ⟨r,hr,he⟩ := prescribed a hk hkn u
  have hv (i : Fin n) : 3/4 ≤ r i := by
    obtain ⟨v,hv,hi⟩ := eigenvalue a hr i
    rw [hi,support_radius,hu]
    nlinarith [sq_nonneg ⟪a.val,v.val⟫]
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  calc
    _ = (n.choose k : ℝ) * (2 * (1/4:ℝ))^k := by rw [pole a hk hkn,mul_pow]; ring
    _ < (n.choose k : ℝ) * (3/4:ℝ)^k :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by norm_num) (by norm_num) hk.ne') hc
    _ = pk k (fun _ : Fin n => 3/4) := (pk_const n k _).symm
    _ ≤ _ := (pk_mono k (fun _ => by norm_num) hv).trans_eq he

theorem pair (hn : 0 < n) :
    ∃ u v : Directions n, u.val + v.val = a.val ∧
      ⟪a.val,u.val⟫ = 1/2 ∧ ⟪a.val,v.val⟫ = 1/2 := by
  obtain ⟨e,_⟩ := (principal_constant a zero_lt_one).2
  let i : Fin n := ⟨0,hn⟩
  let b : Directions n := ⟨(e i).val,by
    rw [mem_sphere,dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪a.val,b.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  refine ⟨circle a b ho (Real.pi/3),circle a b ho (-(Real.pi/3)),?_,?_,?_⟩
  · simp only [circle,Real.sin_neg,Real.cos_neg,Real.cos_pi_div_three]
    module
  · simp [circle,inner_add_right,real_inner_smul_right,ho,Real.cos_pi_div_three]
  · simp [circle,inner_add_right,real_inner_smul_right,ho,Real.cos_pi_div_three]

variable {p : Directions n → ℝ} {u v : Directions n}

theorem root_half (hk : 0 < k) (hp : 0 < p a) (hu : (2:ℝ)^k * p a < p u) :
    root k p u < (2:ℝ)⁻¹ * root k p a := by
  have he : -(1:ℝ) / k < 0 := div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr hk)
  have h := Real.rpow_lt_rpow_of_neg (by positivity) hu he
  rw [Real.mul_rpow (by positivity) hp.le,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'),Real.rpow_neg_one] at h
  exact h

theorem no_support (hk : 0 < k) (hp : 0 < p a) (hs : u.val + v.val = a.val)
    (hu : (2:ℝ)^k * p a < p u) (hv : (2:ℝ)^k * p a < p v) :
    ¬ ∃ K : Set (Ambient n), Support.IsSupport K (root k p) := by
  rintro ⟨K,hK⟩
  obtain ⟨x,hx,he⟩ := (hK a).1
  have h := add_lt_add ((hK.inner_le hx _).trans_lt (root_half a hk hp hu))
    ((hK.inner_le hx _).trans_lt (root_half a hk hp hv))
  change ⟪x,a.val⟫ = root k p a at he
  rw [← inner_add_right,hs,he] at h
  linarith

theorem root_support (k : ℕ) (hs : Smooth p) (hp : ∀ u, 0 < p u)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 ≤ radius (root k p) u v ho) :
    ∃ K : Set (Ambient n), Support.IsSupport K (root k p) := by
  let f := fun x => radial p x ^ (-(1:ℝ)/k)
  have hf (w : Directions n) : DifferentiableAt ℝ f w.val :=
    (((smooth_iff.mp hs) w).rpow_const_of_ne (by rw [radial_val]; exact (hp w).ne')).differentiableAt
      (by simp)
  have he : (fun y : Directions n => f y.val) = root k p := by
    funext w
    simp [f,root]
  refine ⟨_,show Support.IsSupport (Approximation.body (root k p)) (root k p) from ?_⟩
  rw [← he]
  apply Approximation.isSupport_of_radius hf
  · intro w
    simp only [f,radial_val]
    exact Real.rpow_pos_of_pos (hp w) _
  intro w z ho
  rw [he]
  exact ⟨_,hc w z ho,root_radius k hs hp _ _ _⟩

theorem fails (hk : 0 < k) (hkn : k ≤ n) :
    ¬ ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
      0 ≤ radius (root k (datum a k)) u v ho := by
  obtain ⟨u,v,he,hu,hv⟩ := pair a (hk.trans_le hkn)
  exact fun h => no_support a hk (datum_pos a hk hkn a) he
    (latitude a hk hkn hu) (latitude a hk hkn hv)
    (root_support k (smooth_datum a k) (datum_pos a hk hkn) h)

end ChristoffelMinkowski.Paper.Quartic

