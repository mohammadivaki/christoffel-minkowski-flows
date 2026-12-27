module

public import ChristoffelMinkowski.FullIntervalEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-!
# Round gradient and Hessian in Lemma 6.2

The radial extension is homogeneous of degree zero. Consequently its
first and second differentials restrict to the covariant derivatives
on the unit sphere. For the spatial estimate we compare the Hessians
by the same transport along the shorter great circle arc as in the
construction of the Bellman extension.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

namespace Round

variable (x y : Directions n)

/-- Parallel transport along a shorter great circle arc. At antipodal
points the two tangent spaces coincide and the formula gives the identity. -/
def shift (v : Tangent x) : Ambient n :=
  v.val - (⟪y.val,v.val⟫ / (1 + ⟪x.val,y.val⟫)) • (x.val + y.val)

theorem shift_tangent (v : Tangent x) : shift x y v ∈ Tangent y := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  have hh : ⟪y.val,y.val⟫ = 1 := by simp
  by_cases hd : 1 + ⟪x.val,y.val⟫ = 0
  · have he : x.val + y.val = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm x.val y.val]
      simp only [hh,show ⟪x.val,x.val⟫ = 1 by simp]
      linarith
    have hg := congrArg (fun w : Ambient n => ⟪w,v.val⟫) he
    simp only [inner_add_left,Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop,
      zero_add,inner_zero_left] at hg
    rw [shift,he,smul_zero,sub_zero]
    exact hg
  rw [shift,inner_sub_right,real_inner_smul_right,inner_add_right,hh,real_inner_comm x.val y.val,
    add_comm _ (1:ℝ),div_mul_cancel₀ _ hd,sub_self]

theorem shift_norm (v : Tangent x) : ‖shift x y v‖ = ‖v‖ := by
  by_cases hd : 1 + ⟪x.val,y.val⟫ = 0
  · simp [shift,hd]
  have hs : ⟪x.val+y.val,x.val+y.val⟫ = 2 * (1 + ⟪x.val,y.val⟫) := by
    rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm x.val y.val]
    simp only [show ⟪x.val,x.val⟫ = 1 by simp,show ⟪y.val,y.val⟫ = 1 by simp]
    ring
  have hg : ⟪x.val+y.val,v.val⟫ = ⟪y.val,v.val⟫ := by
    rw [inner_add_left,Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop,zero_add]
  change ‖shift x y v‖ = ‖v.val‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,shift,
    inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (x.val+y.val) v.val,hg,hs]
  field_simp
  ring

def transport : Tangent x →L[ℝ] Tangent y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ⟨shift x y v,shift_tangent x y v⟩
    map_add' := by
      intro v w
      apply Subtype.ext
      change shift x y (v+w) = shift x y v + shift x y w
      simp only [shift,Submodule.coe_add,inner_add_right,add_div,add_smul]
      abel
    map_smul' := by
      intro c v
      apply Subtype.ext
      change shift x y (c • v) = c • shift x y v
      simp only [shift,Submodule.coe_smul_of_tower,real_inner_smul_right,mul_div_assoc,
        smul_sub,smul_smul] }

theorem transport_norm (v : Tangent x) : ‖transport x y v‖ = ‖v‖ := shift_norm x y v

theorem displacement (hα : α ∈ Ioo (0:ℝ) 1) (v : Tangent x) :
    ‖v.val - (transport x y v).val‖ ≤ 2 * dist x y ^ α * ‖v‖ := by
  change ‖v.val - shift x y v‖ ≤ _
  rcases le_total (dist x y) 1 with hnear | hfar
  · have hd : 1 ≤ 1 + ⟪x.val,y.val⟫ := by
      have hh := abs_real_inner_le_norm x.val (x.val - y.val)
      rw [inner_sub_right,norm_eq_of_mem_sphere,one_mul,← dist_eq_norm] at hh
      have hx : ⟪x.val,x.val⟫ = 1 := by simp
      change dist x.val y.val ≤ 1 at hnear
      linarith [(le_abs_self _).trans hh]
    have ha : |⟪y.val,v.val⟫ / (1 + ⟪x.val,y.val⟫)| ≤ dist x y ^ α * ‖v‖ := by
      rw [abs_div,abs_of_pos (one_pos.trans_le hd)]
      refine (div_le_self (abs_nonneg _) hd).trans ?_
      have hh := abs_real_inner_le_norm (y.val - x.val) v.val
      rw [inner_sub_left,Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop,sub_zero,
        ← dist_eq_norm,dist_comm] at hh
      refine hh.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      change dist x y ≤ dist x y ^ α
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hnear hα.1.le hα.2.le
    have hb : ‖x.val+y.val‖ ≤ 2 := by
      exact (norm_add_le _ _).trans (by norm_num)
    rw [shift,sub_sub_cancel,norm_smul,Real.norm_eq_abs,mul_assoc,mul_comm (2:ℝ)]
    exact mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg dist_nonneg _) (norm_nonneg _))
  have hh := norm_sub_le v.val (shift x y v)
  rw [shift_norm] at hh
  change _ ≤ ‖v‖ + ‖v‖ at hh
  rw [← two_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right zero_le_two (Real.one_le_rpow hfar hα.1.le)) (norm_nonneg _))

end Round

namespace Round

variable (x y : Directions n) {f g : Ambient n → ℝ}

theorem grad_le (f : Ambient n → ℝ) : ‖Newton.grad f x‖ ≤ ‖fderiv ℝ f x.val‖ := by
  rw [Newton.grad,LinearIsometryEquiv.norm_map]
  exact ((fderiv ℝ f x.val).opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le _))

theorem grad_dist : dist (Newton.grad f x) (Newton.grad g x) ≤
    dist (iteratedFDeriv ℝ 1 f x.val) (iteratedFDeriv ℝ 1 g x.val) := by
  rw [Newton.grad,Newton.grad,dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map,
    AndrewsTime.dist_first]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a =>
    (fderiv ℝ f x.val - fderiv ℝ g x.val).le_opNorm a.val

abbrev Form (n : ℕ) := Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ

theorem hess_eq (hf : OnRays f) (v w : Tangent x) :
    Newton.hess f x v w = fderiv ℝ (fderiv ℝ f) x.val v.val w.val := by
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  rw [Newton.hess_apply,hf.radial hx,zero_mul,sub_zero]

theorem norm_form (A : Form n) (v w : Tangent x) :
    ‖A v.val w.val‖ ≤ ‖A‖ * ‖v‖ * ‖w‖ :=
  ((A v.val).le_opNorm w.val).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm v.val) (norm_nonneg _))

theorem hess_dist (hf : OnRays f) (hg : OnRays g) (v w : Tangent x) :
    dist (Newton.hess f x v w) (Newton.hess g x v w) ≤
    dist (iteratedFDeriv ℝ 2 f x.val) (iteratedFDeriv ℝ 2 g x.val) * ‖v‖ * ‖w‖ := by
  rw [hess_eq x hf,hess_eq x hg,dist_eq_norm,AndrewsTime.dist_second]
  exact norm_form x (fderiv ℝ (fderiv ℝ f) x.val - fderiv ℝ (fderiv ℝ g) x.val) v w

/-- Change of a fixed bilinear form when the two arguments are transported. -/
theorem move_form (hα : α ∈ Ioo (0:ℝ) 1) (A : Form n) (v w : Tangent x) :
    ‖A v.val w.val - A (transport x y v).val (transport x y w).val‖ ≤
      4 * ‖A‖ * dist x y ^ α * ‖v‖ * ‖w‖ := by
  let d := dist x y ^ α
  have hd : 0 ≤ d := Real.rpow_nonneg dist_nonneg _
  let a := (transport x y v).val
  let b := (transport x y w).val
  change ‖A v.val w.val - A a b‖ ≤ 4 * ‖A‖ * d * ‖v‖ * ‖w‖
  have ha : ‖a‖ = ‖v‖ := transport_norm x y v
  have he : A v.val w.val - A a b =
      A (v.val-a) w.val + A a (w.val-b) := by
    rw [map_sub,sub_apply,map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖A (v.val-a) w.val‖ ≤ ‖A‖ * (2*d*‖v‖) * ‖w‖ := by
    exact ((A (v.val-a)).le_opNorm w.val).trans (mul_le_mul_of_nonneg_right
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (displacement x y hα v) (norm_nonneg _)))
      (norm_nonneg _))
  have h₂ : ‖A a (w.val-b)‖ ≤ ‖A‖ * ‖v‖ * (2*d*‖w‖) := by
    refine ((A a).le_opNorm _).trans (mul_le_mul ?_ (displacement x y hα w)
      (norm_nonneg _) (by positivity))
    exact (A.le_opNorm a).trans_eq (by rw [ha])
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem compare_hess (hα : α ∈ Ioo (0:ℝ) 1) (hf : AndrewsTime.Control f α C C)
    (v w : Tangent x) :
    dist (Newton.hess f x v w) (Newton.hess f y (transport x y v) (transport x y w)) ≤
      5 * C * dist x y ^ α * ‖v‖ * ‖w‖ := by
  let A := fderiv ℝ (fderiv ℝ f) x.val
  let D := fderiv ℝ (fderiv ℝ f) y.val
  rw [hess_eq x hf.rays,hess_eq y hf.rays]
  refine (dist_triangle _ (D v.val w.val) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  have h₁ : ‖A v.val w.val - D v.val w.val‖ ≤ C * dist x y ^ α * ‖v‖ * ‖w‖ :=
    (norm_form x (A-D) v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hf.spatial x y) (norm_nonneg _)) (norm_nonneg _))
  have h₂ := (move_form x y hα D v w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf.second y) (by norm_num : (0:ℝ) ≤ 4))
        (Real.rpow_nonneg dist_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Round

/-- The round norms in Lemma 6.2. The bounds for the bilinear forms
are written on arbitrary pairs of tangent vectors. -/
structure Intrinsic (G : Graph W z I) (α C : ℝ) : Prop where
  bounded : ∀ t ∈ I, ∀ x : Directions n, ‖Newton.grad (G.ρ t) x‖ ≤ C ∧
    ∀ v w : Tangent x, ‖Newton.hess (G.ρ t) x v w‖ ≤ C * ‖v‖ * ‖w‖
  spatial : ∀ t ∈ I, ∀ x y : Directions n, ∀ v w : Tangent x,
    dist (Newton.hess (G.ρ t) x v w)
      (Newton.hess (G.ρ t) y (Round.transport x y v) (Round.transport x y w)) ≤
      5 * C * dist x y ^ α * ‖v‖ * ‖w‖
  gradient : ∀ t ∈ I, ∀ s ∈ I, ∀ x : Directions n,
    dist (Newton.grad (G.ρ t) x) (Newton.grad (G.ρ s) x) ≤ C * |t-s| ^ ((1+α)/2)
  hessian : ∀ t ∈ I, ∀ s ∈ I, ∀ x : Directions n, ∀ v w : Tangent x,
    dist (Newton.hess (G.ρ t) x v w) (Newton.hess (G.ρ s) x v w) ≤
      C * |t-s| ^ (α/2) * ‖v‖ * ‖w‖

theorem Derivatives.intrinsic {G : Graph W z I} (h : Derivatives G α C)
    (hg : G.RadiallyConstant) (hα : α ∈ Ioo (0:ℝ) 1) : Intrinsic G α C := by
  have hc t (ht : t ∈ I) := AndrewsTime.control_of_graph hg ht h.jets h.spatial
  constructor
  · intro t ht x
    refine ⟨(Round.grad_le x _).trans ((hc t ht).first x),fun v w => ?_⟩
    rw [Round.hess_eq x (hc t ht).rays]
    exact (Round.norm_form x _ v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hc t ht).second x) (norm_nonneg _)) (norm_nonneg _))
  · exact fun t ht x y => Round.compare_hess x y hα (hc t ht)
  · exact fun t ht s hs x => (Round.grad_dist x).trans (h.gradient t ht s hs x)
  · intro t ht s hs x v w
    exact (Round.hess_dist x (hc t ht).rays (hc s hs).rays v w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h.hessian t ht s hs x) (norm_nonneg _)) (norm_nonneg _))

end ChristoffelMinkowski.Spherical.FullInterval

