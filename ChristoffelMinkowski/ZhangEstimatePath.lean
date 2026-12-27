module

public import ChristoffelMinkowski.ZhangSymbol
public import ChristoffelMinkowski.ZhangComposition

/-!
# The segment of supports from the ball to a given body

The support and its radius form remain positive along this segment.
The ambient Hessians form a compact subset of the admissible cone.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α R C B t : ℝ} {f g : Ambient n → ℝ}

def path (f : Ambient n → ℝ) (t : ℝ) : Ambient n → ℝ :=
  (1-t) • (fun x : Ambient n => ‖x‖) + t • f

@[simp] theorem path_zero (f : Ambient n → ℝ) :
    path f 0 = (fun x : Ambient n => ‖x‖) := by simp [path]

@[simp] theorem path_one (f : Ambient n → ℝ) : path f 1 = f := by simp [path]

theorem path_regular (hf : Regular f) (t : ℝ) : Regular (path f t) :=
  ((ball_regular n).smul (1-t)).add (hf.smul t)

private theorem positive_weights {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0:ℝ) 1) : 0 < (1-t)*x + t*y := by
  rcases ht.1.eq_or_lt with he|h
  · simpa [← he] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)

theorem path_positive (hf : Regular f) (hp : Positive f) (ht : t ∈ Icc (0:ℝ) 1) :
    Positive (path f t) where
  value u := positive_weights ((ball_positive n).value u) (hp.value u) ht
  tangent u v h := by
    rw [path,second_add ((ball_regular n).smul _) (hf.smul _),
      second_smul (ball_regular n),second_smul hf]
    exact positive_weights ((ball_positive n).tangent u v h) (hp.tangent u v h) ht

theorem path_hessian (hf : Regular f) (t : ℝ) (u : Directions n) :
    hessianMatrix (path f t) u.val = (1-t) • hessianMatrix (fun x : Ambient n => ‖x‖) u.val +
      t • hessianMatrix f u.val := by
  rw [path,hessian_add ((ball_regular n).smul _) (hf.smul _),
    hessian_smul (ball_regular n),hessian_smul hf]

theorem path_hessian_continuous (hf : Regular f) :
    Continuous (fun p : ℝ × Directions n => hessianMatrix (path f p.1) p.2.val) := by
  simp only [path_hessian hf]
  exact ((continuous_const.sub continuous_fst).smul
    ((ball_regular n).cont_matrix.comp continuous_snd)).add
    (continuous_fst.smul (hf.cont_matrix.comp continuous_snd))

theorem ball_bound (n : ℕ) (hα : 0 < α) (ha : α < 1) :
    ∃ C, Bound α C (fun x : Ambient n => ‖x‖) :=
  bound_of_smooth (ball_regular n) (fun _ hx => contDiffAt_norm ℝ hx) hα ha

theorem path_bound_of (hb : Bound α C (fun x : Ambient n => ‖x‖)) (hf : Bound α R f)
    (ht : t ∈ Icc (0:ℝ) 1) : Bound α (max C R) (path f t) := by
  apply ((hb.smul (1-t)).add (hf.smul t)).mono
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (le_max_left C R) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (le_max_right C R) ht.1)).trans ?_
  rw [← add_mul, sub_add_cancel, one_mul]

theorem path_bound (hα : 0 < α) (ha : α < 1) (hf : Bound α R f) :
    ∃ C > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, Bound α C (path f t) := by
  obtain ⟨C,hb⟩ := ball_bound n hα ha
  exact ⟨max 1 (max C R),one_pos.trans_le (le_max_left _ _),
    fun _ ht => (path_bound_of hb hf ht).mono (le_max_right _ _)⟩

theorem path_elliptic (hk : 0 < k) (hkn : k ≤ n) (hf : Regular f) (hp : Positive f) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ t ∈ Icc (0:ℝ) 1,
      UniformlyEllipticOn univ (fun u : Directions n =>
        coeff k (hessianMatrix (path f t) u.val)) l L := by
  let H := fun p : ℝ × Directions n => hessianMatrix (path f p.1) p.2.val
  let K := H '' (Icc (0:ℝ) 1 ×ˢ univ)
  have hc : IsCompact K := (isCompact_Icc.prod isCompact_univ).image (path_hessian_continuous hf)
  have hm : ∀ M ∈ K, M.IsSymm ∧ M ∈ Hessian.cone (n+1) k := by
    rintro _ ⟨⟨t,u⟩,⟨ht,_⟩,rfl⟩
    exact ⟨(path_regular hf t).symmetric, in_cone hkn (path_regular hf t)
      (path_positive hf hp ht) u⟩
  obtain ⟨l,L,hl,hL,h⟩ := coeff_elliptic hk hkn hc hm
  exact ⟨l,L,hl,hL,fun t ht => h _ (fun u => ⟨(t,u),⟨ht,mem_univ _⟩,rfl⟩)⟩

/-- A common interior estimate for the linearized equations, still
including a uniform bound on the solution. -/
theorem path_schauder (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hf : Bound α R f) (hp : Positive f) :
    ∃ C > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ {g : Ambient n → ℝ} {B : ℝ}, Regular g →
      (∀ u : Directions n, ‖g u.val‖ ≤ B) → Control α B (D k (path f t) g) →
      Bound α (C * B) g := by
  obtain ⟨Q,_,hQ⟩ := path_bound hα ha hf
  obtain ⟨M,hM,hctrl⟩ := Control.smooth α Q n (coeff_smooth k n)
  obtain ⟨l,L,hl,hL,he⟩ := path_elliptic hk hkn hf.toRegular hp
  obtain ⟨C,hC,h⟩ := schauder (hk.trans_le hkn) hα ha hl hL hM
  refine ⟨C,hC,?_⟩
  intro t ht g B hg hv hd
  refine h (hctrl _ (hQ t ht).hessian) (he t ht) hg hd.nonneg hv ?_
  simpa only [Function.comp_apply, coeff_contract] using hd

end ChristoffelMinkowski.Zhang
