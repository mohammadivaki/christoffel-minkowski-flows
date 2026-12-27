module

public import ChristoffelMinkowski.Stokes
public import ChristoffelMinkowski.Orbit
import Mathlib.Tactic.Ring

/-!
# Area density and first variation in an ambient representation

We evaluate the density by the Newton recursion. In a principal frame this
is the elementary symmetric polynomial of the radii. Differentiating the
matrix recursion in a fixed frame gives the linearization, even at repeated
principal radii.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Newton

open WeakLimit

variable {n : ℕ} {s g : Ambient n → ℝ} {u : Directions n} {r : Fin n → ℝ}

/-- The degree k area density of the restriction of s to the unit sphere. -/
def density : ℕ → (Ambient n → ℝ) → Directions n → ℝ
  | 0, _, _ => 1
  | l + 1, s, u => ambientScalar l (fun w => ambientTensor s l u.val (ambientR s u.val w))

theorem density_succ (l : ℕ) (s : Ambient n → ℝ) (u : Directions n) :
    density (l + 1) s u =
      ambientScalar l (fun w => ambientTensor s l u.val (ambientR s u.val w)) := rfl

theorem Frame.density_eq {a : Fin n → Ambient n} (ha : Frame u.val a)
    (l : ℕ) (s : Ambient n → ℝ) :
    density (l+1) s u = scalar l (tensor l (fun i j => form s u.val (a i) (a j)))
      (fun i j => form s u.val (a i) (a j)) := by
  rw [density_succ, ambientScalar, scalar, ((ha.newton s l).comp (ha.radii s)).trace ha]

private theorem tangent_frame (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    Frame u.val (fun i => (e i).val) := by
  have hp (i) : ⟪u.val,(e i).val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  refine ⟨norm_eq_of_mem_sphere u, hp, e.inner_eq_ite, ?_⟩
  intro y
  let v : Tangent u := ⟨project u.val y, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (project_normal (norm_eq_of_mem_sphere u) y)⟩
  have he (i) : ⟪e i,v⟫ = ⟪(e i).val,y⟫ := by
    change ⟪(e i).val,project u.val y⟫ = _
    rw [project, inner_sub_right, real_inner_smul_right, real_inner_comm u.val (e i).val,
      hp i, mul_zero, sub_zero]
  have h := e.sum_repr' v
  simp only [he] at h
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using!
    congrArg (fun z : Tangent u => z.val) h

/-- Polarization identifies the full matrix in the frame from PrincipalRadii. -/
theorem principal_form (hs : Smooth s)
    (hr : PrincipalRadii (fun u => s u.val) u r) :
    ∃ a : Fin n → Ambient n, Frame u.val a ∧
      (fun i j => form s u.val (a i) (a j)) = diag r := by
  obtain ⟨_, e, he⟩ := hr
  have hq (v : Tangent u) :
      form s u.val v.val v.val = ∑ i, r i * ⟪e i,v⟫ ^ 2 := by
    by_cases hv : v = 0
    · simp [hv, form]
    let w := ‖v‖⁻¹ • v
    have hn : ‖w‖ = 1 := by rw [show w = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    let d : Directions n := ⟨w.val, by rw [mem_sphere, dist_zero_right]; exact hn⟩
    have ho : ⟪u.val, d.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
    have h := radius_unique (has_radius hs u d ho) (he d ho)
    have hw : form s u.val w.val w.val = ∑ i, r i * ⟪e i,w⟫ ^ 2 := by
      have hh : ⟪w.val, w.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, show ‖w.val‖ = 1 from hn, one_pow]
      rw [form, hh]
      refine Eq.trans ?_ h
      rw [hess_apply]
      change _ = fderiv ℝ (fderiv ℝ s) u.val w.val w.val - _ * ⟪w.val,w.val⟫ + _
      rw [hh]
      ring
    have hx : v = ‖v‖ • w := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm
    conv_lhs => rw [hx]
    calc
      _ = ‖v‖ ^ 2 * form s u.val w.val w.val := by
        simp only [form, Submodule.coe_smul_of_tower, map_smul, smul_apply, smul_eq_mul,
          real_inner_smul_left, real_inner_smul_right]
        ring
      _ = _ := by
        rw [hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [hx, real_inner_smul_right]
        ring
  refine ⟨_, tangent_frame e, ?_⟩
  funext i j
  have hp : form s u.val (e i + e j : Tangent u).val (e i + e j : Tangent u).val =
      form s u.val (e i).val (e i).val + form s u.val (e j).val (e j).val +
        2 * form s u.val (e i).val (e j).val := by
    simp only [form, Submodule.coe_add, map_add, add_apply, inner_add_left, inner_add_right,
      (hs u).isSymmSndFDerivAt (by simp) (e i).val (e j).val, real_inner_comm (e i).val (e j).val]
    ring
  rw [hq, hq, hq] at hp
  have hm : form s u.val (e i).val (e j).val = ∑ m, r m * ⟪e m,e i⟫ * ⟪e m,e j⟫ := by
    have ht : (∑ m, r m * ⟪e m,e i + e j⟫ ^ 2) =
        (∑ m, r m * ⟪e m,e i⟫ ^ 2) + (∑ m, r m * ⟪e m,e j⟫ ^ 2) +
        2 * ∑ m, r m * ⟪e m,e i⟫ * ⟪e m,e j⟫ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [inner_add_right]; ring
    linarith
  rw [hm]
  simp [OrthonormalBasis.inner_eq_ite, mul_ite, diag]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem density_eq (k : ℕ) (hs : Smooth s)
    (hr : PrincipalRadii (fun u => s u.val) u r) :
    density k s u = pk k r := by
  cases k with
  | zero => rw [density, pk_zero]
  | succ l =>
    obtain ⟨a, ha, he⟩ := principal_form hs hr
    rw [ha.density_eq, he, tensor_diag, scalar_diag]

theorem form_affine (hs : Smooth s) (hg : Smooth g) (u : Directions n) (a b : Ambient n)
    (t : ℝ) :
    form (fun w => s w + t * g w) u.val a b =
      form s u.val a b + t * form g u.val a b := by
  have hd : fderiv ℝ (fun w => s w + t * g w) =ᶠ[𝓝 u.val]
      (fun w => fderiv ℝ s w + t • fderiv ℝ g w) := by
    filter_upwards [((hs u).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
        ((hg u).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with w hw hw'
    have h := hw.differentiableAt one_ne_zero
    have h' := hw'.differentiableAt one_ne_zero
    rw [fderiv_fun_add (g := fun w => t * g w) h (h'.const_mul t), fderiv_const_mul h']
  have hs' := ((hs u).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hg' := ((hg u).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [form, hd.fderiv_eq, hd.self_of_nhds, fderiv_fun_add (g := fun w => t • fderiv ℝ g w) hs' (hg'.const_smul t),
    fderiv_fun_const_smul hg']
  simp only [form, add_apply, smul_apply, smul_eq_mul]
  ring

theorem form_component (B : Support (Ambient n) n) (u : Directions n)
    (g : Ambient n → ℝ) (i : Fin n) :
    form g u.val (direction B u i) (direction B u i) = component B g u i := by
  rw [component, hess_apply, form, direction]
  change _ + _ * ⟪basis B u i,basis B u i⟫ = _
  rw [OrthonormalBasis.inner_eq_ite, ite_eq_left rfl]
  ring

theorem density_derivative (B : Support (Ambient n) n) (l : ℕ) (hg : Smooth g)
    (u : Directions n) :
    HasDerivAt (fun t : ℝ => density (l+1) (fun w => B.s w + t * g w) u)
      (operator B l g u) 0 := by
  let a := direction B u
  let A := fun (t : ℝ) (i j : Fin n) =>
    form (fun w => B.s w + t * g w) u.val (a i) (a j)
  let H := fun i j => form g u.val (a i) (a j)
  have ha := Frame.of_basis B u
  have he (t : ℝ) : density (l+1) (fun w => B.s w + t * g w) u =
      scalar l (tensor l (A t)) (A t) := ha.density_eq _ _
  have hA : A 0 = diag (B.radii u) := by
    funext i j
    refine Eq.trans ?_ (congrFun (congrFun (path_zero B u i) i) j)
    simp [A, path, a]
  have hd (i j) : HasDerivAt (fun t => A t i j) (H i j) 0 := by
    simp only [A, form_affine B.smooth hg]
    simpa only [one_mul] using!
      ((hasDerivAt_id' (0 : ℝ)).mul_const (H i j)).const_add (form B.s u.val (a i) (a j))
  simp_rw [he]
  refine (scalar_deriv hA hd l (tensor_deriv hA hd l)).congr_deriv ?_
  rw [← coeff_sum]
  simp only [diagonal, H, a, form_component, operator]

theorem newton_from_operator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S L : E →L[ℝ] C(Directions n, ℝ)) (B : Support (Ambient n) n) (l : ℕ)
    (hs : ∀ y, Smooth (extend (S y))) (hl : ∀ y u, L y u = operator B l (extend (S y)) u) :
    Nonempty (NewtonTensor S L) := by
  refine ⟨{
    frame := basis B
    gradient := fun y => grad (extend (S y))
    hessian := fun y => hess (extend (S y))
    p := fun u => diag (coeff l (B.radii u))
    dp := fun u => dTensor B u l
    symmetric := ?_
    divergence_free := fun u => sum_dTensor B u l
    linearization := ?_
    div := fun y z => ⟨fun u => fluxDiv B u l (extend (S y)) (extend (S z)),
      (stokes n B l _ _ (hs y) (hs z)).1⟩
    product_rule := ?_
    stokes := fun y z => (stokes n B l _ _ (hs y) (hs z)).2 }⟩
  · intro u i j
    by_cases he : i = j
    · subst j; rfl
    · simp [diag, he, Ne.symm he]
  · intro y u
    rw [hl]
    simp only [operator, component, diag, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, extend_dir]
  · intro y z u
    simpa only [extend_dir] using! flux_formula B u l (hs y) (hs z)

end ChristoffelMinkowski.Spherical.Newton
