module

public import ChristoffelMinkowski.Divergence
public import ChristoffelMinkowski.SupportData

/-!
# The Minkowski identity in Section 5 of Guan and Ma

We use the unnormalized elementary symmetric polynomials. Differentiating
in the direction of the constant function amounts to adding the same
number to every principal radius. The trace of the Newton tensor then
follows by counting the monomials in this derivative.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
namespace ChristoffelMinkowski.Spherical

variable {n l : ℕ}

/-- A set of size l + 1 with a marked element corresponds to a set of
size l and a choice of one of its n − l missing elements. -/
theorem sum_erase_monomials (l : ℕ) (r : Fin n → ℝ) :
    (∑ T ∈ univ.powersetCard (l + 1), ∑ i ∈ T, ∏ j ∈ T.erase i, r j) =
      ((n : ℝ) - l) * pk l r := by
  calc
    _ = ∑ T ∈ univ.powersetCard l, ∑ _i ∈ Tᶜ, ∏ j ∈ T, r j := by
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun a _ => ⟨a.1.erase a.2, a.2⟩)
        (fun a _ => ⟨insert a.2 a.1, a.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨T, i⟩ h
        obtain ⟨hT, hi⟩ := mem_sigma.mp h
        refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
          mem_compl.mpr (notMem_erase i T)⟩
        exact (card_erase_of_mem hi).trans (by rw [(mem_powersetCard.mp hT).2, Nat.add_sub_cancel])
      · rintro ⟨T, i⟩ h
        obtain ⟨hT, hi⟩ := mem_sigma.mp h
        refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self _ _⟩
        exact (card_insert_of_notMem (mem_compl.mp hi)).trans
          (congrArg (· + 1) (mem_powersetCard.mp hT).2)
      · rintro ⟨T, i⟩ h
        change (⟨insert i (T.erase i), i⟩ : (_ : Finset (Fin n)) × Fin n) = _
        rw [insert_erase (mem_sigma.mp h).2]
      · rintro ⟨T, i⟩ h
        change (⟨(insert i T).erase i, i⟩ : (_ : Finset (Fin n)) × Fin n) = _
        rw [erase_insert (mem_compl.mp (mem_sigma.mp h).2)]
      · exact fun _ _ => rfl
    _ = _ := by
      rw [pk, mul_sum]
      refine sum_congr rfl fun T hT => ?_
      have hc : l ≤ n := by
        simpa [(mem_powersetCard.mp hT).2] using card_le_univ T
      rw [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin,
        (mem_powersetCard.mp hT).2, Nat.cast_sub hc]

/-- The derivative of the elementary symmetric polynomial when every
radius increases at unit speed. The formula also holds at zero radii. -/
theorem pk_derivative_one (l : ℕ) (r : Fin n → ℝ) :
    fderiv ℝ (pk (l + 1)) r 1 = ((n : ℝ) - l) * pk l r := by
  have h (T : Finset (Fin n)) :
      HasDerivAt (fun t : ℝ => ∏ i ∈ T, (r i + t))
        (∑ i ∈ T, ∏ j ∈ T.erase i, r j) 0 := by
    simpa using HasDerivAt.fun_finsetProd (u := T) (f := fun i (t : ℝ) => r i + t)
      (f' := fun _ => 1) (fun i _ => (hasDerivAt_id' (0 : ℝ)).const_add (r i))
  have hd : HasDerivAt (fun t : ℝ => pk (l + 1) (fun i => r i + t)) (((n : ℝ) - l) * pk l r) 0 := by
    rw [← sum_erase_monomials]
    exact HasDerivAt.fun_sum fun T _ => h T
  have hr : HasDerivAt (fun t : ℝ => r + t • (1 : Fin n → ℝ)) 1 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (1 : Fin n → ℝ)).const_add r
  have hf : HasFDerivAt (pk (l + 1)) (fderiv ℝ (pk (l + 1)) r) (r + (0 : ℝ) • (1 : Fin n → ℝ)) := by
    simpa using (differentiable_pk (l + 1) r).hasFDerivAt
  have he (t : ℝ) : r + t • (1 : Fin n → ℝ) = fun i => r i + t := by
    funext i
    simp
  have hc := hf.comp_hasDerivAt 0 hr
  simp only [Function.comp_def, he] at hc
  exact hc.unique hd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S L : E →L[ℝ] C(Directions n, ℝ)}
    {s : Directions n → ℝ} {r : Directions n → Fin n → ℝ}

/-- The linearization in the constant direction is the trace of the
Newton tensor for the polynomial of degree l + 1. -/
theorem NewtonTensor.constant_linearization (N : NewtonTensor S L)
    (hoff : ∀ u i j, i ≠ j → N.p u i j = 0)
    (hdiag : ∀ u i, N.p u i i = fderiv ℝ (pk (l + 1)) (r u) (Pi.single i 1))
    (v : E) (hv : ∀ u, S v u = 1) (hzero : ∀ u, N.hessian v u = 0)
    (u : Directions n) : L v u = ((n : ℝ) - l) * pk l (r u) := by
  rw [N.principal_linearization (hoff u) (hdiag u), ← pk_derivative_one]
  congr 1
  funext i
  simp [hzero, hv]

/-- The Minkowski identity for the support function s in a principal
orthonormal frame. -/
theorem minkowski_identity (N : NewtonTensor S L)
    (hoff : ∀ u i j, i ≠ j → N.p u i j = 0)
    (hdiag : ∀ u i, N.p u i i = fderiv ℝ (pk (l + 1)) (r u) (Pi.single i 1))
    (x v : E) (hx : ∀ u, S x u = s u)
    (hr : ∀ u i, N.hessian x u (N.frame u i) (N.frame u i) + s u = r u i)
    (hv : ∀ u, S v u = 1) (hzero : ∀ u, N.hessian v u = 0) :
    ((n : ℝ) - l) * (∫ u : Directions n, s u * pk l (r u) ∂area n) =
      ((l : ℝ) + 1) * (∫ u : Directions n, pk (l + 1) (r u) ∂area n) := by
  have h := N.first_variation hoff hdiag x v (by simpa only [hx] using hr)
  have he : ⇑(L v) = fun u => ((n : ℝ) - l) * pk l (r u) :=
    funext (N.constant_linearization hoff hdiag v hv hzero)
  rw [he, pairing_scale] at h
  simpa only [pairing, hx, hv, one_mul, Nat.cast_add, Nat.cast_one] using h

open scoped RealInnerProductSpace
open Homotopy WeakLimit Metric

/-- Compatibility of the tensor components with the spherical Hessian
computed along great circles. -/
def NewtonTensor.SphericalHessian (N : NewtonTensor S L) : Prop :=
  ∀ y (u w : Directions n) (ho : ⟪u.val, w.val⟫ = 0),
    HasRadius u w ho (S y) (N.hessian y u (tangent u w ho) (tangent u w ho) + S y u)

/-- At each normal the frame diagonalizes the support Hessian. It may
vary freely within an eigenspace of dimension greater than one. -/
def NewtonTensor.PrincipalFrame (N : NewtonTensor S L) (A : Support (Ambient n) n) : Prop :=
  ∀ (u w : Directions n) (ho : ⟪u.val, w.val⟫ = 0),
    HasRadius u w ho (fun z => A.s z.val)
      (∑ i, A.radii u i * ⟪N.frame u i, tangent u w ho⟫ ^ 2)

/-- We use the frames in the support structure. -/
theorem NewtonTensor.principalFrame_of_choice (N : NewtonTensor S L) (A : Support (Ambient n) n)
    (he : ∀ u, N.frame u = (A.principal u).choose) : N.PrincipalFrame A := by
  intro u w ho
  rw [he]
  exact (A.principal u).choose_spec w ho

/-- In an ordered principal frame, the diagonal entries recover the radii
of the given support function, even when some radii vanish. -/
theorem NewtonTensor.support_diagonal (N : NewtonTensor S L) (hN : N.SphericalHessian)
    (A : Support (Ambient n) n) (x : E) (hx : ∀ u, S x u = A.s u.val)
    (he : N.PrincipalFrame A) (u : Directions n) (i : Fin n) :
    N.hessian x u (N.frame u i) (N.frame u i) + A.s u.val = A.radii u i := by
  let e := N.frame u
  let w : Directions n := ⟨e i, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪u.val, w.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  have ht : tangent u w ho = e i := rfl
  have h := hN x u w ho
  rw [funext hx, ht] at h
  have hr : HasRadius u w ho (fun z => A.s z.val) (A.radii u i) := by
    simpa only [ht, e, OrthonormalBasis.inner_eq_ite, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using
      he u w ho
  exact radius_unique h hr

/-- The constant support function has vanishing Hessian. We first test
the quadratic form on unit tangent vectors and then polarize. -/
theorem NewtonTensor.constant_hessian (N : NewtonTensor S L) (hN : N.SphericalHessian)
    (v : E) (hv : ∀ u, S v u = 1) (u : Directions n)
    (hs : ∀ a b, N.hessian v u a b = N.hessian v u b a) :
    N.hessian v u = 0 := by
  have hu (z : Tangent u) (hz : ‖z‖ = 1) : N.hessian v u z z = 0 := by
    let w : Directions n := ⟨z.val, by rw [mem_sphere, dist_zero_right]; exact hz⟩
    have ho : ⟪u.val, w.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.prop
    have h := hN v u w ho
    rw [funext hv] at h
    exact add_right_cancel (show N.hessian v u z z + 1 = 0 + 1 by
      rw [zero_add]
      exact radius_unique h (radius_constant 1))
  have hz (z : Tangent u) : N.hessian v u z z = 0 := by
    by_cases h : z = 0
    · simp [h]
    have hne := (norm_pos_iff.mpr h).ne'
    have h' := hu (‖z‖⁻¹ • z) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hne])
    simpa only [map_smul, smul_apply, smul_eq_mul, mul_eq_zero,
      inv_ne_zero hne, false_or] using h'
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  have h := hz (a + b)
  simp only [map_add, add_apply, hz, hs b a, add_zero, zero_add] at h
  change N.hessian v u a b = 0
  exact (add_self_eq_zero.mp h)

/-- The Minkowski identity for the support structure of Section 7,
with its principal radii defined by differentiation on great circles. -/
theorem minkowski_identity_of_support (A : Support (Ambient n) n)
    (N : NewtonTensor S L) (hN : N.SphericalHessian)
    (he : N.PrincipalFrame A)
    (hoff : ∀ u i j, i ≠ j → N.p u i j = 0)
    (hdiag : ∀ u i, N.p u i i = fderiv ℝ (pk (l + 1)) (A.radii u) (Pi.single i 1))
    (x v : E) (hx : ∀ u, S x u = A.s u.val) (hv : ∀ u, S v u = 1)
    (hs : ∀ u a b, N.hessian v u a b = N.hessian v u b a) :
    ((n : ℝ) - l) * (∫ u : Directions n, A.s u.val * pk l (A.radii u) ∂area n) =
      ((l : ℝ) + 1) * (∫ u : Directions n, pk (l + 1) (A.radii u) ∂area n) :=
  minkowski_identity N hoff hdiag x v hx (N.support_diagonal hN A x hx he) hv
    (fun u => N.constant_hessian hN v hv u (hs u))

end ChristoffelMinkowski.Spherical
