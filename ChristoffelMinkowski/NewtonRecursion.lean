module

public import ChristoffelMinkowski.NewtonInequality

/-!
# Newton transformations and their derivatives

The Newton transformation Tₖ is the differential of pₖ₊₁. In a principal
frame its ith diagonal entry is the polynomial pₖ with the ith variable
omitted. We differentiate the matrix recursion at a diagonal matrix.
No differentiability of a field of principal frames is needed.
-/

@[expose] public section
noncomputable section

open Finset
namespace ChristoffelMinkowski.Spherical.Newton

open NewtonInequality
variable {n : ℕ}

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def coeff (k : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ := P (univ.erase i) k x

theorem coeff_zero (x : Fin n → ℝ) (i : Fin n) : coeff 0 x i = 1 := by
  simp [coeff, P]

theorem coeff_rec (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    coeff (k + 1) x i = pk (k + 1) x - coeff k x i * x i := by
  have he := P_insert k x (notMem_erase i univ)
  rw [insert_erase (mem_univ i)] at he
  change _ = P univ (k + 1) x - _
  rw [he, coeff, coeff, mul_comm, add_sub_cancel_right]

theorem coeff_eq (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    coeff k x i = fderiv ℝ (pk (k + 1)) x (Pi.single i 1) := by
  let v : Fin n → ℝ := Pi.single i 1
  have hs (j : ℕ) (t : ℝ) : coeff j (x + t • v) i = coeff j x i := by
    unfold coeff P
    refine sum_congr rfl fun s h => prod_congr rfl fun m hm => ?_
    have hne := (mem_erase.mp ((mem_powersetCard.mp h).1 hm)).1
    simp [v, hne]
  have h (t : ℝ) : pk (k + 1) (x + t • v) = pk (k + 1) x + t * coeff k x i := by
    have h₁ := coeff_rec k (x + t • v) i
    rw [hs, hs, show (x + t • v) i = x i + t by simp [v]] at h₁
    linarith [coeff_rec k x i]
  have hd : HasDerivAt (fun t : ℝ => pk (k + 1) (x + t • v))
      (fderiv ℝ (pk (k + 1)) x v) 0 :=
    (differentiable_pk _ x).hasFDerivAt.hasLineDerivAt v
  rw [funext h] at hd
  simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (coeff k x i)).const_add
    (pk (k + 1) x)).unique hd)

theorem coeff_sum (k : ℕ) (x w : Fin n → ℝ) :
    (∑ i, coeff k x i * w i) = fderiv ℝ (pk (k + 1)) x w := by
  have he : (∑ i, w i • (Pi.single i 1 : Fin n → ℝ)) = w := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => arg 2; rw [← he]
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_eq, map_smul, smul_eq_mul, mul_comm]

def diag (x : Fin n → ℝ) : Mat n := fun i j => if i = j then x i else 0
def diagonal (M : Mat n) (i : Fin n) := M i i

def step (T A : Mat n) (i j : Fin n) := ∑ m, T i m * A m j

def scalar (k : ℕ) (T A : Mat n) := (∑ i, step T A i i) / ((k : ℝ) + 1)

def tensor : ℕ → Mat n → Mat n
  | 0, _ => diag 1
  | k + 1, A => fun i j =>
      (if i = j then scalar k (tensor k A) A else 0) - step (tensor k A) A i j

theorem step_diag (x y : Fin n → ℝ) (i j : Fin n) :
    step (diag x) (diag y) i j = if i = j then x i * y i else 0 := by
  simp only [step, diag, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases h : i = j <;> simp [h]

theorem scalar_diag (k : ℕ) (x : Fin n → ℝ) :
    scalar k (diag (coeff k x)) (diag x) = pk (k + 1) x := by
  simp only [scalar, step_diag, ite_true]
  apply (div_eq_iff (by positivity : (k : ℝ) + 1 ≠ 0)).mpr
  rw [mul_comm, show pk (k + 1) x = P univ (k + 1) x from rfl, sum_marked]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem tensor_diag (k : ℕ) (x : Fin n → ℝ) :
    tensor k (diag x) = diag (coeff k x) := by
  induction k with
  | zero => simp [tensor, show coeff 0 x = 1 from funext (coeff_zero x)]
  | succ k ih =>
    funext i j
    simp only [tensor, ih, scalar_diag, step_diag]
    by_cases h : i = j <;> simp [h, diag, coeff_rec]

/-- At diagonal A the derivative of Tₖ in direction H. -/
def variation (x : Fin n → ℝ) (H : Mat n) : ℕ → Mat n
  | 0 => 0
  | k + 1 => fun i j =>
    (if i = j then fderiv ℝ (pk (k + 1)) x (diagonal H) else 0) -
      (variation x H k i j * x j + coeff k x i * H i j)

theorem coeff_deriv (k : ℕ) (x : Fin n → ℝ) (H : Mat n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => coeff k (x + t • diagonal H) i) (variation x H k i i) 0 := by
  induction k with
  | zero => simpa [variation, coeff_zero] using (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  | succ k ih =>
    have hd : HasDerivAt (fun t : ℝ => pk (k + 1) (x + t • diagonal H))
        (fderiv ℝ (pk (k + 1)) x (diagonal H)) 0 :=
      (differentiable_pk _ x).hasFDerivAt.hasLineDerivAt _
    have hi : HasDerivAt (fun t : ℝ => (x + t • diagonal H) i) (H i i) 0 := by
      simpa [diagonal] using ((hasDerivAt_id' (0 : ℝ)).mul_const (H i i)).const_add (x i)
    simpa only [coeff_rec, variation, ite_true, zero_smul, add_zero] using! hd.sub (ih.mul hi)

theorem step_deriv {A T : ℝ → Mat n} {x y : Fin n → ℝ} {H U : Mat n}
    (hA : A 0 = diag x) (hT : T 0 = diag y)
    (hd : ∀ i j, HasDerivAt (fun t => A t i j) (H i j) 0)
    (ht : ∀ i j, HasDerivAt (fun t => T t i j) (U i j) 0) (i j : Fin n) :
    HasDerivAt (fun t => step (T t) (A t) i j) (U i j * x j + y i * H i j) 0 := by
  have hh := HasDerivAt.fun_sum (u := univ) (fun m _ => (ht i m).mul (hd m j))
  simpa [step, hA, hT, diag, mul_ite, ite_mul, sum_add_distrib] using! hh

theorem scalar_deriv {A : ℝ → Mat n} {x : Fin n → ℝ} {H : Mat n}
    (hA : A 0 = diag x) (hd : ∀ i j, HasDerivAt (fun t => A t i j) (H i j) 0)
    (k : ℕ)
    (ht : ∀ i j, HasDerivAt (fun t => tensor k (A t) i j) (variation x H k i j) 0) :
    HasDerivAt (fun t => scalar k (tensor k (A t)) (A t))
      (fderiv ℝ (pk (k + 1)) x (diagonal H)) 0 := by
  have hT : tensor k (A 0) = diag (coeff k x) := by rw [hA, tensor_diag]
  have hh := HasDerivAt.fun_sum (u := univ) fun i _ =>
    step_deriv (T := fun t => tensor k (A t)) hA hT hd ht i i
  have hi (i) : HasDerivAt (fun t : ℝ => (x + t • diagonal H) i) (H i i) 0 := by
    simpa [diagonal] using ((hasDerivAt_id' (0 : ℝ)).mul_const (H i i)).const_add (x i)
  have hc := HasDerivAt.fun_sum (u := univ) fun i _ => (coeff_deriv k x H i).mul (hi i)
  have he (z : Fin n → ℝ) :
      ∑ i, coeff k z i * z i = ((k : ℝ) + 1) * pk (k + 1) z := by
    change _ = ((k : ℝ) + 1) * P univ (k + 1) z
    rw [sum_marked]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hf : HasDerivAt (fun t : ℝ => pk (k + 1) (x + t • diagonal H))
      (fderiv ℝ (pk (k + 1)) x (diagonal H)) 0 :=
    (differentiable_pk _ x).hasFDerivAt.hasLineDerivAt _
  have hc' : HasDerivAt (fun t : ℝ => ((k : ℝ) + 1) * pk (k + 1) (x + t • diagonal H))
      (∑ i, (variation x H k i i * x i + coeff k x i * H i i)) 0 := by
    simpa only [Pi.mul_apply, zero_smul, add_zero, he] using hc
  refine (hh.div_const ((k : ℝ) + 1)).congr_deriv ?_
  rw [hc'.unique (hf.const_mul _), mul_div_cancel_left₀ _ (by positivity)]

theorem tensor_deriv {A : ℝ → Mat n} {x : Fin n → ℝ} {H : Mat n}
    (hA : A 0 = diag x) (hd : ∀ i j, HasDerivAt (fun t => A t i j) (H i j) 0)
    (k : ℕ) (i j : Fin n) :
    HasDerivAt (fun t => tensor k (A t) i j) (variation x H k i j) 0 := by
  induction k generalizing i j with
  | zero => exact hasDerivAt_const _ _
  | succ k ih =>
    have hT : tensor k (A 0) = diag (coeff k x) := by rw [hA, tensor_diag]
    have hs := step_deriv (T := fun t => tensor k (A t)) hA hT hd ih i j
    have hc := scalar_deriv hA hd k ih
    by_cases h : i = j
    · simpa only [tensor, variation, ite_eq_left h] using! hc.sub hs
    · simpa only [tensor, variation, ite_eq_right h] using! (hasDerivAt_const _ (0 : ℝ)).sub hs

/-- Codazzi cancels the two derivatives of the support Hessian. The
remaining term is the divergence of the preceding Newton tensor. -/
theorem divergence_free (x : Fin n → ℝ) (H : Fin n → Mat n)
    (hcod : ∀ i j, H j i i = H i i j) (k : ℕ) (j : Fin n) :
    ∑ i, variation x (H i) k i j = 0 := by
  induction k with
  | zero => simp [variation]
  | succ k ih =>
    simp only [variation, sum_sub_distrib, sum_add_distrib, sum_ite_eq',
      mem_univ, ite_true, ← Finset.sum_mul, ih, zero_mul, zero_add]
    rw [← coeff_sum]
    exact sub_eq_zero.mpr (sum_congr rfl fun i _ => congrArg (coeff k x i * ·) (hcod i j))

end ChristoffelMinkowski.Spherical.Newton
