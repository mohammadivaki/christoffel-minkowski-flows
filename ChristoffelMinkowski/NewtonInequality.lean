module

public import ChristoffelMinkowski.Radii
public import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A supporting inequality for the elementary symmetric functions

Write Qⱼ = pⱼ / pⱼ₋₁. The harmonic mean recursion gives superadditivity
of each Qⱼ. After taking directional derivatives and summing the logarithmic
inequalities, equality forces the two traces to agree. Birkhoff's theorem
allows the two tensors to have different principal frames.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace ChristoffelMinkowski.NewtonInequality

variable {n k : ℕ} {x y : Fin n → ℝ} {s : Finset (Fin n)}

/-- Elementary symmetric polynomials on a subset of the indices. -/
def P (s : Finset (Fin n)) (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

theorem P_pos (hk : k ≤ s.card) (hx : ∀ i, 0 < x i) : 0 < P s k x :=
  sum_pos (fun _ _ => prod_pos fun i _ => hx i) (powersetCard_nonempty.mpr hk)

theorem P_insert (k : ℕ) (x : Fin n → ℝ) {i : Fin n} (hi : i ∉ s) :
    P (insert i s) (k + 1) x = P s (k + 1) x + x i * P s k x := by
  unfold P
  have hn {t : Finset (Fin n)} {a : ℕ} (ht : t ∈ s.powersetCard a) : i ∉ t :=
    fun h => hi ((mem_powersetCard.mp ht).1 h)
  rw [powersetCard_succ_insert hi, sum_union, sum_image, mul_sum]
  · exact congrArg (_ + ·) (sum_congr rfl fun t ht => prod_insert (hn ht))
  · intro t ht u hu he
    exact (erase_insert (hn ht)).symm.trans
      ((congrArg (fun a : Finset (Fin n) => a.erase i) he).trans (erase_insert (hn hu)))
  · refine disjoint_left.mpr fun t ht hm => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hm
    exact hn ht (mem_insert_self _ _)

/-- Count each monomial once for each marked index. -/
theorem sum_marked (s : Finset (Fin n)) (k : ℕ) (x : Fin n → ℝ) :
    ((k : ℝ) + 1) * P s (k + 1) x = ∑ i ∈ s, x i * P (s.erase i) k x := by
  calc
    _ = ∑ t ∈ s.powersetCard (k + 1), ∑ _i ∈ t, ∏ j ∈ t, x j := by
      rw [P, mul_sum]
      exact sum_congr rfl fun t ht => by
        rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      simp only [P, mul_sum]
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun a _ => ⟨a.2, a.1.erase a.2⟩)
        (fun a _ => ⟨insert a.1 a.2, a.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨t, i⟩ h
        obtain ⟨ht, hi⟩ := mem_sigma.mp h
        obtain ⟨hts, hcard⟩ := mem_powersetCard.mp ht
        exact mem_sigma.mpr ⟨hts hi, mem_powersetCard.mpr ⟨erase_subset_erase _ hts,
          by simpa only [hcard, Nat.add_sub_cancel] using card_erase_of_mem hi⟩⟩
      · rintro ⟨i, t⟩ h
        obtain ⟨hi, ht⟩ := mem_sigma.mp h
        obtain ⟨hts, hcard⟩ := mem_powersetCard.mp ht
        have hn : i ∉ t := fun h => notMem_erase i s (hts h)
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (hts.trans (erase_subset _ _)),
          (card_insert_of_notMem hn).trans (congrArg (· + 1) hcard)⟩, mem_insert_self _ _⟩
      · rintro ⟨t, i⟩ h
        dsimp
        rw [insert_erase (mem_sigma.mp h).2]
      · rintro ⟨i, t⟩ h
        have hn : i ∉ t := fun hi =>
          notMem_erase i s ((mem_powersetCard.mp (mem_sigma.mp h).2).1 hi)
        dsimp
        rw [erase_insert hn]
      · rintro ⟨t, i⟩ h
        exact (mul_prod_erase t x (mem_sigma.mp h).2).symm

/-- Q is indexed by the degree of the denominator. -/
def Q (s : Finset (Fin n)) (k : ℕ) (x : Fin n → ℝ) := P s (k + 1) x / P s k x

def harmonic (a b : ℝ) := a * b / (a + b)

theorem harmonic_super {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : b + d ≤ e) :
    harmonic a b + harmonic c d ≤ harmonic (a + c) e := by
  have he' : 0 < e := (add_pos hb hd).trans_le he
  unfold harmonic
  refine le_trans (b := (a + c) * (b + d) / (a + c + (b + d))) ?_ ?_
  · field_simp
    nlinarith only [sq_nonneg (a * d - b * c)]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left he (add_pos ha hc).le]

theorem harmonic_sum (hk : k + 2 ≤ s.card) (hx : ∀ i, 0 < x i) :
    ((k : ℝ) + 2) * Q s (k + 1) x =
      ∑ i ∈ s, harmonic (x i) (Q (s.erase i) k x) := by
  unfold Q
  rw [← mul_div_assoc, show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    sum_marked, Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' : k + 1 ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
  have hp := P_pos hi' hx
  have hp' := P_pos (Nat.le_of_succ_le hi') hx
  have he := P_insert k x (notMem_erase i s)
  rw [insert_erase hi] at he
  rw [he, harmonic]
  field_simp
  ring

theorem Q_super (hk : k + 1 ≤ s.card) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    Q s k x + Q s k y ≤ Q s k (x + y) := by
  induction k generalizing s with
  | zero =>
    simp [Q, P, powersetCard_one, Finset.sum_add_distrib]
  | succ k ih =>
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k + 2 by positivity)
    rw [mul_add, harmonic_sum hk hx, harmonic_sum hk hy,
      harmonic_sum (x := x + y) hk (fun i => add_pos (hx i) (hy i)), ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hi' : k + 1 ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
    have hpos {v} (h : ∀ i, 0 < v i) : 0 < Q (s.erase i) k v :=
      div_pos (P_pos hi' h) (P_pos (Nat.le_of_succ_le hi') h)
    exact harmonic_super (hx i) (hpos hx) (hy i) (hpos hy) (ih hi')

theorem Q_scale (k : ℕ) {t : ℝ} (ht : 0 < t) (y : Fin n → ℝ) :
    Q univ k (t • y) = t * Q univ k y := by
  change pk (k + 1) (fun i => t * y i) / pk k (fun i => t * y i) =
    t * (pk (k + 1) y / pk k y)
  rw [pk_scale, pk_scale, pow_succ, mul_assoc, mul_div_mul_left _ _ (pow_pos ht _).ne',
    mul_div_assoc]

/-- The directional derivative of a quotient majorizes its value in
the direction of differentiation. -/
theorem Q_derivative (hk : k + 1 ≤ n) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    Q univ k y ≤ Q univ k x * (fderiv ℝ (pk (k + 1)) x y / pk (k + 1) x -
      fderiv ℝ (pk k) x y / pk k x) := by
  have hp := pk_pos (Nat.le_of_succ_le hk) hx
  have hp' := pk_pos hk hx
  have hd (j : ℕ) : HasDerivAt (fun t : ℝ => pk j (x + t • y)) (fderiv ℝ (pk j) x y) 0 :=
    (differentiable_pk j x).hasFDerivAt.hasLineDerivAt y
  have h : HasDerivAt (fun t : ℝ => Q univ k (x + t • y))
      (Q univ k x * (fderiv ℝ (pk (k + 1)) x y / pk (k + 1) x -
        fderiv ℝ (pk k) x y / pk k x)) 0 := by
    refine ((hd (k + 1)).div (hd k) (by simpa using hp.ne')).congr_deriv ?_
    simp only [zero_smul, add_zero]
    change _ = pk (k + 1) x / pk k x * _
    field_simp
  apply ge_of_tendsto (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff₀ ht, mul_comm, ← Q_scale _ ht]
  exact le_sub_iff_add_le'.mpr (Q_super (by simpa using hk) hx
    (fun i => mul_pos ht (hy i)))

def gap (k : ℕ) (x y : Fin n → ℝ) : ℝ :=
  fderiv ℝ (pk k) x y / pk k x - k - Real.log (pk k y / pk k x)

theorem gap_succ (hk : k + 1 ≤ n) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    gap k x y ≤ gap (k + 1) x y := by
  have hx₀ := pk_pos (Nat.le_of_succ_le hk) hx
  have hx₁ := pk_pos hk hx
  have hy₀ := pk_pos (Nat.le_of_succ_le hk) hy
  have hy₁ := pk_pos hk hy
  have hqx : 0 < Q univ k x := div_pos hx₁ hx₀
  have hqy : 0 < Q univ k y := div_pos hy₁ hy₀
  have hr := Real.log_le_sub_one_of_pos (div_pos hqy hqx)
  have he : Real.log (Q univ k y / Q univ k x) =
      Real.log (pk (k + 1) y / pk (k + 1) x) - Real.log (pk k y / pk k x) := by
    rw [← Real.log_div (div_pos hy₁ hx₁).ne' (div_pos hy₀ hx₀).ne', div_div_div_comm]
    rfl
  rw [he] at hr
  have h := (div_le_iff₀' hqx).mpr (Q_derivative hk hx hy)
  unfold gap
  push_cast
  linarith

theorem gap_base (x y : Fin n → ℝ) :
    gap 1 x y = pk 1 y / pk 1 x - 1 - Real.log (pk 1 y / pk 1 x) := by
  have hd : HasDerivAt (fun t : ℝ => pk 1 (x + t • y)) (fderiv ℝ (pk 1) x y) 0 :=
    (differentiable_pk 1 x).hasFDerivAt.hasLineDerivAt y
  have h : HasDerivAt (fun t : ℝ => pk 1 (x + t • y)) (pk 1 y) 0 := by
    simpa [pk_one, Finset.sum_add_distrib, Finset.mul_sum] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (pk 1 y)).const_add (pk 1 x))
  rw [gap, hd.unique h, Nat.cast_one]

theorem gap_mono (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    gap 1 x y ≤ gap k x y := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      exact le_rfl
    exact (ih (Nat.pos_of_ne_zero h) (Nat.le_of_succ_le hkn)).trans (gap_succ hkn hx hy)

/-- Equality of pₖ yields the supporting inequality with a remainder
depending only on the two traces. -/
theorem supporting (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (he : pk k x = pk k y) :
    (k + gap 1 x y) * pk k x ≤ fderiv ℝ (pk k) x y := by
  have h := gap_mono hk hkn hx hy
  have hp := pk_pos hkn hx
  change gap 1 x y ≤ fderiv ℝ (pk k) x y / pk k x - k - Real.log (pk k y / pk k x) at h
  rw [← he, div_self hp.ne', Real.log_one, sub_zero] at h
  exact (le_div_iff₀ hp).mp (by linarith)

open Matrix

/-- Apply the supporting inequality to each summand in a Birkhoff
decomposition. The remainder is unchanged by permutations. -/
theorem matrix_supporting (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (he : pk k x = pk k y) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    (k + gap 1 x y) * pk k x ≤ fderiv ℝ (pk k) x (M *ᵥ y) := by
  obtain ⟨w, hw, hsum, h⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  rw [← h, Matrix.sum_mulVec, map_sum]
  let T := (k + gap 1 x y) * pk k x
  calc
    _ = ∑ σ, w σ * T := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [smul_mulVec, map_smul, smul_eq_mul, permMatrix_mulVec]
      have hp (j : ℕ) : pk j (y ∘ σ) = pk j y := pk_perm _ _ _
      have h₁ := supporting (y := y ∘ σ) hk hkn hx (fun i => hy (σ i)) (he.trans (hp k).symm)
      have hg : gap 1 x (y ∘ σ) = gap 1 x y := by rw [gap_base, gap_base, hp]
      rw [hg] at h₁
      exact mul_le_mul_of_nonneg_left h₁ (hw σ)

theorem gap_nonneg (hn : 0 < n) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    0 ≤ gap 1 x y ∧ (gap 1 x y = 0 → pk 1 x = pk 1 y) := by
  have hp := pk_pos (k := 1) hn hx
  have hq := pk_pos (k := 1) hn hy
  rw [gap_base]
  refine ⟨sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hq hp)), ?_⟩
  intro h
  by_contra he
  exact (Real.log_lt_sub_one_of_pos (div_pos hq hp)
    (fun e => he ((div_eq_one_iff_eq hp.ne').mp e).symm)).ne (sub_eq_zero.mp h).symm

end ChristoffelMinkowski.NewtonInequality
