module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Pinching of the principal curvatures

We prove the implication in Proposition 3.1 of Bryan, Ivaki and Scheuer
from the local tensor maximum principle and Andrews' inequality for the terms
involving the covariant derivative of the second fundamental form. We state
both geometric inputs in a principal frame at a point of contact.
-/

@[expose] public section

open Set

namespace ChristoffelMinkowski

/-- If a continuous function on a compact spatial domain loses strict positivity,
at the first contact time the function is nonnegative everywhere. -/
theorem first_contact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {T : ℝ} {w : ℝ → X → ℝ}
    (hc : ContinuousOn (fun p : ℝ × X => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (h₀ : ∀ x, 0 < w 0 x) (hbad : ∃ t ∈ Icc 0 T, ∃ x, w t x ≤ 0) :
    ∃ t ∈ Ioc 0 T, ∃ x, w t x = 0 ∧ (∀ y, 0 ≤ w t y) ∧
      ∀ s ∈ Ico 0 t, ∀ y, 0 < w s y := by
  let S : Set (ℝ × X) := Icc 0 T ×ˢ univ
  let B := S ∩ (fun p : ℝ × X => w p.1 p.2) ⁻¹' Iic 0
  have hB : IsCompact B := by
    have hs : IsCompact S := isCompact_Icc.prod isCompact_univ
    exact hs.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Iic)
      inter_subset_left
  obtain ⟨t, ht, x, hx⟩ := hbad
  obtain ⟨⟨u, y⟩, ⟨⟨hu, _⟩, hy⟩, hmin⟩ :=
    hB.exists_isMinOn ⟨(t, x), ⟨ht, mem_univ _⟩, hx⟩ continuous_fst.continuousOn
  change u ∈ Icc 0 T at hu
  change w u y ≤ 0 at hy
  have hu₀ : 0 < u := hu.1.lt_of_ne (by
    rintro rfl
    exact (h₀ y).not_ge hy)
  have hearly : ∀ s ∈ Ico 0 u, ∀ z, 0 < w s z := by
    intro s hs z
    by_contra! hz
    exact hs.2.not_ge (hmin (a := (s, z)) ⟨⟨⟨hs.1, hs.2.le.trans hu.2⟩, mem_univ _⟩, hz⟩)
  have hnonneg : ∀ z, 0 ≤ w u z := by
    intro z
    by_contra! hz
    obtain ⟨r, hr, hr₀⟩ := exists_between hz
    have hpath : ContinuousOn (fun s => w s z) (Icc 0 u) :=
      hc.comp (continuous_id.prodMk (continuous_const (y := z))).continuousOn
        fun _ hs => ⟨⟨hs.1, hs.2.trans hu.2⟩, mem_univ _⟩
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc' hu.1 hpath
      (show r ∈ Icc (w u z) (w 0 z) from ⟨hr.le, (hr₀.trans (h₀ z)).le⟩)
    have hsu : s < u := hs.2.lt_of_ne (by
      rintro rfl
      exact hr.ne hsr)
    exact (hearly s ⟨hs.1, hsu⟩ z).not_ge (hsr.le.trans hr₀.le)
  exact ⟨u, ⟨hu₀, hu.2⟩, y, le_antisymm hy (hnonneg y), hnonneg, hearly⟩

namespace Pinching

/-- Components in an orthonormal principal frame. The entries of q are the diagonal
entries of the spherical Hessian of f. The functions dF and ddF denote the diagonal
entries of the first derivative and all entries of the second derivative of F.
The array T is the covariant derivative of the second fundamental form. -/
structure Frame (n : ℕ) where
  κ : Fin n → ℝ
  μ : ℝ
  f : ℝ
  F : ℝ
  q : Fin n → ℝ
  dF : Fin n → ℝ
  ddF : Fin n → Fin n → Fin n → Fin n → ℝ
  T : Fin n → Fin n → Fin n → ℝ

variable {n : ℕ}

namespace Frame

noncomputable section

def H (A : Frame n) : ℝ := ∑ i, A.κ i

def S (A : Frame n) (ε : ℝ) (i : Fin n) : ℝ := A.κ i - ε * A.H

/-- The terms of order zero in (3.1) before substituting the null eigenvalue. -/
def reaction (A : Frame n) (ε : ℝ) (i : Fin n) : ℝ :=
  (∑ j, A.dF j * (A.κ j)^2) * A.S ε i - (2 * A.F - A.μ * A.f) * (A.κ i)^2
    + ε * A.μ * A.f * (∑ j, (A.κ j)^2) - 2 * ε * A.H * (A.μ * A.f - A.F) * A.κ i
    - A.μ * A.q i * (A.κ i)^2 + A.μ * ε * (∑ j, A.q j * (A.κ j)^2)

def secondDerivativeTerm (A : Frame n) (i : Fin n) : ℝ :=
  ∑ p, ∑ q, ∑ r, ∑ s, A.ddF p q r s * A.T p q i * A.T r s i

def gradientTerm (A : Frame n) (ε : ℝ) (i : Fin n) : ℝ :=
  A.secondDerivativeTerm i - ε * (∑ m, A.secondDerivativeTerm m)

/-- The expression under the supremum in (3.1), in a frame diagonalizing h and dF. -/
def correction (A : Frame n) (ε : ℝ) (i : Fin n) (Γ : Fin n → Fin n → ℝ) : ℝ :=
  ∑ k, A.dF k * ∑ p, (2 * Γ k p *
    (A.T i p k - if i = p then ε * (∑ j, A.T j j k) else 0) - (Γ k p)^2 * A.S ε p)

end

/-- The terms involving the speed F cancel on the null space of S. -/
theorem reaction_eq (A : Frame n) {ε : ℝ} {i : Fin n} (hi : A.S ε i = 0) :
    A.reaction ε i = ε * A.μ *
      ((∑ j, (A.f + A.q j) * (A.κ j)^2) - ε * (A.f + A.q i) * A.H^2) := by
  have hi' : A.κ i = ε * A.H := sub_eq_zero.mp hi
  unfold reaction
  rw [hi, hi']
  simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- At a null direction the reaction is strictly positive for ε n b < a, where
a and b bound the eigenvalues of the spherical Hessian of f plus f times the metric. -/
theorem reaction_pos (A : Frame n) {a b ε : ℝ} {i : Fin n}
    (hi : A.S ε i = 0) (hH : 0 < A.H) (hμ : 0 < A.μ)
    (hb : 0 < b) (hε : 0 < ε) (hsmall : ε * (b * n) < a)
    (hlo : ∀ j, a ≤ A.f + A.q j) (hhi : A.f + A.q i ≤ b) :
    0 < A.reaction ε i := by
  rw [A.reaction_eq hi]
  apply mul_pos (mul_pos hε hμ)
  apply sub_pos.mpr
  have hsum : A.H^2 ≤ (n : ℝ) * ∑ j, (A.κ j)^2 := by
    simpa [H] using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := A.κ))
  have hsq : 0 < ∑ j, (A.κ j)^2 := by
    by_contra! hn
    exact (sq_pos_of_pos hH).not_ge (hsum.trans (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg n) hn))
  calc
    _ ≤ ε * b * A.H^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hε.le) (sq_nonneg _)
    _ ≤ ε * b * ((n : ℝ) * ∑ j, (A.κ j)^2) :=
      mul_le_mul_of_nonneg_left hsum (mul_pos hε hb).le
    _ = ε * (b * n) * (∑ j, (A.κ j)^2) := by ring
    _ < a * (∑ j, (A.κ j)^2) := mul_lt_mul_of_pos_right hsmall hsq
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlo j) (sq_nonneg _)

end Frame

/-- Bounds for a positive continuous function, applied to the initial principal
curvatures and to the quadratic form on the unit tangent bundle of the sphere. -/
theorem positive_bounds {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {q : Y → ℝ} (hc : Continuous q) (hp : ∀ y, 0 < q y) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ y, q y ∈ Icc a b := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  exact ⟨q x, q z, hp x, hp z, fun y => ⟨hx (mem_univ y), hz (mem_univ y)⟩⟩

variable {X : Type*} {A : ℝ → X → Frame n} {T : ℝ}

/-- The first null eigenvalue of the pinching tensor, in a principal frame. -/
def FirstNull (A : ℝ → X → Frame n) (ε t : ℝ) (x : X) (i : Fin n) : Prop :=
  (A t x).S ε i = 0 ∧ (∀ y j, 0 ≤ (A t y).S ε j) ∧
  ∀ s ∈ Ico 0 t, ∀ y j, 0 < (A s y).S ε j

/-- The local maximum principle at first contact, before optimizing over Γ. -/
def TensorMaximumPrinciple (A : ℝ → X → Frame n) (T : ℝ) : Prop :=
  ∀ ε > 0, ∀ t ∈ Ioo 0 T, ∀ x i, FirstNull A ε t x i →
    ∀ Γ, (A t x).reaction ε i + (A t x).gradientTerm ε i +
      2 * (A t x).correction ε i Γ ≤ 0

/-- The sign of the sum of the last two terms in (3.1), expressed by approximation
from below. We do not require a maximizing Γ. -/
def AndrewsInequality (A : ℝ → X → Frame n) (T : ℝ) : Prop :=
  ∀ ε > 0, ∀ t ∈ Ioo 0 T, ∀ x i, (A t x).S ε i = 0 →
    (∀ j, 0 ≤ (A t x).S ε j) → ∀ δ > 0, ∃ Γ,
      -δ < (A t x).gradientTerm ε i + 2 * (A t x).correction ε i Γ

variable [TopologicalSpace X] [CompactSpace X]

/-- An admissible pinching constant for the entire time interval depends only
on the initial curvature bounds and the bounds on the anisotropy. -/
theorem preserve_pinching
    (hc : ContinuousOn (fun p : ℝ × X × Fin n => (A p.1 p.2.1).κ p.2.2)
      (Ico 0 T ×ˢ univ))
    (hH : ∀ t ∈ Ioo 0 T, ∀ x, 0 < (A t x).H)
    (hμ : ∀ t ∈ Ioo 0 T, ∀ x, 0 < (A t x).μ)
    {a b ε : ℝ} (hb : 0 < b)
    (hf : ∀ t ∈ Ioo 0 T, ∀ x j, (A t x).f + (A t x).q j ∈ Icc a b)
    (hmp : TensorMaximumPrinciple A T) (hand : AndrewsInequality A T)
    (hε : 0 < ε) (hsmall : ε * (b * n) < a)
    (h₀ : ∀ x i, 0 < (A 0 x).S ε i) :
    ∀ t ∈ Ico 0 T, ∀ x i, ε * (A t x).H < (A t x).κ i := by
  intro t ht x i
  by_contra! hbad
  let w := fun s (p : X × Fin n) => (A s p.1).S ε p.2
  have hsub : Icc 0 t ×ˢ (univ : Set (X × Fin n)) ⊆ Ico 0 T ×ˢ univ :=
    fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt ht.2⟩, hp.2⟩
  have hcw : ContinuousOn (fun p : ℝ × X × Fin n => w p.1 p.2) (Icc 0 t ×ˢ univ) := by
    have hcH : ContinuousOn (fun p : ℝ × X × Fin n => (A p.1 p.2.1).H) (Icc 0 t ×ˢ univ) := by
      unfold Frame.H
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact (hc.mono hsub).comp
        (continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_const (y := j)))).continuousOn
        (fun _ hp => ⟨hp.1, mem_univ _⟩)
    exact (hc.mono hsub).sub (hcH.const_mul ε)
  obtain ⟨u, hu, ⟨z, j⟩, hzero, hnonneg, hearly⟩ := first_contact hcw (fun p => h₀ p.1 p.2)
    ⟨t, ⟨ht.1, le_rfl⟩, (x, i), sub_nonpos.mpr hbad⟩
  have htime : u ∈ Ioo 0 T := ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hnull : FirstNull A ε u z j :=
    ⟨hzero, fun y k => hnonneg (y, k), fun s hs y k => hearly s hs (y, k)⟩
  have hpos := (A u z).reaction_pos hnull.1 (hH u htime z) (hμ u htime z) hb hε hsmall
    (fun k => (hf u htime z k).1) (hf u htime z j).2
  obtain ⟨Γ, hΓ⟩ := hand ε hε u htime z j hnull.1 (hnull.2.1 z) _ hpos
  have hle := hmp ε hε u htime z j hnull Γ
  rw [add_assoc, add_comm] at hle
  exact (neg_lt_iff_pos_add.mp hΓ).not_ge hle

/-- Proposition 3.1 under the local tensor maximum principle and Andrews' sign
inequality. The function Q represents the spherical Hessian of f plus f times
the round metric evaluated on unit tangent vectors. -/
theorem uniform_pinching [Nonempty X] {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [Nonempty Y] {Q : Y → ℝ}
    (hn : 0 < n) (hT : 0 < T)
    (hc : ContinuousOn (fun p : ℝ × X × Fin n => (A p.1 p.2.1).κ p.2.2)
      (Ico 0 T ×ˢ univ))
    (hinit : ∀ x i, 0 < (A 0 x).κ i)
    (hH : ∀ t ∈ Ioo 0 T, ∀ x, 0 < (A t x).H)
    (hμ : ∀ t ∈ Ioo 0 T, ∀ x, 0 < (A t x).μ)
    (hQ : Continuous Q) (hQpos : ∀ y, 0 < Q y)
    (hf : ∀ t ∈ Ioo 0 T, ∀ x j, (A t x).f + (A t x).q j ∈ range Q)
    (hmp : TensorMaximumPrinciple A T) (hand : AndrewsInequality A T) :
    ∃ ε > 0, ∀ t ∈ Ico 0 T, ∀ x i, ε * (A t x).H < (A t x).κ i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc₀ : Continuous (fun p : X × Fin n => (A 0 p.1).κ p.2) :=
    hc.comp_continuous ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
      (fun p => ⟨⟨le_rfl, hT⟩, mem_univ p⟩)
  obtain ⟨m, M, hm, hM, hκ⟩ := positive_bounds hc₀ (fun p => hinit p.1 p.2)
  obtain ⟨a, b, ha, hb, hbounds⟩ := positive_bounds hQ hQpos
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (div_pos hm (mul_pos hM hn'))
    (div_pos ha (mul_pos hb hn')))
  have hsmall := (lt_div_iff₀ (mul_pos hb hn')).mp (lt_min_iff.mp hlt).2
  refine ⟨ε, hε, preserve_pinching hc hH hμ hb ?_ hmp hand hε hsmall ?_⟩
  · intro t ht x j
    obtain ⟨y, hy⟩ := hf t ht x j
    exact hy ▸ hbounds y
  · intro x i
    apply sub_pos.mpr
    have hsum : (A 0 x).H ≤ M * n := by
      calc
        _ ≤ ∑ _ : Fin n, M := Finset.sum_le_sum (fun j _ => (hκ (x, j)).2)
        _ = M * n := by simp [mul_comm]
    exact (mul_le_mul_of_nonneg_left hsum hε.le).trans_lt
      (((lt_div_iff₀ (mul_pos hM hn')).mp (lt_min_iff.mp hlt).1).trans_le (hκ (x, i)).1)

end Pinching
end ChristoffelMinkowski
