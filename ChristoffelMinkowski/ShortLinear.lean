module

public import ChristoffelMinkowski.ShortSymbol
public import ChristoffelMinkowski.ShortAuxiliary

/-!
# The linearized support equation on the sphere

The existence time and the norm of the solution operator depend only on
the dimension, the Hölder exponent, the tangential ellipticity constant
and the spatial Hölder bounds for the coefficients.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Continuation TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ}

theorem product_bound {E : Type*} [NonUnitalNormedRing E] {x y : E} {C D : ℝ}
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) : ‖x * y‖ ≤ C * D :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem sum_bound {E : Type*} [NormedAddCommGroup E] {x y : E} {C D : ℝ}
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) : ‖x + y‖ ≤ C + D :=
  (norm_add_le _ _).trans (add_le_add hx hy)

def coeffBound (n : ℕ) (M B : ℝ) :=
  let D := (n+1:ℝ) * (M+M)
  (3 + 3 * 3 * (B * (M+M)) + B * (3 * 3)) + 3 * (B * (D * 3)) + B * D

theorem coeffBound_nonneg (n : ℕ) (hM : 0 ≤ M) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ coeffBound n M B := by unfold coeffBound; dsimp; positivity

theorem trace_bound (D : Ind n → Ind n → Round n α T)
    (hD : ∀ i j, ‖D i j‖ ≤ M + M) :
    ‖∑ i, D i i‖ ≤ (n+1:ℝ) * (M+M) := by
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hD i i)).trans_eq ?_
  simp [Ind,mul_add]

variable {A : Directions n → Array n}

set_option maxHeartbeats 600000 in
theorem Symbol.extended (h : Symbol α l M A) (hl : 0 ≤ l) (hM : 0 ≤ M)
    (hα : 0 < α) (hα₁ : α ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (L : Round n α T →L[ℝ] Euclidean n α T)
    (hL : ‖L‖ ≤ B) (hf : ∀ f p, L f p = extension f p) :
    ∃ (a : Principal n α T) (b : Drift n α T) (c : Euclidean n α T),
      Extended A (min l 1) (coeffBound n M B) a b c := by
  obtain ⟨R,hr,hR⟩ := radius_holder n T hα hα₁
  obtain ⟨U,hu,hU⟩ := complement_holder n T hα hα₁
  choose D hd hD using h.coefficient T hα hM
  choose X hx hX using coordinate_holder n T hα hα₁
  let Z := ∑ i, D i i
  have hz (q) : Z q = trace (A q.val.space) := by
    simp only [Z,trace,HolderSpace.sum_apply,hd]
  let a := fun i j => delta n i j • U + R * R * L (D i j) + L (X i * X j)
  let b := fun i => -(R * L (Z * X i))
  let c := L Z
  have ha (p i j) : a i j p = principal A p.val.space i j := by
    simp only [a,principal,HolderSpace.add_apply,HolderSpace.smul_apply,HolderSpace.mul_apply,
      hf,extension,project,space_slabMk,hd,hx,hr,hu,smul_eq_mul,sq]
    ring
  have he (f : Round n α T) (x : Directions n) t {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) :
      L f (slabMk (r • x.val) t) = f (slabMk x t) := by
    rw [hf]
    simpa only [ray,space_slabMk,slabTime_slabMk] using!
      extension_ray f (slabMk x t) hr.1
  have hb (f : Round n α T) {K : ℝ} (hk : ‖f‖ ≤ K) : ‖L f‖ ≤ B * K :=
    (L.le_of_opNorm_le hL f).trans (mul_le_mul_of_nonneg_left hk hB)
  have hc := trace_bound D hD
  refine ⟨a,b,c,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p ξ
    simp only [ha]
    exact h.lower_principal hl _ _
  · intro i j
    have hu' : ‖delta n i j • U‖ ≤ 3 := by
      by_cases hij : i = j <;> simp [delta,Matrix.one_apply,hij,hU]
    have hn := sum_bound (sum_bound hu' (product_bound (product_bound hR hR) (hb _ (hD i j))))
      (hb _ (product_bound (hX i) (hX j)))
    exact hn.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right
      (by positivity)))
  · intro i
    unfold b
    rw [norm_neg]
    exact (product_bound hR (hb _ (product_bound hc (hX i)))).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  · exact (hb _ hc).trans (le_add_of_nonneg_left (by positivity))
  · intro x t r hr' i j
    rw [ha,space_slabMk,principal_ray _ _ hr']
  · intro x t r hr' i
    simp only [b,HolderSpace.neg_apply,HolderSpace.mul_apply,he _ x t hr',hr,
      space_slabMk,radius_eq x hr',hz,hx]
    ring
  · intro x t r hr'
    rw [show c = L Z from rfl,he _ x t hr',hz,space_slabMk]


/-- A bounded linear solution operator for the angular equation with zero initial data. -/
theorem sphere_solver (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) (hl : 0 < l) (hM : 0 ≤ M) :
    ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧ ∀ {T} (hT : 0 < T), T ≤ τ → ∀ A : Directions n → Array n,
      Symbol α l M A → ∃ S : Source n α hT, ‖S‖ ≤ K ∧
        ∀ f, ZeroInitial (S f) ∧ SpherePDE A (S f) f := by
  obtain ⟨B,hB,hE⟩ := extension_operator n hα hα₁.le
  obtain ⟨τ,K,hτ,hK,hS⟩ := sphere_solver_extended n hα hα₁ (lt_min hl zero_lt_one)
    (coeffBound_nonneg n hM hB.le)
  refine ⟨τ,K,hτ,hK,?_⟩
  intro T hT ht A ha
  obtain ⟨L,hL,hf⟩ := hE T
  obtain ⟨a,b,c,he⟩ := ha.extended hl.le hM hα hα₁.le hB.le L hL hf
  exact hS hT ht A a b c he

/-- The projected solution is twice continuously differentiable in the ambient
spatial variable and satisfies the angular equation at every unit vector.
The time derivative is taken within the closed time interval. -/
theorem sphere_initial_value (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) (hl : 0 < l) (hM : 0 ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {T} (_ : 0 < T), T ≤ τ → ∀ A : Directions n → Array n,
      Symbol α l M A → ∀ f : Round n α T, ∃ w : ℝ → Ambient n → ℝ,
        w 0 = 0 ∧ (∀ t, ContDiff ℝ 2 (w t)) ∧ ∀ (x : Directions n) (t : Icc (0:ℝ) T),
          HasDerivWithinAt (fun s => w s x.val)
            (angular (A x) (w t) x.val + f (slabMk x t)) (Icc 0 T) t := by
  obtain ⟨τ,_,hτ,_,h⟩ := sphere_solver n hα hα₁ hl hM
  refine ⟨τ,hτ,?_⟩
  intro T hT ht A ha f
  obtain ⟨S,_,he⟩ := h hT ht A ha
  exact ⟨solution (S f),solution_initial (he f).1,solution_spatial _,(he f).2⟩

end ChristoffelMinkowski.Short

