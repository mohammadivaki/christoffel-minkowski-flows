module

public import ChristoffelMinkowski.GeneralPinchingCoordinates

/-!
# The speed assumptions in Remark 3.2

In a principal frame Andrews' inequality is an algebraic condition on
the first two differentials of the speed and a symmetric Codazzi tensor.
The hypothesis below also includes ellipticity and the radial inequality
used in the zero-order estimate. We verify the latter for every speed
homogeneous of degree one and give the corresponding criterion in terms
of the scalar Hessian and divided differences.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Pinching

open Evolution

variable {n : ℕ} {X : Type*} {A : ℝ → X → Frame n} {t T ε δ : ℝ} {x : X} {i : Fin n}

variable {P : Frame n} {F : Entries n → ℝ}

/-- The sign of the sum of the gradient and correction terms in (3.1)
for one array of principal-frame components. -/
def Frame.andrews (P : Frame n) : Prop :=
  ∀ ε > 0, ∀ i, P.S ε i = 0 → (∀ j, 0 ≤ P.S ε j) → ∀ η > 0,
    ∃ Γ, -η < P.gradientTerm ε i + 2 * P.correction ε i Γ

/-- Conditions on the matrix speed alone. The tests range over positive
principal curvatures and all symmetric Codazzi tensors, independently of
any time interval or pinching estimate. -/
def AndrewsSpeed (F : Entries n → ℝ) : Prop :=
  ∀ P : Frame n, SpeedDerivatives P F → P.F = F (h P) →
    (∀ i, 0 < P.κ i) →
    (∀ i j l, P.T i j l = P.T j i l) → (∀ i j l, P.T i j l = P.T i l j) →
    (∀ j, 0 ≤ P.dF j) ∧ 0 ≤ P.eulerDifference ∧ P.andrews

theorem euler_of_homogeneous (S : SpeedDerivatives P F) (hv : P.F = F (h P))
    (hom : ∀ c : ℝ, 0 < c → F (c • h P) = c * F (h P)) : Euler P := by
  have hc : HasDerivAt (fun c : ℝ => c • h P) (h P) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (h P)
  have hd : HasFDerivAt F S.D ((1 : ℝ) • h P) := by simpa using S.first
  have hd' : HasDerivAt (fun c : ℝ => F (c • h P)) (S.D (h P)) 1 :=
    hd.comp_hasDerivAt _ hc
  have hl : HasDerivAt (fun c : ℝ => c * F (h P)) (F (h P)) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (F (h P))
  have he := hd'.unique (hl.congr_of_eventuallyEq ((lt_mem_nhds zero_lt_one).mono hom))
  rw [Euler, hv]
  simpa only [S.diagonal, h, ite_true] using he

theorem SpectralHessian.andrews (B : SpectralHessian P) (hp : ∀ j, 0 < P.κ j) :
    P.andrews := by
  intro ε hε i hi hs η hη
  obtain ⟨Γ, hΓ⟩ := B.gradient hp hε hi hs
  exact ⟨Γ, (neg_lt_zero.mpr hη).trans_le hΓ⟩

theorem AndrewsSpeed.of_homogeneous
    (hom : ∀ P : Frame n, (∀ i, 0 < P.κ i) →
      ∀ c : ℝ, 0 < c → F (c • h P) = c * F (h P))
    (grad : ∀ P : Frame n, SpeedDerivatives P F → P.F = F (h P) →
      (∀ i, 0 < P.κ i) →
      (∀ i j l, P.T i j l = P.T j i l) → (∀ i j l, P.T i j l = P.T i l j) →
      (∀ j, 0 ≤ P.dF j) ∧ P.andrews) : AndrewsSpeed F := by
  intro P S hv hp h₁ h₂
  obtain ⟨hell, hand⟩ := grad P S hv hp h₁ h₂
  exact ⟨hell, (P.eulerDifference_eq_zero (euler_of_homogeneous S hv (hom P hp))).ge, hand⟩

/-- The diagonal Hessian inequalities and the divided difference bounds
of Andrews' argument yield the required gradient inequality. -/
theorem AndrewsSpeed.of_spectral
    (hom : ∀ P : Frame n, (∀ i, 0 < P.κ i) →
      ∀ c : ℝ, 0 < c → F (c • h P) = c * F (h P))
    (hs : ∀ P : Frame n, SpeedDerivatives P F → P.F = F (h P) →
      (∀ i, 0 < P.κ i) →
      (∀ i j l, P.T i j l = P.T j i l) → (∀ i j l, P.T i j l = P.T i l j) →
      Nonempty (SpectralHessian P)) : AndrewsSpeed F := by
  refine AndrewsSpeed.of_homogeneous hom fun P S hv hp h₁ h₂ => ?_
  obtain ⟨B⟩ := hs P S hv hp h₁ h₂
  exact ⟨fun i => (B.positive i).le, B.andrews hp⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {ν : ℝ → X → E}

/-- Local differential data suffice to check the tensor evolution and
Andrews' inequality at all possible contacts. -/
theorem AndrewsSpeed.applies (hF : AndrewsSpeed F)
    (hf : ∀ s ∈ Ioo 0 T, ∀ y, ContDiffAt ℝ 2 f (ν s y))
    (hH : ∀ s ∈ Ioo 0 T, ∀ y, 0 < (A s y).H)
    (hc : ∀ s ∈ Ioo 0 T, ∀ y, Nonempty (GeneralCoordinates A s y F f (ν s))) :
    EvolvesOn A T E ∧ AndrewsInequality A T := by
  constructor
  · intro s hs y hp
    obtain ⟨P⟩ := hc s hs y
    obtain ⟨hell, he, _⟩ := hF _ P.S P.speed hp P.symmetric P.C.codazzi
    exact ⟨⟨P.evolution (hf s hs y)⟩, hell, he⟩
  · intro ε hε s hs y i hi hp
    obtain ⟨P⟩ := hc s hs y
    have hκ (j) : 0 < (A s y).κ j :=
      (mul_pos hε (hH s hs y)).trans_le (sub_nonneg.mp (hp j))
    exact (hF _ P.S P.speed hκ P.symmetric P.C.codazzi).2.2 ε hε i hi hp

end ChristoffelMinkowski.Pinching

