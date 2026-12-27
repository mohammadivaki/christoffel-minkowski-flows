module

public import ChristoffelMinkowski.MinkowskiIdentity
public import ChristoffelMinkowski.RadiusContinuity

/-!
# Newton tensors for the two variations in the Minkowski identity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa

open Spherical Homotopy
variable {n k j : ℕ} {φ : Ambient n → ℝ} {S : WeakLimit.Support (Ambient n) n}

def σ (S : WeakLimit.Support (Ambient n) n) (j : ℕ) (u : Directions n) : ℝ := pk j (S.radii u)

theorem nonneg (hs : ∀ u i, 0 ≤ S.radii u i) (j : ℕ) (u : Directions n) :
    0 ≤ σ S j u := by
  unfold σ pk
  exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hs u i

def Minkowski (n : ℕ) : Prop :=
  ∀ S : WeakLimit.Support (Ambient n) n, (∀ u i, 0 ≤ S.radii u i) →
    ∀ l : ℕ, l < n → ((n : ℝ) - l) * (∫ u, S.s u.val * σ S l u ∂area n) =
      ((l : ℝ) + 1) * (∫ u, σ S (l+1) u ∂area n)

/-- Only two variations, the support itself and the constant function,
are needed for the Minkowski identity. We can restrict the linearization
to their span, parametrized by two real coefficients. -/
def NewtonData (n : ℕ) : Prop :=
  ∀ B : WeakLimit.Support (Ambient n) n, (∀ u i, 0 ≤ B.radii u i) → ∀ l : ℕ, l < n →
    ∃ (T L : (ℝ × ℝ) →L[ℝ] C(Directions n, ℝ)) (N : NewtonTensor T L),
      N.SphericalHessian ∧ N.PrincipalFrame B ∧
      (∀ u i j, i ≠ j → N.p u i j = 0) ∧
      (∀ u i, N.p u i i = fderiv ℝ (pk (l+1)) (B.radii u) (Pi.single i 1)) ∧
      (∀ u, T (1, 0) u = B.s u.val) ∧ (∀ u, T (0, 1) u = 1) ∧
      ∀ u a b, N.hessian (0, 1) u a b = N.hessian (0, 1) u b a

theorem minkowski_of_newton (hN : NewtonData n) : Minkowski n := by
  intro B hB l hl
  obtain ⟨T, L, N, hh, hf, hoff, hd, hx, hv, hs⟩ := hN B hB l hl
  exact minkowski_identity_of_support B N hh hf hoff hd (1, 0) (0, 1) hx hv hs

end ChristoffelMinkowski.GuanMa
