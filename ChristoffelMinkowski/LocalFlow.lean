module

public import ChristoffelMinkowski.Embedding
public import ChristoffelMinkowski.SupportData

/-!
# Local solutions of the normal motion

The slice records the position and the velocity separately. In particular,
a smooth extension across the initial time need not solve the
backward equation. We order the principal curvatures when comparing two
solutions with the same initial parametrization.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.Continuation
open Spherical

structure Slice (n : ℕ) where
  X : C(Directions n, Ambient n)
  D : Directions n → Ambient n
  ν : Directions n → Directions n
  κ : Directions n → Fin n → ℝ
  p : C(Directions n, ℝ)

variable {n k : ℕ} {φ : Ambient n → ℝ} {a b t : ℝ} {W V : ℝ → Slice n}

def velocity (k : ℕ) (φ : Ambient n → ℝ) (Z : Slice n) (y : Directions n) : Ambient n :=
  (multiplier (area n) k Z.p (fun u => φ u.val) * φ (Z.ν y).val ^ (-(1 : ℝ) / k)
    - curvatureSpeed k (Z.κ y)) • (Z.ν y).val

/-- A smooth parametrization of an immersed hypersurface. Only the
restriction of the differential to the tangent space is relevant. -/
def Immersed (X : C(Directions n, Ambient n)) : Prop :=
  ∃ Z : Ambient n → Ambient n, ∀ y : Directions n,
    Z y.val = X y ∧ ContDiffAt ℝ ∞ Z y.val ∧
      InjOn (fderiv ℝ Z y.val) (Tangent y : Set (Ambient n))

/-- Smoothness of the position in space and time. At the initial time
only the position extends smoothly to the left. The equation is imposed
on the given time interval. -/
def SmoothMotionAt (W : ℝ → Slice n) (t : ℝ) : Prop :=
  ∃ Z : ℝ → Ambient n → Ambient n,
    (∀ᶠ r in 𝓝 t, ∀ y : Directions n, Z r y.val = (W r).X y) ∧
    ∀ y : Directions n, ContDiffAt ℝ ∞ Z.uncurry (t, y.val)

structure SolvesAt (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (t : ℝ) : Prop where
  regular : Embedding.RegularAt (fun r => (W r).X) (fun r => (W r).D) t
  outward : Embedding.Outward (W t).X (W t).ν
  radii : ∀ y, PrincipalRadii (Embedding.support (W t).X) ((W t).ν y)
    (fun i => ((W t).κ y i)⁻¹)
  density : Prescribed k (Embedding.support (W t).X) (W t).p
  motion : ∀ y, (W t).D y = velocity k φ (W t) y
  ordered : ∀ y, Monotone ((W t).κ y)
  injective : Function.Injective (W t).X
  smooth : Immersed (W t).X
  spacetime : SmoothMotionAt W t

def SolvesOn (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (a b : ℝ) : Prop :=
  ∀ t ∈ Ico a b, SolvesAt k φ W t

def LocalUniqueness (k : ℕ) (φ : Ambient n → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ W V : ℝ → Slice n, (W a).X = (V a).X →
    SolvesOn k φ W a b → SolvesOn k φ V a b → EqOn W V (Ico a b)

theorem uniqueness (hu : LocalUniqueness k φ) (he : (W 0).X = (V 0).X)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hv : ∀ t, 0 ≤ t → SolvesAt k φ V t) :
    EqOn W V (Ici 0) := by
  intro t ht
  change 0 ≤ t at ht
  have h := lt_add_of_pos_right t zero_lt_one
  exact hu 0 (t + 1) (ht.trans_lt h) W V he (fun r hr => hw r hr.1)
    (fun r hr => hv r hr.1) ⟨ht, h⟩

end ChristoffelMinkowski.Continuation
