module

public import ChristoffelMinkowski.UniformHomotopyBounds

/-!
# Uniform estimates along the homotopy of Lemma 7.1

This proves the assertion used from [GM03, Theorem 3.3] in §7. We use
the Steiner point as origin for each support. The estimate through order
two comes from the trace estimate. All higher derivatives are bounded by
interior regularity on the product, followed by restriction to the sphere.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Spherical.ProductSupport
open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {a : ℕ → Param n} {P : Set (Param n)}

theorem uniform (hk : 0 < k) (hkn : k ≤ n)
    (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val)
    (hP : IsCompact P) (hpa : P ⊆ admissible k φ) (ha : ∀ j, a j ∈ P)
    (hs : ∀ j, WeakLimit.StrictData (area n) k (data k φ (a j)))
    (ht : WeakLimit.SmoothLimit (fun j => data k φ (a j)) φ)
    (B : ℕ → WeakLimit.Support (Ambient n) n)
    (hB : ∀ j, (B j).Strict ∧ (B j).Solves k (data k φ (a j))) (m : ℕ) :
    JetBound (sphere (0 : Ambient n) 1) (fun j => Cone.support (B j)) m := by
  obtain ⟨δ,hδ,M,hM,hψ⟩ := GuanMa.data_bounds hc hp hs ht 1
  exact uniform_of_data_bounds hk hkn hc hp hP hpa ha hδ hM hψ B hB m

/-- Uniform bounds for all spatial derivatives on a common neighborhood
of the sphere, for any sequence of solutions along the homotopy. -/
theorem estimates (hk : 0 < k) (hkn : k ≤ n)
    (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val)
    {p : ℕ → ℝ × Ambient n} (htz : Tendsto p atTop (𝓝 (1,0)))
    (hg : ∀ j, ∀ u, 0 < Homotopy.gap
      (Homotopy.interpolate (Approximation.root k φ) (p j).1) (p j).2 u)
    (hs : ∀ j, WeakLimit.StrictData (area n) k (Homotopy.extension k φ (p j)))
    (ht : WeakLimit.SmoothLimit (fun j => Homotopy.extension k φ (p j)) φ) :
    WeakLimit.FamilyEstimates n k (fun j => Homotopy.extension k φ (p j)) := by
  let a := fun j => WithLp.toLp 2 (p j)
  let a₁ : Param n := WithLp.toLp 2 (1,0)
  have hav : Tendsto a atTop (𝓝 a₁) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient n)).symm.continuous.tendsto _).comp htz
  let P := insert a₁ (range a)
  have hP : IsCompact P := hav.isCompact_insert_range
  have hpa : P ⊆ admissible k φ := by
    rintro w (rfl|⟨j,rfl⟩)
    · intro u
      simpa [gap,a₁] using Real.rpow_pos_of_pos (hp u) (-(1:ℝ) / k)
    · exact hg j
  have ha (j) : a j ∈ P := mem_insert_of_mem _ (mem_range_self j)
  intro A hA
  let B := fun j => GuanMa.normalize (A j) (hA j).1
  have hB (j) : (B j).Strict ∧ (B j).Solves k (data k φ (a j)) := hA j
  have hu (m : ℕ) : JetBound (tube n) (fun j => (GuanMa.radial (B j)).s) m := by
    have h := uniform hk hkn hc hp hP hpa ha hs ht B hB m
    apply (GuanMa.radial_bounds h).congr (tube_open n)
    intro j w hw
    exact (Cone.restrict (B j) ⟨_,unit_mem (tube_ne hw)⟩).symm
  choose M hM using fun m => (hu m).bound m le_rfl
  exact ⟨fun j => GuanMa.radial (B j),tube n,M,fun _ => rfl,tube_open n,tube_sphere n,
    fun j _ hx => ((hu 0).smooth j _ hx).contDiffWithinAt,hM⟩

end ChristoffelMinkowski.Spherical.ProductSupport

namespace ChristoffelMinkowski.Spherical
open Approximation

variable {n k : ℕ} {φ : Ambient n → ℝ}

/-- The whole argument of §7, assuming only convergence of the strict flows. -/
theorem weak_case_from_strict (hk : 0 < k) (hkn : k ≤ n)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (root k φ) r)
    (hflow : ∀ ψ : Ambient n → ℝ, WeakLimit.StrictData (area n) k ψ →
      ∃ W, Converges k ψ W) :
    ∃ (B : WeakLimit.Support (Ambient n) n) (K : Set (Ambient n)),
      IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧ Support.IsSupport K (fun u => B.s u.val) ∧
      B.Strict ∧ Prescribed k (fun u => B.s u.val) (fun u => φ u.val) := by
  obtain ⟨p,hp',hg,hd,ht⟩ := strict_parameters hk hc hp hm hweak
  have he := ProductSupport.estimates hk hkn hc hp hp' hg hd ht
  exact weak_case_of_sequence hk hkn hp hweak hflow hd ht (he.precompact hk hp ht)

end ChristoffelMinkowski.Spherical
