module

public import ChristoffelMinkowski.LemmaSeven
public import ChristoffelMinkowski.SphereRotations

/-!
# The homotopy in the introduction

The family of Section 7 joins the constant function one to φ. At each
parameter the derivatives of every order depend continuously on the
parameter in the norm of uniform convergence on the sphere.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Homotopy Approximation

variable {n k : ℕ} {φ : Ambient n → ℝ}

theorem sphere_moment_zero (n : ℕ) : (∫ u : Directions n, u.val ∂area n) = 0 := by
  let R : Ambient n ≃ₗᵢ[ℝ] Ambient n := LinearIsometryEquiv.neg ℝ
  have he := (Newton.sphereIso_preserving R).integral_comp
    (Newton.sphereIso R).measurableEmbedding (fun u => u.val)
  change (∫ u : Directions n, -u.val ∂area n) = _ at he
  rw [integral_neg] at he
  have hz : (2 : ℝ) • (∫ u : Directions n, u.val ∂area n) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact he.symm
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

theorem initial_entropy_point (hk : 0 < k) {z : Ambient n}
    (hz : EntropyPoint (area n) k (fun _ => 1) z) : z = 0 := by
  refine moment_unique (area n) hk continuous_const
    ((mem_interior_iff continuous_const).mp hz.1) (fun u => by simp [gap])
    (EntropyPoint.moment_eq_zero (area n) hk continuous_const hz) ?_
  simpa [moment, density, gap] using sphere_moment_zero n

/-- Continuity of the spatial derivatives is meant in the ambient
extension of the datum restricted to the sphere. -/
def SmoothFamily (ψ : ℝ → Ambient n → ℝ) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, ∀ m : ℕ,
    TendstoUniformlyOn (fun s => iteratedFDeriv ℝ m (ψ s)) (iteratedFDeriv ℝ m (ψ τ))
      (𝓝[Icc (0 : ℝ) 1] τ) (sphere (0 : Ambient n) 1)

theorem smooth_family (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    {z : ℝ → Ambient n} (hz : ContinuousOn z (Icc (0 : ℝ) 1))
    (he : ∀ τ ∈ Icc (0 : ℝ) 1,
      EntropyPoint (area n) k (interpolate (root k φ) τ) (z τ)) :
    SmoothFamily (fun τ => extension k φ (τ, z τ)) := by
  intro τ hτ m
  have hφ : Continuous (fun x : Directions n => φ x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hc x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hf : Continuous (root k φ) := hφ.rpow_const (fun x => Or.inl (hp x).ne')
  have hg := (mem_interior_iff (interpolate_continuous hf τ)).mp (he τ hτ).1
  have hs : ∀ x ∈ sphere (0 : Ambient n) 1,
      ContDiffAt ℝ ∞ (extension k φ).uncurry ((τ, z τ), x) := by
    intro x hx
    exact smooth_extension (hc ⟨x,hx⟩) (hp ⟨x,hx⟩) (hg ⟨x,hx⟩)
  have hu := uniform_partial_derivative hs m
  have ht : Tendsto (fun s => (s, z s)) (𝓝[Icc (0 : ℝ) 1] τ) (𝓝 (τ, z τ)) :=
    (continuousWithinAt_id.tendsto).prodMk_nhds (hz τ hτ).tendsto
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  exact ht.eventually (hu ε hε)

/-- The third condition in the introduction follows from the first two.
The path has the prescribed first moment throughout and the strict
support Hessian inequality for every parameter less than one. -/
theorem continuous_homotopy (hk : 0 < k)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (root k φ) r) :
    ∃ (z : ℝ → Ambient n) (ψ : ℝ → Ambient n → ℝ),
      (∀ τ, ψ τ = extension k φ (τ, z τ)) ∧ ContinuousOn z (Icc (0 : ℝ) 1) ∧
      z 0 = 0 ∧ z 1 = 0 ∧ ψ 0 = (fun _ => 1) ∧
      (∀ u : Directions n, ψ 1 u.val = φ u.val) ∧
      (∀ τ ∈ Ico (0 : ℝ) 1, WeakLimit.StrictData (area n) k (ψ τ)) ∧ SmoothFamily ψ ∧
      ∀ m : ℕ, TendstoUniformlyOn (fun τ => iteratedFDeriv ℝ m (ψ τ))
        (iteratedFDeriv ℝ m φ) (𝓝 1) (sphere (0 : Ambient n) 1) := by
  obtain ⟨z, he, hd, h₁, _, ht⟩ := lemma_7_1 hk hc hp hm hweak
  have h₀ : z 0 = 0 := by
    apply initial_entropy_point hk
    have hz : interpolate (root k φ) 0 = fun _ => 1 := by funext u; simp [interpolate]
    rw [← hz]
    exact he 0 (left_mem_Icc.mpr zero_le_one)
  have hc' : Continuous (fun x : Directions n => φ x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hc x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hf : Continuous (root k φ) := hc'.rpow_const (fun x => Or.inl (hp x).ne')
  have hz : ContinuousOn z (Icc (0 : ℝ) 1) := by
    refine continuousOn_entropy (area n) hk hf he ⟨max 0 (1 + sSup (range (root k φ))), ?_⟩
    intro τ hτ
    rcases hτ.2.eq_or_lt with rfl | hl
    · rw [h₁, norm_zero]
      exact le_max_left _ _
    exact (hd τ ⟨hτ.1, hl⟩).1.trans (le_max_right _ _)
  refine ⟨z, fun τ => extension k φ (τ, z τ), fun _ => rfl, hz, h₀, h₁, ?_, ?_,
    fun τ hτ => (hd τ hτ).2, smooth_family hc hp hz he, ht⟩
  · funext x
    simp [extension, h₀]
  · intro u
    simpa [extension, h₁] using density_root hk (hp u)

end ChristoffelMinkowski.Spherical
