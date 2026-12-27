module

public import ChristoffelMinkowski.ClosedEntropy
public import ChristoffelMinkowski.UniformHomotopyFamily
public import ChristoffelMinkowski.UniformHomotopySteiner

/-!
# The uniform estimates in the proof of Corollary 1.2

For every τ in [0,1) we use Theorem 1.1 with the dilation prescribed
by (6.6) to obtain a solution for the density in Lemma 7.1. We bound
all smooth strictly convex solutions after translation to the Steiner
point. For each order m a single constant applies throughout [0,1).
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Homotopy Spherical Approximation Continuation

variable {n k : ℕ} {φ : Directions n → ℝ}

/-- The family from Lemma 7.1, the existence assertion on p. 2391, and
the uniform estimates on the supports. The last assertion allows every
choice of origin for the input support s. We take its radial extension
after subtracting the first spherical harmonics. -/
theorem section_7_estimates (hk : 0 < k) (hkn : k ≤ n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 ≤ radius (root k φ) u v ho) :
    ∃ z : ℝ → Ambient n, ContinuousOn z (Icc (0 : ℝ) 1) ∧ z 0 = 0 ∧ z 1 = 0 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ v, ClosedEntropyPoint (area n) k
        (interpolate (root k φ) τ) v ↔ v = z τ) ∧
      (∀ τ ∈ Ico (0 : ℝ) 1, let ψ := density k (interpolate (root k φ) τ) (z τ)
        ∃ B, SmoothSolution k (radial ψ) B ∧ GuanMa.Orthogonal B) ∧
      ∀ m : ℕ, ∃ C ≥ (1 : ℝ), ∀ τ ∈ Ico (0 : ℝ) 1,
        ∀ s : Directions n → ℝ, Smooth s →
          Prescribed k s (density k (interpolate (root k φ) τ) (z τ)) →
          ∀ j ≤ m, ∀ x ∈ tube n,
            ‖iteratedFDeriv ℝ j (radial (atSteiner s)) x‖ ≤ C := by
  obtain ⟨z,hz,h₀,h₁,hmin,hstrict⟩ := lemma_7_1_closed hk hs hp hm hc
  let ψ := fun τ => density k (interpolate (root k φ) τ) (z τ)
  have hd (τ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
      WeakLimit.StrictData (area n) k (radial (ψ τ)) := by
    obtain ⟨_,hs',hp',hm',hc'⟩ := hstrict τ hτ
    exact strict_data k hs' hp' hm' hc'
  refine ⟨z,hz,h₀,h₁,fun τ hτ => (hmin τ hτ).2.2,?_,?_⟩
  · intro τ hτ
    obtain ⟨_,_,_,_,_,_,_,_,D,_,hD,_⟩ :=
      theorem_1_1_rescaled hk hkn (hd τ hτ) (strict_sphere n)
    exact ⟨GuanMa.normalize D hD.positive, smooth_solution hD.positive hD.density,
      GuanMa.normalized D hD.positive⟩
  have hf : Newton.Smooth (radial φ) := smooth_iff.mp hs
  have hpos : ∀ u : Directions n, 0 < radial φ u.val := by simpa only [radial_val] using hp
  have hroot : Approximation.root k (radial φ) = root k φ := by
    funext u
    rw [Approximation.root,radial_val,root]
  have hcont : Continuous (root k φ) := by
    have h := hf.cont
    simp only [radial_val] at h
    exact h.rpow_const (fun u => Or.inl (hp u).ne')
  have hg (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ∀ u, 0 < gap (interpolate (Approximation.root k (radial φ)) τ) (z τ) u := by
    rw [hroot]
    exact (mem_interior_iff (interpolate_continuous hcont τ)).mp (hmin τ hτ).1
  have hψ (τ) (u : Directions n) : extension k (radial φ) (τ,z τ) u.val = ψ τ u := by
    unfold ψ
    rw [← hroot]
    rfl
  have he (τ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
      WeakLimit.StrictData (area n) k (extension k (radial φ) (τ,z τ)) := by
    refine ⟨fun u => ?_,?_,?_,?_⟩
    · have hF := Homotopy.smooth_extension (k := k) (p := (τ,z τ))
        (hf u) (hpos u) (hg τ (Ico_subset_Icc_self hτ) u)
      exact hF.comp (f := fun x => ((τ,z τ),x)) u.val (contDiffAt_const.prodMk contDiffAt_id)
    · simpa only [hψ,radial_val] using (hd τ hτ).positive
    · simpa only [hψ,radial_val] using (hd τ hτ).moment
    · simpa only [hψ,radial_val] using (hd τ hτ).strict
  intro m
  obtain ⟨C,hC,hu⟩ := Spherical.uniform_homotopy hk hkn hf hpos hz hg he m
  refine ⟨C,hC,fun τ hτ s hs' hsol j hj x hx => ?_⟩
  have hsol' : Prescribed k (fun u => radial s u.val)
      (fun u => extension k (radial φ) (τ,z τ) u.val) := by
    simpa only [radial_val,hψ] using hsol
  obtain ⟨B,hb,hB,hr⟩ := prescribed_representative hk hkn (smooth_iff.mp hs') hsol'
  simp only [radial_val] at hr
  have heq : radial (atSteiner s) =ᶠ[𝓝 x] (GuanMa.radial (GuanMa.normalize B hb)).s := by
    filter_upwards [(tube_open n).mem_nhds hx] with y hy
    change atSteiner s (directionOf y) = (GuanMa.normalize B hb).s (unit y)
    rw [← directionOf_val hy,hr]
  rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
  exact hu τ hτ B hb hB j hj x hx

/-- The constant is independent of the parameter, the choice of entropy
minimizer and the choice of smooth strictly convex solution of (1.1). -/
theorem uniform_homotopy (hk : 0 < k) (hkn : k ≤ n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 ≤ radius (root k φ) u v ho)
    (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ τ ∈ Ico (0 : ℝ) 1, ∀ z : Ambient n,
      ClosedEntropyPoint (area n) k (interpolate (root k φ) τ) z →
      ∀ s : Directions n → ℝ, Smooth s →
        Prescribed k s (density k (interpolate (root k φ) τ) z) →
        ∀ j ≤ m, ∀ x ∈ tube n,
          ‖iteratedFDeriv ℝ j (radial (atSteiner s)) x‖ ≤ C := by
  obtain ⟨z,_,_,_,hmin,_,hu⟩ := section_7_estimates hk hkn hs hp hm hc
  obtain ⟨C,hC,h⟩ := hu m
  refine ⟨C,hC,fun τ hτ v hv => ?_⟩
  rw [(hmin τ (Ico_subset_Icc_self hτ) v).mp hv]
  exact h τ hτ

/-- In particular, one may take the solutions sτ in the proof of
Corollary 1.2 with Steiner point zero for every τ. Here the bound is on
the supports of the chosen solutions themselves. -/
theorem normalized_homotopy (hk : 0 < k) (hkn : k ≤ n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 ≤ radius (root k φ) u v ho) :
    ∃ (z : ℝ → Ambient n) (B : ↥(Ico (0 : ℝ) 1) → WeakLimit.Support (Ambient n) n),
      ContinuousOn z (Icc (0 : ℝ) 1) ∧ z 0 = 0 ∧ z 1 = 0 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ClosedEntropyPoint (area n) k
        (interpolate (root k φ) τ) (z τ)) ∧
      (∀ τ, SmoothSolution k (radial (density k (interpolate (root k φ) τ.val) (z τ.val)))
        (B τ) ∧ GuanMa.Orthogonal (B τ)) ∧
      ∀ m : ℕ, ∃ C ≥ (1 : ℝ), ∀ τ, ∀ j ≤ m, ∀ x ∈ tube n,
        ‖iteratedFDeriv ℝ j (radial (fun u => (B τ).s u.val)) x‖ ≤ C := by
  obtain ⟨z,hz,h₀,h₁,hmin,hsol,hu⟩ := section_7_estimates hk hkn hs hp hm hc
  choose B hB using fun τ : ↥(Ico (0 : ℝ) 1) => hsol τ.val τ.prop
  refine ⟨z,B,hz,h₀,h₁,fun τ hτ => (hmin τ hτ _).mpr rfl,hB,fun m => ?_⟩
  obtain ⟨C,hC,h⟩ := hu m
  refine ⟨C,hC,fun τ => ?_⟩
  let s := fun u : Directions n => (B τ).s u.val
  have hs' : Smooth s := fun u => ⟨_,(B τ).smooth u,Eventually.of_forall fun _ => rfl⟩
  have hψ : Prescribed k s (density k (interpolate (root k φ) τ.val) (z τ.val)) := by
    intro u
    exact ⟨_,⟨(hB τ).1.positive u,(B τ).principal u⟩,
      ((hB τ).1.density u).trans (radial_val _ _)⟩
  have hzero : (∫ u : Directions n, s u • u.val ∂area n) = 0 := (hB τ).2
  have hfixed : atSteiner s = s := by
    funext u
    simp [atSteiner,steinerPoint,hzero]
  simpa only [hfixed] using h τ.val τ.prop s hs' hψ

end ChristoffelMinkowski.Paper
