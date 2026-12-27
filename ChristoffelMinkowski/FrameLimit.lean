module

public import ChristoffelMinkowski.Comparison
import Mathlib.Tactic.Linarith

/-!
# Principal frames in the limit in Section 7

We extract a convergent subsequence of frames at a fixed normal.
We then compare the ordered diagonal entries to prove convergence
of all principal radii along the original sequence.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric
open scoped RealInnerProductSpace
namespace ChristoffelMinkowski.WeakLimit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ}

/-- An orthonormal frame can be chosen in the limit, including when
several of the limiting principal radii agree. -/
theorem frame_subseq (e : ℕ → OrthonormalBasis (Fin n) ℝ V) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ V) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ i, Tendsto (fun j => e (σ j) i) atTop (𝓝 (b i)) := by
  let v (j : ℕ) (i : Fin n) : sphere (0 : V) 1 :=
    ⟨e j i, by rw [mem_sphere, dist_zero_right, (e j).orthonormal.1 i]⟩
  obtain ⟨a, σ, hσ, ha⟩ := CompactSpace.tendsto_subseq v
  have he (i) : Tendsto (fun j => e (σ j) i) atTop (𝓝 (a i).val) :=
    (continuous_subtypeVal.tendsto _).comp (tendsto_pi_nhds.mp ha i)
  have ho : Orthonormal ℝ (fun i => (a i).val) := by
    refine orthonormal_iff_ite.mpr fun i k => ?_
    have h := (he i).inner (𝕜 := ℝ) (he k)
    simp_rw [OrthonormalBasis.inner_eq_ite] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hdim : Fintype.card (Fin n) = Module.finrank ℝ V :=
    (Module.finrank_eq_card_basis (e 0).toBasis).symm
  have hspan := ho.linearIndependent.span_eq_top_of_card_eq_finrank' hdim
  refine ⟨OrthonormalBasis.mk ho hspan.ge, σ, hσ, ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact he

/-- Uniform convergence of diagonal quadratic forms on the unit sphere
preserves the principal frame representation. Only the frames require a
subsequence. -/
theorem frame_limit (e : ℕ → OrthonormalBasis (Fin n) ℝ V) (r : ℕ → Fin n → ℝ)
    (hr : ∀ j, Monotone (r j)) (g : V → ℝ) (hg : Continuous g)
    (ht : TendstoUniformlyOn (fun j w => ∑ i, r j i * ⟪e j i, w⟫ ^ 2)
      g atTop (Metric.sphere (0 : V) 1)) :
    ∃ (q : Fin n → ℝ) (b : OrthonormalBasis (Fin n) ℝ V),
      Monotone q ∧ Tendsto r atTop (𝓝 q) ∧
      ∀ w : V, ‖w‖ = 1 → g w = ∑ i, q i * ⟪b i, w⟫ ^ 2 := by
  obtain ⟨b, σ, hσ, hb⟩ := frame_subseq e
  have ht' : TendstoUniformlyOn (fun j w => ∑ i, r (σ j) i * ⟪e (σ j) i, w⟫ ^ 2)
      g atTop (sphere (0 : V) 1) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp ht ε hε)
  let q (i : Fin n) := g (b i)
  have hq (i) : Tendsto (fun j => r (σ j) i) atTop (𝓝 (q i)) := by
    have hu : Tendsto (fun j => e (σ j) i) atTop (𝓝[sphere (0 : V) 1] (b i)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hb i, Eventually.of_forall fun j => ?_⟩
      rw [mem_sphere, dist_zero_right, (e (σ j)).orthonormal.1 i]
    have h := ht'.tendsto_comp hg.continuousWithinAt hu
    simpa [OrthonormalBasis.inner_eq_ite, ite_pow, mul_ite, q] using h
  have hm : Monotone q := fun i j hij =>
    le_of_tendsto_of_tendsto (hq i) (hq j) (Eventually.of_forall fun l => hr (σ l) hij)
  have hd (w : V) (hw : ‖w‖ = 1) : g w = ∑ i, q i * ⟪b i, w⟫ ^ 2 := by
    have hmem : w ∈ sphere (0 : V) 1 := by rw [mem_sphere, dist_zero_right, hw]
    refine tendsto_nhds_unique (ht'.tendsto_at hmem) (tendsto_finsetSum _ fun i _ => ?_)
    exact (hq i).mul (((hb i).inner tendsto_const_nhds).pow 2)
  refine ⟨q, b, hm, tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr ?_, hd⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht (ε / 2) (half_pos hε)] with j hj
  have he (w : V) (hw : ‖w‖ = 1) :
      |(∑ k, q k * ⟪b k, w⟫ ^ 2) - ∑ k, r j k * ⟪e j k, w⟫ ^ 2| < ε / 2 := by
    rw [← hd w hw, ← Real.dist_eq]
    exact hj w (by rw [mem_sphere, dist_zero_right, hw])
  have hu := Spherical.compare_diagonal (e j) b (a := ε / 2) (hr j) hm
    (fun w hw => by linarith [(abs_lt.mp (he w hw)).1]) i
  have hl := Spherical.compare_diagonal b (e j) (a := ε / 2) hm (hr j)
    (fun w hw => by linarith [(abs_lt.mp (he w hw)).2]) i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ChristoffelMinkowski.WeakLimit
