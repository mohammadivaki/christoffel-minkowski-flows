module

public import ChristoffelMinkowski.ZhangEstimatePath
public import ChristoffelMinkowski.ZhangKernel

/-!
# Normalization in the a priori estimate

If the supremum of a solution is too large relative to its datum,
divide by that supremum. The new solution has uniform norm one,
and its datum is correspondingly small in the Hölder norm.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α R B t : ℝ} {f g : Ambient n → ℝ}

namespace InverseEstimate

theorem normalize (hg : Regular g) (hd : Control α B (D k f g)) {m : ℝ} (hm : 0 < m)
    {u : Directions n} (hu : m*B < ‖g u.val‖) :
    ∃ G : Ambient n → ℝ, Regular G ∧ (∀ v : Directions n, ‖G v.val‖ ≤ 1) ∧
      (∃ v : Directions n, ‖G v.val‖ = 1) ∧ Control α (1/m) (D k f G) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨u,mem_univ _⟩ hg.cont_value.norm.continuousOn
  have hx' : m*B < ‖g x.val‖ := hu.trans_le (hx (mem_univ _))
  have hpos := (mul_nonneg hm.le hd.nonneg).trans_lt hx'
  refine ⟨‖g x.val‖⁻¹ • g, hg.smul _, fun v => ?_, ⟨x,?_⟩, ?_⟩
  · rw [Pi.smul_apply, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hpos, mul_one]
    exact hx (mem_univ v)
  · rw [Pi.smul_apply, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · rw [D_smul k f hg]
    apply (hd.smul _).mono
    rw [norm_inv, norm_norm, inv_mul_eq_div, div_le_div_iff₀ hpos hm, one_mul, mul_comm]
    exact hx'.le

/-- A common Schauder estimate bounds the normalized sequence in $C^{2,\alpha}$. -/
theorem sequence (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hf : Bound α R f) (hp : Positive f)
    (hbad : ∀ m : ℝ, 0 < m → ∃ t ∈ Icc (0:ℝ) 1, ∃ (g : Ambient n → ℝ) (B : ℝ),
      Regular g ∧ Control α B (D k (path f t) g) ∧ ∃ u : Directions n, m*B < ‖g u.val‖) :
    ∃ (C : ℝ) (s : ℕ → ℝ) (G : ℕ → Ambient n → ℝ),
      (∀ i, s i ∈ Icc (0:ℝ) 1) ∧ (∀ i, Bound α C (G i)) ∧
      (∀ i, ∃ u : Directions n, ‖G i u.val‖ = 1) ∧
      ∀ i : ℕ, Control α (1 / ((i:ℝ) + 1)) (D k (path f (s i)) (G i)) := by
  obtain ⟨C,_,hC⟩ := path_schauder hk hkn hα ha hf hp
  have h (i : ℕ) : ∃ t ∈ Icc (0:ℝ) 1, ∃ G : Ambient n → ℝ, Bound α C G ∧
      (∃ u : Directions n, ‖G u.val‖ = 1) ∧
      Control α (1 / ((i:ℝ) + 1)) (D k (path f t) G) := by
    have hm : 0 < (i:ℝ) + 1 := by positivity
    obtain ⟨t,ht,g,B,hg,hd,u,hu⟩ := hbad _ hm
    obtain ⟨G,hG,hv,hx,hD⟩ := normalize hg hd hm hu
    have hle : 1 / ((i:ℝ) + 1) ≤ 1 := (div_le_iff₀ hm).mpr (by simp)
    exact ⟨t, ht, G, by simpa using hC t ht hG hv (hD.mono hle), hx, hD⟩
  choose s hs G hG hx hD using h
  exact ⟨C,s,G,hs,hG,hx,hD⟩

/-- Continuity of the contraction at a convergent sequence of Hessians. -/
theorem limit_D (k : ℕ) (hf : Regular f) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (u : Directions n) {G : ℕ → Ambient n → ℝ}
    (hG : Tendsto (fun i => hessianMatrix (G i) u.val) atTop (𝓝 (hessianMatrix g u.val))) :
    Tendsto (fun i => D k (path f (s i)) (G i) u) atTop (𝓝 (D k (path f t) g u)) := by
  have hc : Continuous (fun p : ℝ × Mat n =>
      fderiv ℝ (elemSymmMatrix k) (hessianMatrix (path f p.1) u.val) p.2) := by
    have hh : Continuous (fun p : ℝ × Mat n => hessianMatrix (path f p.1) u.val) :=
      (path_hessian_continuous hf).comp (continuous_fst.prodMk continuous_const)
    exact (((Hessian.density_smooth k).fderiv_right (m := ∞) (by simp)).continuous.comp hh).clm_apply
      continuous_snd
  exact (hc.tendsto (t, hessianMatrix g u.val)).comp (hs.prodMk_nhds hG)

/-- Any limit of such a sequence solves the homogeneous equation on
the limiting body, so evenness forces the limit to vanish. -/
theorem limit_zero (hk : 0 < k) (hkn : k ≤ n) (hf : Regular f) (hp : Positive f)
    {s : ℕ → ℝ} (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) {G : ℕ → Ambient n → ℝ}
    (hd : ∀ i : ℕ, Control α (1 / ((i:ℝ) + 1)) (D k (path f (s i)) (G i)))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (hg : Regular g)
    (hG : ∀ u : Directions n, Tendsto (fun i => hessianMatrix (G (σ i)) u.val)
      atTop (𝓝 (hessianMatrix g u.val))) : g = 0 := by
  obtain ⟨t,ht,τ,hτ,hlim⟩ := isCompact_Icc.tendsto_subseq (x := s ∘ σ) (fun i => hs (σ i))
  refine kernel hk hkn (path_regular hf t) (path_positive hf hp ht) hg (fun u => ?_)
  have he := limit_D k hf hlim u (g := g) (G := G ∘ σ ∘ τ) ((hG u).comp hτ.tendsto_atTop)
  refine tendsto_nhds_unique he (squeeze_zero_norm (fun i => (hd (σ (τ i))).bound u) ?_)
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (hσ.tendsto_atTop.comp hτ.tendsto_atTop)

end InverseEstimate
end ChristoffelMinkowski.Zhang
