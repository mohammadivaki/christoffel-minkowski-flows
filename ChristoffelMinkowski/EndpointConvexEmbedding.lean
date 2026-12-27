module

public import ChristoffelMinkowski.EndpointConvexGeometry

/-!
# Passing the chord estimate and tangent balls to a smooth limit

A uniform lower estimate on all chord lengths implies injectivity.
The same estimate on difference quotients along curves implies
injectivity of the differential on the tangent space. In passing
an enclosing ball to the limit at a given label we use compactness
of the sphere of normals.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Endpoint

open Continuation

variable {n : ℕ} {X Y : C(Directions n, Ambient n)} {C R T : ℝ} {W : ℝ → Slice n}

theorem injective_of_chords (hi : Function.Injective X)
    (h : ∀ y z, ‖X y - X z‖ ^ 2 ≤ C * ‖Y y - Y z‖ ^ 2) :
    Function.Injective Y := by
  intro y z he
  have hh := h y z
  rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  exact hi (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith)))

private theorem velocity_zero {f g : ℝ → Ambient n} {v : Ambient n}
    (hf : HasDerivAt f v 0) (hg : HasDerivAt g 0 0)
    (h : ∀ t, ‖f t - f 0‖ ^ 2 ≤ C * ‖g t - g 0‖ ^ 2) : v = 0 := by
  have h₀ : ‖v‖ ^ 2 ≤ C * ‖(0 : Ambient n)‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto (hf.tendsto_slope.norm.pow 2)
      ((hg.tendsto_slope.norm.pow 2).const_mul C) (Eventually.of_forall fun t => ?_)
    simp only [slope_def_module,norm_smul,mul_pow]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h t) (sq_nonneg _)
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at h₀
  exact norm_eq_zero.mp (by nlinarith)

private theorem curve_derivative {Z : Ambient n → Ambient n}
    (hz : ∀ y : Directions n, Z y.val = X y) {y : Directions n}
    (hs : ContDiffAt ℝ ∞ Z y.val) {v : Ambient n} {c : ℝ → Directions n}
    (hc : c 0 = y) (hd : HasDerivAt (fun t => (c t).val) v 0) :
    HasDerivAt (fun t => X (c t)) (fderiv ℝ Z y.val v) 0 := by
  have hs' : ContDiffAt ℝ ∞ Z (c 0).val := by rwa [hc]
  have h := (hs'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => (c t).val) 0 hd
  simpa only [Function.comp_def,hz,hc] using h

theorem immersed_of_chords (hi : Immersed X)
    (h : ∀ y z, ‖X y - X z‖ ^ 2 ≤ C * ‖Y y - Y z‖ ^ 2)
    {Z : Ambient n → Ambient n}
    (hz : ∀ y : Directions n, Z y.val = Y y ∧ ContDiffAt ℝ ∞ Z y.val) :
    Immersed Y := by
  obtain ⟨V,hV⟩ := hi
  refine ⟨Z,fun y => ⟨(hz y).1,(hz y).2,?_⟩⟩
  intro a ha b hb he
  have hv : a-b ∈ Tangent y := (Tangent y).sub_mem ha hb
  obtain ⟨c,hc,hd⟩ := InitialSphere.tangent y (a-b)
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)
  have hg := curve_derivative (fun y => (hz y).1) (hz y).2 hc hd
  rw [map_sub,he,sub_self] at hg
  have hf := curve_derivative (fun y => (hV y).1) (hV y).2.1 hc hd
  have hh := velocity_zero hf hg (fun t => h (c t) (c 0))
  rw [map_sub] at hh
  exact (hV y).2.2 ha hb (sub_eq_zero.mp hh)

theorem limiting_balls (hT : 0 < T)
    (hb : ∀ t ∈ Ico 0 T, ∀ y, Enclosed (W t).X y ((W t).ν y) R)
    (hy : ∀ y, Tendsto (fun t => (W t).X y) (𝓝[<] T) (𝓝 (Y y))) :
    ∀ y, ∃ u, Enclosed Y y u R := by
  intro y
  obtain ⟨a,_,_,ht⟩ := exists_seq_strictMono_tendsto_nhdsWithin T
  obtain ⟨u,σ,hσ,hν⟩ := CompactSpace.tendsto_subseq (fun i => (W (a i)).ν y)
  have hτ := ht.comp hσ.tendsto_atTop
  refine ⟨u,Enclosed.limit (F := fun i => (W (a (σ i))).X) ?_
    (fun z => (hy z).comp hτ) hν⟩
  have hI : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t h₁ h₂
    exact ⟨le_of_lt h₂,h₁⟩
  exact (hτ.eventually hI).mono fun _ ht => hb _ ht y

end ChristoffelMinkowski.Spherical.Endpoint
