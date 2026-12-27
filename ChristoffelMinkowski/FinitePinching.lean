module

public import ChristoffelMinkowski.FamilyEstimates
public import ChristoffelMinkowski.AndrewsInequality
public import ChristoffelMinkowski.CurvatureContinuity

/-!
# Pinching before continuation

We apply Proposition 3.1 to solutions of the embedding equation on [0,T).
One initial solution suffices to bound the principal curvatures of the
initial slice. Those bounds and the bounds on the anisotropy determine
a pinching constant common to every solution with that initial slice.
-/

@[expose] public section
noncomputable section

open Set
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation Pinching

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n}

/-- The extension of f = φ^(-1/k) homogeneous of degree zero. -/
def normalRoot (k : ℕ) (φ : Ambient n → ℝ) (x : Ambient n) :=
  φ (‖x‖⁻¹ • x) ^ (-(1 : ℝ) / k)

theorem normalRoot_smooth (hd : WeakLimit.StrictData (area n) k φ) (u : Directions n) :
    ContDiffAt ℝ ∞ (normalRoot k φ) u.val := by
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc : ContDiffAt ℝ ∞ (fun w : Ambient n => ‖w‖⁻¹ • w) u.val :=
    ((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  have hf : ContDiffAt ℝ ∞ (fun w => φ w ^ (-(1 : ℝ) / k)) (‖u.val‖⁻¹ • u.val) := by
    simp only [norm_eq_of_mem_sphere, inv_one, one_smul]
    exact (hd.smooth u).rpow_const_of_ne (hd.positive u).ne'
  exact hf.comp (f := fun w : Ambient n => ‖w‖⁻¹ • w) _ hc

/-- Principal frames of the embedding on a finite interval. The spherical
Hessian of the anisotropy is evaluated at the outward unit normal. -/
structure FiniteFrames (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (T : ℝ) where
  A : ℝ → Directions n → Frame n
  curvatures : ∀ t ∈ Ico 0 T, ∀ y i, (A t y).κ i = (W t).κ y i
  multiplier_eq : ∀ t ∈ Ico 0 T, ∀ y, (A t y).μ =
    multiplier (area n) k (W t).p (fun v => φ v.val)
  coordinates : ∀ t ∈ Ioo 0 T, ∀ y, Nonempty (Coordinates k A t y (normalRoot k φ)
    (W t).X (fun z => ((W t).ν z).val))

namespace FiniteFrames

variable {W : ℝ → Slice n} {T : ℝ} (G : FiniteFrames k φ W T)

theorem continuous_curvatures (hw : SolvesOn k φ W 0 T) :
    ContinuousOn (fun p : ℝ × Directions n × Fin n => (G.A p.1 p.2.1).κ p.2.2)
      (Ico 0 T ×ˢ univ) :=
  hw.continuous_curvatures.congr fun p hp => G.curvatures p.1 hp.1 p.2.1 p.2.2

theorem derivative (hd : WeakLimit.StrictData (area n) k φ)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (y : Directions n) (i : Fin n) :
    ∃ (v : Directions n) (ho : ⟪((W t).ν y).val, v.val⟫ = 0),
      Homotopy.HasRadius ((W t).ν y) v ho (Approximation.root k φ) ((G.A t y).f + (G.A t y).q i) := by
  obtain ⟨P⟩ := G.coordinates t ht y
  let u := (W t).ν y
  have hn : u.val = P.N.ν := P.normal
  let v : Directions n := ⟨P.N.e i, by
    rw [Metric.mem_sphere, dist_zero_right]
    have hi := P.N.orthogonal i i
    rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at hi
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])⟩
  have ho : ⟪u.val,v.val⟫ = 0 := by rw [hn]; exact P.N.tangent i
  have he : Approximation.root k φ = fun w : Directions n => normalRoot k φ w.val := by
    funext w
    simp only [normalRoot, Approximation.root, norm_eq_of_mem_sphere, inv_one, one_smul]
  have hr : WeakLimit.radius (normalRoot k φ) u v.val = (G.A t y).f + (G.A t y).q i := by
    simp only [WeakLimit.radius, hn, P.gradient, P.hessian, v, P.N.radial,
      P.N.diagonal, P.value, sub_zero, add_comm]
  refine ⟨v, ho, ?_⟩
  rw [he, ← hr]
  exact WeakLimit.hasRadius_ambient _ _ ho (normalRoot_smooth hd _)

theorem maximum (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hκ : ∀ t ∈ Ioo 0 T, ∀ y i, 0 < (G.A t y).κ i) : TensorMaximumPrinciple G.A T :=
  tensor_maximum (z := fun t => (W t).X) (ν := fun t y => ((W t).ν y).val)
    hk hkn hκ (fun _ _ _ => normalRoot_smooth hd _) G.coordinates

theorem andrews (hk : 0 < k) (hkn : k ≤ n)
    (hκ : ∀ t ∈ Ioo 0 T, ∀ y i, 0 < (G.A t y).κ i) : AndrewsInequality G.A T :=
  andrews_inequality (z := fun t => (W t).X) (ν := fun t y => ((W t).ν y).val)
    hk hkn hκ G.coordinates

end FiniteFrames

/-- A single pinching constant works up to every positive existence time.
The choices of principal frames on different intervals need not agree. -/
theorem finite_pinching (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hstart : (lifetimes k φ Z).Nonempty)
    (hf : ∀ T : ℝ, 0 < T → ∀ W, W 0 = Z → SolvesOn k φ W 0 T →
      Nonempty (FiniteFrames k φ W T)) :
    ∃ ε > 0, ∀ T : ℝ, 0 < T → ∀ W, W 0 = Z → SolvesOn k φ W 0 T →
      ∀ t ∈ Ico 0 T, ∀ y i, ε * (∑ j, (W t).κ y j) ≤ (W t).κ y i := by
  have hn := hk.trans_le hkn
  have := directions_nonempty n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hφ : Positive (fun u : Directions n => φ u.val) :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hd.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  obtain ⟨b₀, hb₀, V, hv₀, hv⟩ := hstart
  have h₀ : (0 : ℝ) ∈ Ico 0 b₀ := ⟨le_rfl, hb₀⟩
  have hc : Continuous (fun p : Directions n × Fin n => Z.κ p.1 p.2) := by
    have hc' : Continuous (fun p : Directions n × Fin n => (V 0).κ p.1 p.2) :=
      hv.continuous_curvatures.comp_continuous ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
        (fun p => ⟨h₀, mem_univ p⟩)
    simpa only [hv₀] using hc'
  have hp (p : Directions n × Fin n) : 0 < Z.κ p.1 p.2 := by
    rw [← hv₀]
    exact inv_pos.mp (((hv 0 h₀).radii p.1).1 p.2)
  obtain ⟨m, M, hm, hM, hinit⟩ := positive_bounds hc hp
  obtain ⟨a, b, ha, hb, hQ⟩ := anisotropy_bounds hn hd
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (div_pos hm (mul_pos hM hn'))
    (div_pos ha (mul_pos hb hn')))
  have he := (lt_div_iff₀ (mul_pos hb hn')).mp (lt_min_iff.mp hlt).2
  have hi (y : Directions n) (i : Fin n) : ε * (∑ j, Z.κ y j) < Z.κ y i := by
    have hsum : (∑ j, Z.κ y j) ≤ M * n := by
      calc
        _ ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun j _ => (hinit (y, j)).2
        _ = M * n := by simp [mul_comm]
    exact (mul_le_mul_of_nonneg_left hsum hε.le).trans_lt
      (((lt_div_iff₀ (mul_pos hM hn')).mp (lt_min_iff.mp hlt).1).trans_le (hinit (y, i)).1)
  refine ⟨ε, hε, fun T hT W hw₀ hw => ?_⟩
  obtain ⟨G⟩ := hf T hT W hw₀ hw
  have hκ (t : ℝ) (ht : t ∈ Ioo 0 T) (y : Directions n) (i : Fin n) :
      0 < (G.A t y).κ i := by
    rw [G.curvatures t (Ioo_subset_Ico_self ht)]
    exact inv_pos.mp (((hw t (Ioo_subset_Ico_self ht)).radii y).1 i)
  have hμ (t : ℝ) (ht : t ∈ Ioo 0 T) (y : Directions n) : 0 < (G.A t y).μ := by
    have ht' := Ioo_subset_Ico_self ht
    rw [G.multiplier_eq t ht']
    refine multiplier_pos (area n) k ⟨(W t).p.continuous, fun u => ?_⟩ hφ
    obtain ⟨r, hr, h⟩ := (hw t ht').density u
    exact (pk_pos hkn hr.1).trans_eq h
  have hS (y : Directions n) (i : Fin n) : 0 < (G.A 0 y).S ε i := by
    apply sub_pos.mpr
    simpa only [Frame.H, G.curvatures 0 ⟨le_rfl, hT⟩, hw₀] using hi y i
  intro t ht y i
  have h := preserve_pinching (G.continuous_curvatures hw)
    (fun s hs z => Finset.sum_pos (fun j _ => hκ s hs z j) Finset.univ_nonempty)
    hμ hb (fun s hs z j => by
      obtain ⟨v, ho, hr⟩ := G.derivative hd s hs z j
      exact hQ _ v ho _ hr) (G.maximum hk hkn hd hκ) (G.andrews hk hkn hκ) hε he hS t ht y i
  simpa only [Frame.H, G.curvatures t ht] using h.le

end ChristoffelMinkowski.Spherical
