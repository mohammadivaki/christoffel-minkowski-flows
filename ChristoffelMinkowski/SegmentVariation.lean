module

public import ChristoffelMinkowski.Moment
public import ChristoffelMinkowski.FamilyDensity
public import ChristoffelMinkowski.FamilyVariation
public import ChristoffelMinkowski.SupportUniqueness

/-!
# Variation of the multiplier on a family of strictly convex supports

The two test functions in the first variation are the reciprocal roots
of the prescribed density and the density of the moving support. We lift
both to the space of smooth functions with the norm of order two.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Space

variable {n k : ℕ} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {K : Set D} {s : D → Space n} {φ : Ambient n → ℝ} {a : D → Ambient n → ℝ}

theorem lift_root (k : ℕ) {b : Ambient n → ℝ} (hb : Newton.Smooth b)
    (hp : Positive (fun u : Directions n => b u.val)) :
    ∃ f : Space n, ∀ u, S n f u = b u.val ^ (-(1 : ℝ) / k) := by
  let c : C(Directions n, ℝ) := ⟨_, (hp.power (-(1 : ℝ) / k)).cont⟩
  have hc : Newton.Smooth (extend c) :=
    extend_smooth_of_smooth (g := fun w => b w ^ (-(1 : ℝ) / k))
      (fun u => (hb u).rpow_const_of_ne (hp.pos u).ne') (fun _ => rfl)
  obtain ⟨f, hf⟩ := lift c hc
  exact ⟨f, fun u => DFunLike.congr_fun hf u⟩

theorem lift_roots (hp : ∀ q ∈ K, Positive (P n k (s q)))
    (he : ∀ q ∈ K, extend (S n (s q)) = a q)
    (ha : ∀ q ∈ K, ∀ u : Directions n, ContDiffAt ℝ ∞ a.uncurry (q, u.val)) :
    ∃ g : D → Space n, ContinuousOn g K ∧
      ∀ q ∈ K, ∀ u, S n (g q) u = P n k (s q) u ^ (-(1 : ℝ) / k) := by
  let b := fun q => rawExtend (fun u : Directions n =>
    Newton.density k (a q) u ^ (-(1 : ℝ) / k))
  have hd q (hq : q ∈ K) u : Newton.density k (a q) u = P n k (s q) u := by
    rw [P_apply, he q hq]
  have hb (q) (hq : q ∈ K) (u : Directions n) :
      ContDiffAt ℝ ∞ b.uncurry (q, u.val) := by
    apply smooth_density_root (ha q hq)
    exact fun v => (hd q hq v).symm ▸ (hp q hq).pos v
  have hl (q) (hq : q ∈ K) : ∃ f : Space n, extend (S n f) = b q := by
    let c : C(Directions n, ℝ) := ⟨_, ((hp q hq).power (-(1 : ℝ) / k)).cont⟩
    have hc : extend c = b q := by
      rw [← rawExtend_eq_extend]
      exact congrArg rawExtend (funext fun u => congrArg (· ^ (-(1 : ℝ) / k)) (hd q hq u).symm)
    have hs : Newton.Smooth (extend c) := by
      rw [hc]
      intro u
      exact (hb q hq u).comp (f := fun w => (q, w)) _ (contDiffAt_const.prodMk contDiffAt_id)
    obtain ⟨z, hz⟩ := lift c hs
    exact ⟨z, by rw [hz, hc]⟩
  choose! g hg using hl
  refine ⟨g, continuousOn_of_eq_smooth hg hb, fun q hq u => ?_⟩
  rw [← extend_dir (S n (g q)) u, hg q hq]
  simp only [b, rawExtend_dir, hd q hq]


theorem prescribed_P {z : Space n}
    (hr : ∀ u, ∃ r, PrincipalRadii (S n z) u r) :
    Prescribed k (S n z) (P n k z) := by
  intro u
  obtain ⟨r, hr⟩ := hr u
  refine ⟨r, hr, ?_⟩
  rw [P_apply]
  exact (Newton.density_eq k (smooth z) (by simpa only [extend_dir] using hr)).symm

theorem bounds_of_smooth (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Positive (fun u : Directions n => φ u.val)) (hsm : Newton.Smooth φ)
    (hK : IsCompact K) (he : ∀ q ∈ K, extend (S n (s q)) = a q)
    (ha : ∀ q ∈ K, ∀ u : Directions n, ContDiffAt ℝ ∞ a.uncurry (q, u.val))
    (hr : ∀ q ∈ K, ∀ u, ∃ r, PrincipalRadii (S n (s q)) u r)
    (hc : ∀ q ∈ K, ∃ c : Ambient n, ∀ u, 0 < S n (s q) u - ⟪c, u.val⟫) :
    ∃ δ N A B : ℝ, 0 < δ ∧ 0 ≤ N ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ q ∈ K, MultiplierBound (area n) k (fun u => φ u.val) (S n) (P n k) (s q) δ N A B := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hs := continuousOn_of_eq_smooth he ha
  have hp q (hq : q ∈ K) : Positive (P n k (s q)) := by
    refine ⟨(P n k (s q)).continuous, fun u => ?_⟩
    obtain ⟨r, h, h'⟩ := prescribed_P (k := k) (hr q hq) u
    exact (pk_pos hkn h.1).trans_eq h'
  obtain ⟨f, hf⟩ := lift_root k hsm hφ
  obtain ⟨g, hg, hg'⟩ := lift_roots hp he ha
  refine MultiplierFamily.parameter_bounds (s := s) (L := fun q => fderiv ℝ (P n k) (s q))
    hK hφ hp hf hg' (fun q _ => (differentiable_P n k _).hasFDerivAt)
    ?_ ((differentiable_P n k).continuous.comp_continuousOn hs)
    (continuousOn_variation k hs (continuousOn_const (c := f))) (continuousOn_variation k hs hg)
  intro q hq
  obtain ⟨L, hL, ⟨N⟩⟩ := (model n k hk).newton (s q)
    ⟨_, prescribed_P (hr q hq)⟩ (hc q hq)
  have heq : fderiv ℝ (P n k) (s q) = L := hL.fderiv
  rw [heq]
  exact N.symmetricVariation

end ChristoffelMinkowski.Spherical.Space
