module

public import ChristoffelMinkowski.RadialWeight

/-!
# The lower order terms in the radial equation

The anisotropy evaluated at the normal and the factor v are smooth
functions of the direction, the radius and its first derivative.
A bound for the second derivatives controls the spatial variation of
these arguments. For their variation in time we use (6.1) and the
estimate of Andrews on the first derivative.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
    {P : Bounds} {I : Set ℝ} {A B C α : ℝ}

namespace FirstOrder

def coords (f : Ambient n → ℝ) (x : Ambient n) : FirstJet n :=
  (x, f x, fderiv ℝ f x)

def lower (k : ℕ) (φ : Ambient n → ℝ) (j : FirstJet n) : ℝ × ℝ :=
  (φ (Shape.normal j) ^ (-(1 : ℝ) / k), ⟪j.1, Shape.normal j⟫⁻¹)

theorem lower_smooth (hd : WeakLimit.StrictData (area n) k φ)
    {j : FirstJet n} (hu : j.1 ∈ sphere (0 : Ambient n) 1) (hr : 0 < j.2.1) :
    ContDiffAt ℝ ∞ (lower k φ) j := by
  have hn := Shape.normal_smooth (j := j) hu hr
  let v : Directions n := ⟨Shape.normal j, unit_mem (normalVector_ne hu hr)⟩
  have hc : ⟪j.1,Shape.normal j⟫ ≠ 0 := by
    have hu' : ‖j.1‖ = 1 := by simpa using hu
    have hm : ⟪normalVector j, j.1⟫ = j.2.1 := by
      simp [normalVector, inner_sub_left, real_inner_smul_left, hu']
    rw [real_inner_comm, Shape.normal, unit, real_inner_smul_left, hm]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (normalVector_ne hu hr))) hr.ne'
  exact (((hd.smooth v).comp j hn).rpow_const_of_ne (hd.positive v).ne').prodMk
    ((contDiffAt_fst.inner ℝ hn).inv hc)

def jets (n : ℕ) (P : Bounds) (C : ℝ) : Set (FirstJet n) :=
  sphere (0 : Ambient n) 1 ×ˢ (Icc (2 * P.δ) P.D ×ˢ closedBall 0 C)

theorem lower_lipschitz (hd : WeakLimit.StrictData (area n) k φ) (P : Bounds) (C : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ jets n P C, ‖lower k φ x‖ ≤ M) ∧
      ∀ x ∈ jets n P C, ∀ y ∈ jets n P C, dist (lower k φ x) (lower k φ y) ≤ K * dist x y := by
  have hc : IsCompact (jets n P C) :=
    (isCompact_sphere _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hs (x) (hx : x ∈ jets n P C) : ContDiffAt ℝ 1 (lower k φ) x :=
    (lower_smooth hd hx.1 ((mul_pos zero_lt_two P.radius_pos).trans_le hx.2.1.1)).of_le
      (by simp)
  have hl : LocallyLipschitzOn (jets n P C) (lower k φ) := by
    intro x hx
    obtain ⟨K,s,hm,hk⟩ := (hs x hx).exists_lipschitzOnWith
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hm, hk⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := lower k φ) (s := jets n P C) hc hl
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (f := lower k φ)
    (fun x hx => (hs x hx).continuousAt.continuousWithinAt)
  refine ⟨max 1 K, le_max_left _ _, max 0 M, le_max_left _ _,
    fun x hx => (hM x hx).trans (le_max_right _ _), fun x hx y hy => ?_⟩
  exact (LipschitzOnWith.dist_le_mul (f := lower k φ) (s := jets n P C) (K := K) hK
    x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- Spatial Lipschitz continuity for every function with the indicated
bounds, using the normalized straight segment for nearby directions. -/
theorem spatial_lipschitz (n : ℕ) (C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : Ambient n → ℝ, Newton.Smooth f →
      (∀ j ≤ 2, ∀ u : Directions n, ‖iteratedFDeriv ℝ j f u.val‖ ≤ C) →
      ∀ u v : Directions n, dist (coords f u.val) (coords f v.val) ≤ L * dist u v := by
  let F := {f : Ambient n → ℝ // Newton.Smooth f ∧
    ∀ j ≤ 2, ∀ u : Directions n, ‖iteratedFDeriv ℝ j f u.val‖ ≤ C}
  let S := sphere (0 : Ambient n) 1
  have hf : JetBound S (fun f : F => f.val) 2 :=
    ⟨fun f x hx => f.prop.1 ⟨x,hx⟩, fun j hj => ⟨C, fun f x hx => f.prop.2 j hj ⟨x,hx⟩⟩⟩
  have hi : JetBound S (fun _ : F => id) 1 :=
    JetBound.fixed (isCompact_sphere _ _) Subset.rfl (fun _ _ => contDiffAt_id)
  have hj : JetBound S (fun f : F => coords f.val) 1 :=
    hi.pair ((hf.mono (by decide)).pair hf.derivative)
  have hh : JetBound (tube n) (fun f : F => coords f.val ∘ unit) 1 :=
    hj.comp (tube_fixed (fun _ hx => unit_smooth hx) _) (fun _ _ hx => unit_mem (tube_ne hx))
  obtain ⟨D,hD,hb⟩ := hh.uniform
  have hD' : 0 < D := zero_lt_one.trans_le hD
  refine ⟨4*D, by positivity, fun f hs hc u v => ?_⟩
  let i : F := ⟨f,hs,hc⟩
  let g := coords f ∘ unit
  have he (w : Directions n) : coords f w.val = g w.val := by simp [g, unit]
  rw [he u, he v]
  have hball : ball v.val (1/2 : ℝ) ⊆ tube n := by
    intro w hw
    have h := abs_norm_sub_norm_le w v.val
    rw [norm_eq_of_mem_sphere, abs_le] at h
    rw [mem_ball, dist_eq_norm] at hw
    change 1 / 2 < ‖w‖ ∧ ‖w‖ < 2
    constructor <;> linarith
  change dist (g u.val) (g v.val) ≤ 4 * D * dist u.val v.val
  rcases lt_or_ge (dist u.val v.val) (1/2 : ℝ) with hdist | hdist
  · have hd (w) (hw : w ∈ ball v.val (1/2 : ℝ)) : DifferentiableAt ℝ g w :=
      (hh.smooth i _ (hball hw)).differentiableAt (by simp)
    have hdf (w) (hw : w ∈ ball v.val (1/2 : ℝ)) : ‖fderiv ℝ g w‖ ≤ D := by
      simpa only [norm_iteratedFDeriv_one] using hb 1 le_rfl i _ (hball hw)
    rw [dist_eq_norm, dist_eq_norm]
    exact ((convex_ball v.val (1/2 : ℝ)).norm_image_sub_le_of_norm_fderiv_le hd hdf
      (mem_ball_self (by norm_num)) hdist).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · have hbound (w : Directions n) : ‖g w.val‖ ≤ D := by
      simpa only [norm_iteratedFDeriv_zero] using hb 0 (by decide) i _ (tube_sphere n w.prop)
    exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hbound u) (hbound v)).trans
      ((show D + D = 4*D*(1/2) by ring).trans_le
        (mul_le_mul_of_nonneg_left hdist (by positivity))))

/-- We can keep the constant B of the first derivative estimate when
passing from exponent (1+α)/2 to α/2. For small time differences the
factor |t-r|^(1/2) absorbs K. For large ones we use the zeroth order bound. -/
private theorem temporal_loss {d Δ K M : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hd : 0 ≤ d)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hB : (M+M)*K ≤ B)
    (h₀ : Δ ≤ M + M) (h₁ : d ≤ 1 → Δ ≤ K * (B * d ^ ((1+α)/2))) :
    Δ ≤ B * d ^ (α/2) := by
  have hk := zero_lt_one.trans_le hK
  have hb : 0 ≤ B := (mul_nonneg (add_nonneg hM hM) hk.le).trans hB
  rcases le_total d 1 with h | h
  · rcases le_total (K * d ^ (1/2 : ℝ)) 1 with hs | hs
    · refine (h₁ h).trans ?_
      rw [show (1+α)/2 = (1/2 : ℝ) + α/2 by ring, Real.rpow_add' hd
        (by linarith [hα.1])]
      calc
        _ = (K * d ^ (1/2 : ℝ)) * (B * d ^ (α/2)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hs
    · have he := Real.rpow_le_rpow_of_exponent_ge' hd h
        (show 0 ≤ α/2 by linarith [hα.1]) (show α/2 ≤ 1/2 by linarith [hα.2])
      calc
        Δ ≤ M + M := h₀
        _ ≤ (M+M) * (K * d ^ (α/2)) := le_mul_of_one_le_right (by positivity)
          (hs.trans (mul_le_mul_of_nonneg_left he hk.le))
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hB (by positivity)
  · exact h₀.trans (((le_mul_of_one_le_right (add_nonneg hM hM) hK).trans hB).trans
      (le_mul_of_one_le_right hb (Real.one_le_rpow h (by linarith [hα.1]))))

private theorem first_dist (f g : Ambient n → ℝ) (u : Directions n) :
    dist (fderiv ℝ f u.val) (fderiv ℝ g u.val) =
      dist (iteratedFDeriv ℝ 1 f u.val) (iteratedFDeriv ℝ 1 g u.val) := by
  have he : dist (iteratedFDeriv ℝ (0+1) f u.val) (iteratedFDeriv ℝ (0+1) g u.val) =
      dist (iteratedFDeriv ℝ 0 (fderiv ℝ f) u.val) (iteratedFDeriv ℝ 0 (fderiv ℝ g) u.val) := by
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ 0 (Ambient n) ℝ).symm.isometry.dist_eq _ _
  rw [he]
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]

theorem temporal_coords {G : Graph W z I} (hI : Convex ℝ I)
    (ha : α ∈ Ioo (0 : ℝ) 1) (hb : 0 ≤ B) (he : G.Evolves k φ)
    (h₀ : ∀ t ∈ I, ∀ u, |G.net k φ t u * G.v t u| ≤ B)
    (h₁ : Temporal I ((1+α)/2) B (G.jet 1))
    (t : ℝ) (ht : t ∈ I) (r : ℝ) (hr : r ∈ I) (u : Directions n) (hd : |t-r| ≤ 1) :
    dist (coords (G.ρ t) u.val) (coords (G.ρ r) u.val) ≤ B * |t-r| ^ ((1+α)/2) := by
  simp only [coords, Prod.dist_eq, dist_self, max_le_iff]
  refine ⟨by positivity, ?_, ?_⟩
  · have hm := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => G.ρ s u.val) (f' := fun s => G.net k φ s u * G.v s u)
      (C := B) (fun s hs => (he s hs u).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact h₀ s hs u) hr ht
    rw [← dist_eq_norm, Real.norm_eq_abs] at hm
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ hb)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hd
      (show 0 ≤ (1+α)/2 by linarith [ha.1]) (show (1+α)/2 ≤ 1 by linarith [ha.2])
  · rw [first_dist]
    exact h₁ t ht r hr u

end FirstOrder

open FirstOrder

/-- Uniform parabolic bounds for the anisotropy and the factor v on
a radial graph, for every sufficiently large choice of B. -/
theorem lower_order (hd : WeakLimit.StrictData (area n) k φ) (P : Bounds) (C : ℝ) :
    ∃ B₀ : ℝ, ∀ {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ}
      (h : ∀ t ∈ I, Regular W z t), Convex ℝ I →
      (graph h).radiiBound P.δ P.D → UniformJets (graph h) I 2 C →
      (graph h).Evolves k φ → ∀ {α B : ℝ}, α ∈ Ioo (0 : ℝ) 1 → B₀ ≤ B →
      (∀ t ∈ I, ∀ u, |(graph h).net k φ t u * (graph h).v t u| ≤ B) →
      Temporal I ((1+α)/2) B ((graph h).jet 1) →
      Parabolic I α B ((graph h).f k φ) ∧ Parabolic I α B (graph h).v := by
  obtain ⟨L,hL,hsp⟩ := spatial_lipschitz n C
  obtain ⟨K,hK,M,hM,hb,hl⟩ := lower_lipschitz hd P C
  have hk := zero_lt_one.trans_le hK
  refine ⟨max (K*L) ((M+M)*K), ?_⟩
  intro W z I h hI hr hc he α B ha hB h₀ h₁
  obtain ⟨hB₁,hB₂⟩ := max_le_iff.mp hB
  have hB' := (mul_nonneg hk.le hL).trans hB₁
  let G := graph h
  let D := fun t (u : Directions n) => coords (G.ρ t) u.val
  have hm (t) (ht : t ∈ I) (u) : D t u ∈ jets n P C := (dataAt_mem h ht hr hc u).1
  let H := fun t u => lower k φ (D t u)
  have heq (t) (ht : t ∈ I) (u) : H t u = (G.f k φ t u, G.v t u) := by
    change lower k φ (dataAt (radius W z t) u).1 = _
    rw [lower, Shape.normal_at (h t ht) u (hr t ht)]
    rfl
  have hdist (t) (ht : t ∈ I) (r) (hr' : r ∈ I) (u v) :
      dist (H t u) (H r v) ≤ M + M :=
    (dist_le_norm_add_norm _ _).trans (add_le_add (hb _ (hm t ht u)) (hb _ (hm r hr' v)))
  have hs : Spatial I α B H := by
    intro t ht u v
    rcases le_total (dist u v) 1 with h' | h'
    · have hδ := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h' ha.1.le ha.2.le
      rw [Real.rpow_one] at hδ
      have hh := hsp (G.ρ t) (G.smooth t ht) (fun j hj => hc j hj t ht) u v
      refine (hl _ (hm t ht u) _ (hm t ht v)).trans
        ((mul_le_mul_of_nonneg_left hh hk.le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul hB₁ hδ dist_nonneg hB'
    · exact (hdist t ht t ht u v).trans
        (((le_mul_of_one_le_right (add_nonneg hM hM) hK).trans hB₂).trans
          (le_mul_of_one_le_right hB' (Real.one_le_rpow h' ha.1.le)))
  have ht' : Temporal I (α/2) B H := by
    intro t ht r hr' u
    refine temporal_loss ha (abs_nonneg _) hK hM hB₂ (hdist t ht r hr' u u) ?_
    intro h'
    exact (hl _ (hm t ht u) _ (hm r hr' u)).trans
      (mul_le_mul_of_nonneg_left (temporal_coords hI ha hB' he h₀ h₁ t ht r hr' u h') hk.le)
  have hs' (t) (ht : t ∈ I) (u v) := by
    have hh := hs t ht u v
    rw [heq t ht, heq t ht, Prod.dist_eq, max_le_iff] at hh
    exact hh
  have ht'' (t) (ht : t ∈ I) (r) (hr' : r ∈ I) (u) := by
    have hh := ht' t ht r hr' u
    rw [heq t ht, heq r hr', Prod.dist_eq, max_le_iff] at hh
    exact hh
  exact ⟨⟨fun t ht u v => (hs' t ht u v).1, fun t ht r hr' u => (ht'' t ht r hr' u).1⟩,
    fun t ht u v => (hs' t ht u v).2, fun t ht r hr' u => (ht'' t ht r hr' u).2⟩

end ChristoffelMinkowski.Continuation.Radial
