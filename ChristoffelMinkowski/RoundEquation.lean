module

public import ChristoffelMinkowski.RoundBounds
public import ChristoffelMinkowski.TubeChart

/-!
# The change of coordinates in Lemma 6.1

All bounds depend only on the data, the constants of Sections 3 and 4,
and the upper bound of Lemma 5.2. We use no positive lower bound for F.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical Evolution Pinching

variable {n k : ℕ} {u : Directions n} {φ : Ambient n → ℝ} {W : ℝ → Slice n}
  {P : Bounds} {t U l L H : ℝ} {z : Ambient n} {I J : Set ℝ} {Z : Slice n}

theorem coordinate_change (hk : 0 < k) (hkn : k ≤ n)
    (hw : ∀ᶠ s in 𝓝 t, SolvesAt k φ W s) (hI : ∀ s ∈ I, Regular W z s) (ht : t ∈ I)
    (hz : closedBall z (2 * P.δ) ⊆ body (W t))
    (hD : ∀ y, ‖(W t).X y - z‖ ≤ P.D) (hu : speedF k W t (label W z t u) ≤ U)
    {p : PointData k P W t (label W z t u)} (hp : SpatialData.Compatible φ p)
    (hl : 0 < l) (hL : 0 < L) (hd : ∀ i, p.A.dF i ∈ Icc l L) (hf : p.A.f ≤ H) :
    Nonempty (CoordinateChange k P (graph hI) (Coeff.lower P l) (Coeff.upper P n k U L H) t u) := by
  let r := (radius W z t u.val)⁻¹
  let b := (2 * P.δ)⁻¹
  let d := Coeff.weights r p.A.dF
  obtain ⟨a,ha,he⟩ := diagonalize u d p.N.e
  have hn : Newton.Frame p.N.ν p.N.e :=
    TangentFrame.toNewton ⟨p.N.unit,p.N.tangent,p.N.orthogonal⟩
  have h := hI t ht
  have hw' := hw.self_of_nhds
  have hr : r ∈ Icc P.D⁻¹ b := by
    have hδ := mul_pos zero_lt_two P.radius_pos
    refine ⟨inv_anti₀ (h.positive u) ?_,inv_anti₀ hδ (h.radius_lower hw' hδ.le hz u)⟩
    rw [radius,direction_unit]
    exact hD _
  have hν : 2 * P.δ / P.D ≤ ⟪u.val,p.N.ν⟫ := by
    rw [← p.normal]
    exact cosine_lower h hw' P.radius_pos P.diameter_pos hz hD u
  have hκ (i) : |p.A.κ i| ≤ kBound P n k U := by
    rw [abs_of_pos (p.positive i)]
    refine (curvatureSpeed_comparison hk hkn p.positive P.eps_pos p.pinching i).2.trans ?_
    rw [← p.speed,← p.value]
    exact mul_le_mul_of_nonneg_left hu
      (inv_nonneg.mpr (mul_nonneg P.eps_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have hb (j) := Coeff.lower_order ha hn
    (show |r| ≤ b by rw [abs_of_pos (inv_pos.mpr (h.positive u))]; exact hr.2)
    (fun i => (abs_of_pos (hl.trans_le (hd i).1)).trans_le (hd i).2) hκ p.grad_bound j
  let M := Coeff.upper P n k U L H
  have hM : L * b ^ 2 ≤ M ∧ (n:ℝ) * (L * (2*b^2 + kBound P n k U * b)) ≤ M ∧
      (n:ℝ) * (b * P.G) ≤ M ∧ b ≤ M ∧ H ≤ M := by
    simpa only [Coeff.upper,max_le_iff,b] using (show Coeff.upper P n k U L H ≤ M from le_rfl)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hM
  let J := speedRound hkn hw h hI ha
  have hg := Speed.onRays hkn hw' h
  refine ⟨⟨p,J,symbolEntry d p.N.e a,Coeff.C r u.val p.N.ν p.A.dF p.A.κ p.N.e a,
    Coeff.R r p.N.grad p.N.e a,Coeff.N r p.N.ν a,fun j => ?_,
    fun j => ⟨(hb j).1.trans h₂,(hb j).2.1.trans h₃,(hb j).2.2.trans h₄⟩,
    hf.trans h₅,?_,?_,?_⟩⟩
  · have hj := Coeff.principal ha hn hr hν hl hL hd j
    exact ⟨hj.1,hj.2.trans h₁⟩
  · rw [Speed.material hkn hw h p,Coeff.angular hg ha]
    rfl
  · simp only [fun i => (Speed.principal hkn hw' h hp i).2]
    rw [Coeff.connection hg ha, he]
    rfl
  · simp only [fun i => (Speed.principal hkn hw' h hp i).1]
    exact Coeff.raised hg ha r p.N.grad p.N.e

/-- Uniform in the center, time interval, and solution. The restriction
to positive times is needed only for the two-sided time derivative. -/
theorem uniform_coordinates (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hb : SizeBounds k φ Z P) (ha : AnisotropyBounds k φ P.G P.H) (U : ℝ) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ {W : ℝ → Slice n} {I : Set ℝ} {z : Ambient n},
      W 0 = Z → (∀ t ∈ I, ∃ T, SolvesOn k φ W 0 T ∧ t ∈ Ico 0 T) →
      (∀ t ∈ I, closedBall z (2 * P.δ) ⊆ body (W t)) →
      (∀ t ∈ I, ∀ y, speedF k W t y ≤ U) →
      ∀ h : ∀ s ∈ I, Regular W z s, ∀ t ∈ I ∩ Ioi 0, ∀ u,
        Nonempty (CoordinateChange k P (graph h) l L t u) := by
  have hφ : Positive (fun u : Directions n => φ u.val) :=
    ⟨Newton.Smooth.cont hd.smooth,hd.positive⟩
  obtain ⟨H,hH⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hφ.power (-(1 : ℝ) / k)).cont.continuousOn
  obtain ⟨l,L,hl,hL,hE⟩ := pinched_ellipticity hk hkn P.eps_pos
  refine ⟨_,_,Coeff.lower_pos P hl,Coeff.upper_pos P n k U L H,?_⟩
  intro W I z h₀ hw hz hu h t ht u
  obtain ⟨T,hw',ht'⟩ := hw t ht.1
  have ht'' : t ∈ Ioo 0 T := ⟨ht.2,ht'.2⟩
  have hs : ∀ᶠ s in 𝓝 t, SolvesAt k φ W s :=
    by filter_upwards [isOpen_Ioo.mem_nhds ht''] with s hs using hw' s (Ioo_subset_Ico_self hs)
  let y := label W z t u
  obtain ⟨D⟩ := (principal_charts hw').spatial (hk.trans_le hkn) hd hw' t ht'' y
  obtain ⟨p,hp⟩ := D.compatible_point hk hkn hd hb ha h₀ hw' ht''
  have hD := hb.diameter ⟨T,W,h₀,hw',t,ht'⟩ z ((hz t ht.1)
    (mem_closedBall_self (mul_pos zero_lt_two P.radius_pos).le))
  apply coordinate_change hk hkn hs h ht.1 (hz t ht.1) hD (hu t ht.1 y) hp hl hL
  · intro i
    rw [p.linearization]
    exact hE _ p.positive p.pinching i
  · rw [hp.1]
    exact (le_abs_self _).trans (hH ((W t).ν y) (mem_univ _))

end ChristoffelMinkowski.Continuation.Radial
