module

public import ChristoffelMinkowski.SegmentVariation
public import ChristoffelMinkowski.Admissible

/-!
# Comparison on the segments between two solutions

For short times all the segments lie in one neighborhood of the common
initial support. We estimate the local term at a maximum of the difference
and differentiate the global term along the segments.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Space

variable {n k : ℕ} {x y : ℝ → Space n} {φ : Ambient n → ℝ} {T b ρ : ℝ}

/-- The lower bound is uniform in the time and the normal direction. -/
def RadiiBound (x : ℝ → Space n) (T ρ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ u, ∃ r, PrincipalRadii (S n (x t)) u r ∧ ∀ i, ρ ≤ r i

theorem RadiiBound.comparison (hx : RadiiBound x T ρ) (hy : RadiiBound y T ρ) :
    RadiusComparison n k ρ (fun t => S n (x t)) (fun t => S n (y t))
      (fun t => P n k (x t)) (fun t => P n k (y t)) T := by
  intro t ht u hm _
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  obtain ⟨r, hr, h₁⟩ := hx t ht' u
  obtain ⟨s, hs, h₂⟩ := hy t ht' u
  let σ := Tuple.sort r
  let τ := Tuple.sort s
  refine ⟨r ∘ σ, s ∘ τ, ?_, ?_, fun i => h₁ (σ i), fun i => h₂ (τ i),
    hr.compare hs (fun w => hm (mem_univ w))⟩
  · dsimp only
    rw [P_apply, Function.comp_def, pk_perm]
    exact Newton.density_eq k (smooth _) (by simpa only [extend_dir] using hr)
  · dsimp only
    rw [P_apply, Function.comp_def, pk_perm]
    exact Newton.density_eq k (smooth _) (by simpa only [extend_dir] using hs)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def betweenSupports (x y : ℝ → E) (q : ℝ × ℝ) :=
  x q.1 + q.2 • (y q.1 - x q.1)

theorem segments_near {x y : ℝ → E} (hx : ContinuousAt x 0) (hy : ContinuousAt y 0) (he : x 0 = y 0)
    {Q : E → Prop} (hq : ∀ᶠ z in 𝓝 (x 0), Q z) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, Q (betweenSupports x y (t, r)) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro r _
  have h₁ : ContinuousAt (fun q : ℝ × ℝ => x q.1) (0,r) :=
    hx.comp (f := Prod.fst) continuousAt_fst
  have h₂ : ContinuousAt (fun q : ℝ × ℝ => y q.1) (0,r) :=
    hy.comp (f := Prod.fst) continuousAt_fst
  have h : ContinuousAt (betweenSupports x y) (0,r) :=
    h₁.add (continuousAt_snd.smul (h₂.sub h₁))
  have hz : betweenSupports x y (0,r) = x 0 := by simp [betweenSupports, he]
  exact h.tendsto.eventually (by rwa [hz])

end


def SmoothFamily (x : ℝ → Space n) (b : ℝ) : Prop :=
  ∃ g : ℝ → Ambient n → ℝ, (∀ t ∈ Ico 0 b, extend (S n (x t)) = g t) ∧
    ∀ t ∈ Ico 0 b, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (t, u.val)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 700000 in
theorem smooth_segments (hx : SmoothFamily x b) (hy : SmoothFamily y b) (hT : T < b) :
    ∃ a : ℝ × ℝ → Ambient n → ℝ,
      (∀ q ∈ Icc 0 T ×ˢ Icc (0 : ℝ) 1, extend (S n (betweenSupports x y q)) = a q) ∧
      ∀ q ∈ Icc 0 T ×ˢ Icc (0 : ℝ) 1, ∀ u : Directions n,
        ContDiffAt ℝ ∞ a.uncurry (q, u.val) := by
  obtain ⟨f, hf, hf'⟩ := hx
  obtain ⟨g, hg, hg'⟩ := hy
  let a := fun q : ℝ × ℝ => fun w => f q.1 w + q.2 * (g q.1 w - f q.1 w)
  have ht (q : ℝ × ℝ) (hq : q ∈ Icc 0 T ×ˢ Icc (0 : ℝ) 1) :
      q.1 ∈ Ico 0 b := ⟨hq.1.1, hq.1.2.trans_lt hT⟩
  refine ⟨a, fun q hq => ?_, fun q hq u => ?_⟩
  · rw [betweenSupports, map_add, map_smul, map_sub, extend_add, extend_smul,
      sub_eq_add_neg, ← neg_one_smul ℝ (S n (x q.1)), extend_add, extend_smul,
      hf _ (ht q hq), hg _ (ht q hq)]
    funext w
    simp [a, sub_eq_add_neg, mul_add]
  · let π := fun p : (ℝ × ℝ) × Ambient n => (p.1.1, p.2)
    have hπ : ContDiffAt ℝ ∞ π (q, u.val) := contDiffAt_fst.fst.prodMk contDiffAt_snd
    have H := (hf' _ (ht q hq) u).comp (f := π) _ hπ
    have G := (hg' _ (ht q hq) u).comp (f := π) _ hπ
    exact H.add (contDiffAt_fst.snd.mul (G.sub H))


set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
theorem common_interval (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Positive (fun u : Directions n => φ u.val)) (hsm : Newton.Smooth φ)
    (hb : 0 < b) (hx : SmoothFamily x b) (hy : SmoothFamily y b)
    (hX : ∀ t ∈ Ico 0 b, FlowAt (area n) k (fun u => φ u.val) (S n) (P n k) x t)
    (hY : ∀ t ∈ Ico 0 b, FlowAt (area n) k (fun u => φ u.val) (S n) (P n k) y t)
    {p : Directions n → ℝ} (hp : Prescribed k (S n (x 0)) p)
    {c : Ambient n} (hc : ∀ u, 0 < S n (x 0) u - ⟪c, u.val⟫)
    (h₀ : S n (x 0) = S n (y 0)) :
    ∃ T ∈ Ioo (0 : ℝ) b, (∀ t ∈ Icc 0 T, S n (x t) = S n (y t)) ∧
      ∃ ρ > 0, RadiiBound x T ρ := by
  obtain ⟨ρ, hρ, hr⟩ := radius_near hp
  obtain ⟨_, hx', _⟩ := (hX 0 ⟨le_rfl, hb⟩).motion
  obtain ⟨_, hy', _⟩ := (hY 0 ⟨le_rfl, hb⟩).motion
  have hn := segments_near hx'.continuousAt hy'.continuousAt (injective n h₀)
    (hr.and (center_near hc))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hn
  obtain ⟨T, ht, ht'⟩ := exists_between (lt_min hb hε)
  obtain ⟨hb', hε'⟩ := lt_min_iff.mp ht'
  let K := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1
  have hh (q : ℝ × ℝ) (hq : q ∈ K) :=
    h (y := q.1) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.1.1]
      exact hq.1.2.trans_lt hε') q.2 hq.2
  obtain ⟨a, he, ha⟩ := smooth_segments hx hy hb'
  obtain ⟨δ, N, A, B, hδ, _, _, _, hm⟩ := bounds_of_smooth hk hkn hφ hsm
    (isCompact_Icc.prod isCompact_Icc) he ha
    (fun q hq u => by obtain ⟨r,h',_⟩ := (hh q hq).1 u; exact ⟨r,h'⟩)
    (fun q hq => ⟨c, (hh q hq).2⟩)
  have hr₁ : RadiiBound x T ρ := by
    intro t h₁
    simpa only [betweenSupports, zero_smul, add_zero] using
      (hh (t,0) ⟨h₁, left_mem_Icc.mpr zero_le_one⟩).1
  have hr₂ : RadiiBound y T ρ := by
    intro t h₁
    simpa only [betweenSupports, one_smul, add_sub_cancel] using
      (hh (t,1) ⟨h₁, right_mem_Icc.mpr zero_le_one⟩).1
  have hi {t} (h : t ∈ Icc (0 : ℝ) T) : t ∈ Ico 0 b := ⟨h.1, h.2.trans_lt hb'⟩
  refine ⟨T, ⟨ht, hb'⟩, ?_, ρ, hρ, hr₁⟩
  exact scalar_unique_of_segment hk hkn hφ hρ hδ (fun t ht => hX t (hi ht))
    (fun t ht => hY t (hi ht)) (fun t ht r hr => hm (t,r) ⟨⟨ht.1.le, ht.2⟩, hr⟩)
    (hr₁.comparison hr₂) (hr₂.comparison hr₁) h₀

end ChristoffelMinkowski.Spherical.Space
