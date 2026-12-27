module

public import ChristoffelMinkowski.NewtonData
public import ChristoffelMinkowski.SolutionLimit

/-!
# Guan–Ma, Theorem 1.2, for the smooth data in Section 7

We formalize the argument in §5 of Guan and Ma, Invent. Math. 151 (2003).
The deformation inequality (4.1), the strong minimum principle and the
Minkowski formula are stated separately. In particular no full rank
conclusion occurs in the hypotheses on the differential operator.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa

open Spherical Homotopy
variable {n k j : ℕ} {φ : Ambient n → ℝ} {S : WeakLimit.Support (Ambient n) n}

/-- On the nonnegative cone the positive elementary symmetric functions
are exactly the degrees up to the rank. -/
theorem pos_iff (hs : ∀ u i, 0 ≤ S.radii u i) (j : ℕ) (u : Directions n) :
    0 < σ S j u ↔ j ≤ S.rank u := by
  unfold σ pk WeakLimit.Support.rank
  constructor
  · intro h
    obtain ⟨s, hs', hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs'
    rw [← hcard]
    exact Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨hsub hi, Finset.prod_ne_zero_iff.mp hp i hi⟩
  · intro h
    obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq h
    refine Finset.sum_pos' (fun _ _ => Finset.prod_nonneg fun i _ => hs u i)
      ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
    exact Finset.prod_pos fun i hi =>
      (hs u i).lt_of_ne (Finset.mem_filter.mp (hsub hi)).2.symm

def Admissible (k : ℕ) (S : WeakLimit.Support (Ambient n) n) : Prop :=
  ∀ u : Directions n, ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < σ S j u

theorem admissible (hp : ∀ u : Directions n, 0 < φ u.val)
    (hs : ∀ u i, 0 ≤ S.radii u i) (he : S.Solves k φ) : Admissible k S := by
  intro u j _ hj
  apply (pos_iff hs j u).mpr
  exact hj.trans ((pos_iff hs k u).mp ((hp u).trans_eq (he u).symm))

/-- The diagonal second derivative test in a principal frame. The first
and second derivatives of w are along unit speed great circles. -/
def Inequality (S : WeakLimit.Support (Ambient n) n) (k : ℕ) (w R : Directions n → ℝ) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ u : Directions n,
    ∃ (e : OrthonormalBasis (Fin n) ℝ (Tangent u))
      (v : Fin n → Directions n) (ho : ∀ i, ⟪u.val, (v i).val⟫ = 0)
      (g H : Fin n → ℝ),
      (∀ i, (e i).val = (v i).val) ∧
      (∀ (a : Directions n) (h : ⟪u.val, a.val⟫ = 0),
        HasRadius u a h (fun x => S.s x.val)
          (∑ i, S.radii u i * ⟪e i, tangentVector u a h⟫ ^ 2)) ∧
      (∀ i, ∃ d : ℝ → ℝ, d 0 = g i ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun r => w (circle u (v i) (ho i) r)) (d t) t) ∧
        HasDerivAt d (H i) 0) ∧
      (∑ i, fderiv ℝ (pk k) (S.radii u) (Pi.single i 1) * H i) ≤
        R u + C₁ * Real.sqrt (∑ i, g i ^ 2) + C₂ * w u

def errorTerm (k l : ℕ) (φ : Ambient n → ℝ) (S : WeakLimit.Support (Ambient n) n)
    (τ : Directions n → ℝ) (u : Directions n) : ℝ :=
  (k : ℝ) * ((n : ℝ) - l) * φ u.val ^ (((k : ℝ) + 1) / k) * σ S l u * τ u

/-- The part of [GM03, Lemma 4.1] used here. The proof uses a tangent
direction in which the negative support Hessian of the reciprocal root
takes the value τ. Maximality of this value is unnecessary. -/
def Deformation (k : ℕ) (φ : Ambient n → ℝ) : Prop :=
  ∀ S : WeakLimit.Support (Ambient n) n, S.Solves k φ → (∀ u i, 0 ≤ S.radii u i) →
    Admissible k S → ∀ l, k ≤ l → l < n → (∃ c > 0, ∀ u, c ≤ σ S l u) →
    ∃ τ : Directions n → ℝ,
      (∀ u : Directions n, ∃ (v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
        HasRadius u v ho (Approximation.root k φ) (-τ u)) ∧
      Inequality S k (σ S (l+1)) (errorTerm k l φ S τ)

/-- The strong minimum principle restricted to the linearized operators
and the elementary symmetric functions occurring in the proof. -/
def StrongMinimum (n k : ℕ) : Prop :=
  ∀ S : WeakLimit.Support (Ambient n) n, (∀ u i, 0 ≤ S.radii u i) → Admissible k S →
    ∀ j : ℕ, (∀ u, 0 ≤ σ S j u) → Inequality S k (σ S j) 0 →
    ∀ u, σ S j u = 0 → ∀ v, σ S j v = 0

theorem remove_error {l : ℕ} (hln : l < n) (hp : ∀ u : Directions n, 0 < φ u.val)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (Approximation.root k φ) r)
    (hs : ∀ u i, 0 ≤ S.radii u i) {τ : Directions n → ℝ}
    (ht : ∀ u : Directions n, ∃ (v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
        HasRadius u v ho (Approximation.root k φ) (-τ u))
    (hi : Inequality S k (σ S (l+1)) (errorTerm k l φ S τ)) :
    Inequality S k (σ S (l+1)) 0 := by
  obtain ⟨a, b, ha, hb, H⟩ := hi
  refine ⟨a, b, ha, hb, fun u => ?_⟩
  obtain ⟨e, v, ho, g, Q, he, hv, hg, hQ⟩ := H u
  refine ⟨e, v, ho, g, Q, he, hv, hg, hQ.trans ?_⟩
  obtain ⟨w, hw, hr⟩ := ht u
  obtain ⟨r, hr', hr''⟩ := hweak u w hw
  have htau : τ u ≤ 0 := neg_nonneg.mp (hr'.trans_eq (radius_unique hr'' hr))
  have hl : 0 ≤ (n : ℝ) - l := sub_nonneg.mpr (by exact_mod_cast hln.le)
  have hn := nonneg hs l u
  have hp' := hp u
  apply add_le_add_left
  apply add_le_add_left
  unfold errorTerm
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) htau

/-- The proof of [GM03, Thm. 1.2] with smooth data. Take l to be the
least rank of the support Hessian. If l < n, the strong minimum principle
forces the polynomial of degree l+1 to vanish identically, contrary to
the Minkowski identity. -/
theorem full_rank (hk : 0 < k) (hp : ∀ u : Directions n, 0 < φ u.val)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (Approximation.root k φ) r)
    (hdef : Deformation k φ) (hmp : StrongMinimum n k) (hmink : Minkowski n) :
    WeakLimit.FullRank n k φ := by
  classical
  intro B hs he
  have : Nonempty (Directions n) := directions_nonempty _
  have had := admissible hp hs he
  have hex : ∃ l, ∃ u : Directions n, B.rank u = l :=
    ⟨_, Classical.arbitrary (Directions n), rfl⟩
  let l := Nat.find hex
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hmin (v : Directions n) : l ≤ B.rank v := Nat.find_min' hex ⟨v, rfl⟩
  have hkl : k ≤ l := ((pos_iff hs k u).mp (had u k hk le_rfl)).trans_eq hu
  by_cases hln : l < n
  · have hpos : Positive (σ B l) :=
      ⟨(continuous_pk l).comp B.continuous_radii, fun v => (pos_iff hs l v).mpr (hmin v)⟩
    obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMinOn univ_nonempty hpos.cont.continuousOn
    obtain ⟨τ, ht, hi⟩ := hdef B he hs had l hkl hln
      ⟨_, hpos.pos w, fun v => hw (mem_univ v)⟩
    have hu₀ : σ B (l+1) u = 0 := by
      exact le_antisymm (le_of_not_gt (fun h => (Nat.not_succ_le_self l)
        (((pos_iff hs _ _).mp h).trans_eq hu))) (nonneg hs _ _)
    have hz := hmp B hs had _ (nonneg hs (l+1)) (remove_error hln hp hweak hs ht hi) u hu₀
    have hB : Positive (fun v : Directions n => B.s v.val) :=
      ⟨continuous_iff_continuousAt.mpr fun v =>
        (B.smooth v).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
        B.positive⟩
    have hI := mul_pos (sub_pos.mpr (Nat.cast_lt (α := ℝ) |>.mpr hln))
      ((hB.mul hpos).integral_pos (area n))
    have hm := hmink B hs l hln
    rw [funext hz, integral_zero, mul_zero] at hm
    exact (hI.ne' hm).elim
  · intro v i
    have h := (not_lt.mp hln).trans (hmin v)
    have hr : B.rank v = (Finset.univ : Finset (Fin n)).card :=
      le_antisymm (Finset.card_filter_le _ _) (by simpa using h)
    exact (hs v i).lt_of_ne (Finset.card_filter_eq_iff.mp hr i (Finset.mem_univ _)).symm

end ChristoffelMinkowski.GuanMa

namespace ChristoffelMinkowski.Spherical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} {φ : Ambient n → ℝ}

/-- The application of [GM03, Thm. 1.2] in the last paragraph of Section 7.
The rank theorem is derived using the three specified inputs from its proof. -/
theorem corollary_1_2_of_deformation (hk : 0 < k) (hkn : k < n)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (fun x => φ x.val ^ (-(1 : ℝ) / k)) r)
    (hmin : Approximation.InteriorMinimizers (area n) k (Approximation.root k φ))
    (hcont : Approximation.EntropyContinuity (area n) k (Approximation.root k φ))
    (hflow : ∀ ψ : Ambient n → ℝ, WeakLimit.StrictData (area n) k ψ →
      Nonempty (GlobalFlow E k ψ))
    (hest : WeakLimit.UniformEstimates (area n) n k φ)
    (hdef : GuanMa.Deformation k φ) (hmp : GuanMa.StrongMinimum n k)
    (hN : GuanMa.NewtonData n) :
    ∃ (B : WeakLimit.Support (Ambient n) n) (K : Set (Ambient n)),
      IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧ Support.IsSupport K (fun u => B.s u.val) ∧
      B.Strict ∧ Prescribed k (fun u => B.s u.val) (fun u => φ u.val) := by
  exact corollary_1_2_of_estimates hk hkn hc hp hm hweak hmin hcont hflow hest
    (GuanMa.full_rank hk hp hweak hdef hmp (GuanMa.minkowski_of_newton hN))

end ChristoffelMinkowski.Spherical
