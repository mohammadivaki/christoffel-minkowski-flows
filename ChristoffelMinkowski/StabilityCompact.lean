module

public import ChristoffelMinkowski.StabilityPower
public import ChristoffelMinkowski.Main

/-!
# Uniform constants for comparing the translated hypersurfaces

The two families consist of the centered flow and suitable dilations
of the limiting hypersurface. Their densities agree at the limit.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Stability

open NewtonInequality

variable {n k : ℕ} {B D : WeakLimit.Support (Ambient n) n} {u : Directions n}
    {c R a b p q x y g h : ℝ}

variable {X : Type*} [TopologicalSpace X] {f : Directions n → ℝ} {γ : ℝ}

theorem compact_range [CompactSpace X] [Nonempty X] {g : X → ℝ}
    (hg : Continuous g) (hp : ∀ x, 0 < g x) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ x, g x ∈ Icc c R := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuousOn
  exact ⟨g a,g b,hp a,hp b,fun x => ⟨ha (mem_univ x),hb (mem_univ x)⟩⟩

theorem compact_bounds [CompactSpace X] [Nonempty X] (hk : 0 < k) (hkn : k ≤ n)
    (A : X → Body n) (ha : ∀ x, (A x).Strict)
    (hs : Continuous fun z : X × Directions n => support (A z.1) z.2)
    (hp : Continuous fun z : X × Directions n => P k (A z.1) z.2)
    (ht : Continuous fun z : X × Directions n => P 1 (A z.1) z.2) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ x, Bounded k c R (A x) := by
  have := directions_nonempty n
  obtain ⟨a,b,ha',hb,h⟩ := compact_range hs (fun z => (A z.1).positive z.2)
  obtain ⟨c,d,hc,_,g⟩ := compact_range hp (fun z => pk_pos hkn (ha z.1 z.2))
  obtain ⟨e,r,he,_,j⟩ := compact_range ht (fun z => pk_pos (hk.trans_le hkn) (ha z.1 z.2))
  refine ⟨min a c,max b (max d r),lt_min ha' hc,hb.trans_le (le_max_left _ _),
    fun x => ⟨ha x,fun u => ?_,fun u => ?_,fun u => ?_⟩⟩
  · exact ⟨(min_le_left _ _).trans (h (x,u)).1,(h (x,u)).2.trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans (g (x,u)).1,(g (x,u)).2.trans
      ((le_max_left _ _).trans (le_max_right _ _))⟩
  · exact ⟨he.trans_le (j (x,u)).1,(j (x,u)).2.trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem Bounded.enlarge (hB : Bounded k c R B) (ha : a ≤ c) (hb : R ≤ b) :
    Bounded k a b B :=
  ⟨hB.strict, fun u => Icc_subset_Icc ha hb (hB.size u),
    fun u => Icc_subset_Icc ha hb (hB.density u),
    fun u => ⟨(hB.trace u).1,(hB.trace u).2.trans hb⟩⟩

theorem dilation_bounds [CompactSpace X] [Nonempty X] (hk : 0 < k) (hkn : k ≤ n)
    (hD : D.Strict) {s : X → ℝ} (hs : Continuous s) (ha : ∀ x, 0 < s x) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ x, Bounded k c R (dilate D (s x) (ha x)) := by
  refine compact_bounds hk hkn (fun x => dilate D (s x) (ha x))
    (fun x u i => mul_pos (ha x) (hD u i)) ?_ ?_ ?_
  · exact (hs.comp continuous_fst).mul ((support_cont D).comp continuous_snd)
  · simp only [P_dilate]
    exact ((hs.comp continuous_fst).pow k).mul ((P_cont k D).comp continuous_snd)
  · simp only [P_dilate]
    exact ((hs.comp continuous_fst).pow 1).mul ((P_cont 1 D).comp continuous_snd)

theorem multiplier_cont {A : X → Body n} (hk : k ≤ n)
    (hf : Positive f) (ha : ∀ x, (A x).Strict)
    (hp : Continuous fun z : X × Directions n => P k (A z.1) z.2) :
    Continuous (fun x => multiplier (area n) k (P k (A x)) f) := by
  have := directions_nonempty n
  have h (x) : Positive (P k (A x)) :=
    ⟨P_cont _ _,fun u => pk_pos hk (ha x u)⟩
  have hn := continuous_integral_compact (area n)
    (f := fun x u => P k (A x) u ^ (((k:ℝ)-1)/k))
    (hp.rpow_const (fun z => .inl ((h z.1).pos z.2).ne'))
  have hd := continuous_integral_compact (area n)
    (f := fun x u => f u ^ (-(1:ℝ)/k) * P k (A x) u)
    (((hf.power _).cont.comp continuous_snd).mul hp)
  exact hn.div hd (fun x => (((hf.power _).mul (h x)).integral_pos (area n)).ne')

def factor (k : ℕ) (γ m : ℝ) : ℝ :=
  γ ^ (-(1:ℝ)/k) / m

theorem factor_pos (k : ℕ) (hg : 0 < γ) {m : ℝ} (hm : 0 < m) :
    0 < factor k γ m := div_pos (Real.rpow_pos_of_pos hg _) hm

theorem factor_power (hk : 0 < k) (hg : 0 < γ) {m : ℝ} (hm : 0 < m) :
    (factor k γ m ^ k * γ) ^ (-(1:ℝ)/k) = m := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [Real.mul_rpow (pow_pos (factor_pos k hg hm) _).le hg.le,
    ← Real.rpow_natCast_mul (factor_pos k hg hm).le, mul_div_cancel₀ _ h,
    Real.rpow_neg_one, factor]
  have hγ := Real.rpow_pos_of_pos hg (-(1 : ℝ)/k)
  field_simp

end ChristoffelMinkowski.Spherical.Stability
