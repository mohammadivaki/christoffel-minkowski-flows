module

public import ChristoffelMinkowski.StabilityFamily
public import ChristoffelMinkowski.StabilityTime

/-!
# Decay on the compact family in Section 6

The limiting support is centered as in (6.6). Its density is γφ.
The integral of sφ is unchanged by translation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Stability

open NewtonInequality

variable {n k : ℕ} {B D : WeakLimit.Support (Ambient n) n} {u : Directions n}
    {c R a b p q x y g h : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ}

theorem flow_estimate (F : CompactFlow E k φ)
    (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (htr : Continuous fun z : F.K × Directions n => P 1 (F.B z.1) z.2)
    (hl : ∃ L : ℝ, 0 < L ∧ ∀ t > 0, ∀ r > 0,
      |rate (area n) k (F.P (F.z t)) (fun u => φ u.val) -
        rate (area n) k (F.P (F.z r)) (fun u => φ u.val)| ≤ L * |t-r|) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      sq (speed (area n) k (F.P (F.z t)) (fun u => φ u.val)) ≤ A * Real.exp (-c*t) := by
  let f := fun u : Directions n => φ u.val
  have hf : Positive f := ⟨Newton.Smooth.cont hd.smooth,hd.positive⟩
  have := directions_nonempty n
  have h := F.translated hd.moment hf.cont
  obtain ⟨y,hy,htend,γ,hγ,hratio,hD,_⟩ := F.limit hk hkn hd
  have : CompactSpace F.K := isCompact_iff_compactSpace.mp F.compact
  have : Nonempty F.K := ⟨⟨y,hy⟩⟩
  have hs (z) (hz : z ∈ F.K) : support (F.B z) = ⇑(F.S z) :=
    funext fun u => (F.values z hz u).symm
  have hp (z) (hz : z ∈ F.K) : P k (F.B z) = ⇑(F.P z) :=
    funext fun u => (F.density z hz u).symm
  have hφ : P k (F.B y) = fun u => γ * f u := (hp y hy).trans (funext hD)
  have hc : Continuous fun z : F.K × Directions n => support (F.B z.1) z.2 := by
    simp only [hs _ (Subtype.property _)]
    exact (F.S.continuous.comp (continuous_subtypeVal.comp continuous_fst)).eval continuous_snd
  have hq : Continuous fun z : F.K × Directions n => P k (F.B z.1) z.2 := by
    simp only [hp _ (Subtype.property _)]
    exact (F.continuous.domRestrict.comp continuous_fst).eval continuous_snd
  obtain ⟨C,M,hC,hM,hu⟩ := compare_family hk hkn hf hγ (F.strict y hy) hφ
    (fun z : F.K => F.B z) (fun z => F.strict z z.prop) hc hq htr
  let J := fun z : E => pairing (area n) (F.S z) f
  have hj : Continuous J := continuous_pairing _ F.S.continuous
    (continuous_const (y := (⟨f,hf.cont⟩ : C(Directions n,ℝ))))
  have h₀ : 0 < J y := by
    have hh : Positive (F.S y) :=
      ⟨(F.S y).continuous,fun u => by rw [F.values y hy u]; exact (F.B y).positive u⟩
    exact (hh.mul hf).integral_pos _
  have hv : mixed k (F.B y) (F.B y) = pairing (area n) (F.S (F.x 0)) (F.P (F.x 0)) := by
    rw [mixed,hφ,pairing_scale,hs y hy]
    exact (eq_div_iff h₀.ne').mp hratio
  let e := fun t => J (F.z t) - J y
  let d := fun t => rate (area n) k (F.P (F.z t)) f
  have hder (t) (ht : 0 < t) : HasDerivAt e (d t) t :=
    (h.energy_deriv hf ht).sub_const _
  have hn (t) (ht : 0 < t) : 0 ≤ e t := by
    apply sub_nonneg.mpr
    refine le_of_tendsto ((hj.tendsto y).comp htend) ?_
    filter_upwards [eventually_ge_atTop t] with r hr
    exact h.energy_antitone hk hf ht.le (ht.le.trans hr) hr
  have hu' (t) (ht : 0 < t) :
      e t ≤ C * -d t ∧ sq (speed (area n) k (F.P (F.z t)) f) ≤ M * -d t := by
    have hz := F.mem t ht.le
    have hm : mixed k (F.B (F.z t)) (F.B (F.z t)) = mixed k (F.B y) (F.B y) := by
      rw [hv,mixed,hs _ hz,hp _ hz]
      exact h.mixed_constant hk hf ht.le
    have hh := hu ⟨_,hz⟩ hm
    dsimp only at hh
    rw [hs _ hz,hs _ hy,hp _ hz] at hh
    exact hh
  obtain ⟨L,hL,hLip⟩ := hl
  exact exp_speed hC hM hL hder hn (fun t ht => (hu' t ht).1)
    (fun t ht => (hu' t ht).2) hLip

end ChristoffelMinkowski.Spherical.Stability
