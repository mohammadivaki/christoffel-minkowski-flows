module

public import ChristoffelMinkowski.Propagation
public import ChristoffelMinkowski.SphericalMoment

/-!
# The weak Harnack inequality on the sphere

Cover a thin shell by finitely many balls of the same radius with
centers on the sphere. The Harnack chain joins each of the centers
to the prescribed direction at the later time.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B D t s p C R r : ℝ}
    {x y : E m}
open Spherical Continuation Continuation.Radial

variable {n : ℕ} {a b d T : ℝ} {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ}

theorem cover_integral {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (J : Finset ι) (S : ι → Set X) (A : Set X) (f : X → ℝ)
    (hA : MeasurableSet A) (hi : IntegrableOn f A μ)
    (hc : ∀ x ∈ A, ∃ i ∈ J, x ∈ S i)
    (hs : ∀ i, MeasurableSet (S i)) (hf : ∀ i, IntegrableOn f (S i) μ)
    (hn : ∀ i, ∀ x ∈ S i, 0 ≤ f x) {K : ℝ} (hb : ∀ i, (∫ x in S i, f x ∂μ) ≤ K) :
    (∫ x in A, f x ∂μ) ≤ J.card * K := by
  classical
  let g (i : ι) := (S i).indicator f
  have hg (i : ι) (_ : i ∈ J) : Integrable (g i) μ := (hf i).integrable_indicator (hs i)
  have hn' (i : ι) (x) : 0 ≤ g i x := by
    by_cases h : x ∈ S i
    · simpa only [g,indicator_of_mem h] using hn i x h
    · simp [g,h]
  rw [← integral_indicator hA]
  calc
    _ ≤ ∫ x, ∑ i ∈ J, g i x ∂μ := by
      apply integral_mono (hi.integrable_indicator hA) (integrable_finsetSum _ hg)
      intro x
      by_cases h : x ∈ A
      · obtain ⟨i,hi,hx⟩ := hc x h
        rw [indicator_of_mem h,← indicator_of_mem hx f]
        exact Finset.single_le_sum (f := fun i => g i x) (fun i _ => hn' i x) hi
      · rw [indicator_of_notMem h]
        exact Finset.sum_nonneg fun i _ => hn' i x
    _ = ∑ i ∈ J, ∫ x, g i x ∂μ := integral_finsetSum _ hg
    _ ≤ ∑ _ ∈ J, K := Finset.sum_le_sum fun i _ => by
      simpa only [g,integral_indicator (hs i)] using hb i
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem cover_shell (n : ℕ) (hr : 0 < r) :
    ∃ J : Finset (Directions n), ∀ x ∈ shell n 1 (1+r/32), ∃ i ∈ J, x ∈ ball i.val (r/8) := by
  let B (i : Directions n) := ball i.val (r/16)
  have hc : sphere (0 : Ambient n) 1 ⊆ ⋃ i, B i :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (by positivity)⟩
  obtain ⟨J,hJ⟩ := (isCompact_sphere _ _).elim_finite_subcover B (fun _ => isOpen_ball) hc
  refine ⟨J,fun x hx => ?_⟩
  let z := directionOf x
  have h : dist x z.val < r/32 := by
    have he : x - z.val = (‖x‖ - 1) • z.val := by rw [sub_smul,one_smul,norm_smul_directionOf]
    rw [dist_eq_norm,he,norm_smul,norm_eq_of_mem_sphere,mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hJ z.prop)
  exact ⟨i,hi,mem_ball.mpr (by linarith [dist_triangle x z.val i.val,mem_ball.mp hu])⟩

theorem Angular.sum_le (h : Angular s T w V) (hp : 0 < p) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : s + length (n+1) L r ≤ T) (J : Finset (Directions n))
    (hJ : ∀ x ∈ shell n 1 (1+r/32), ∃ i ∈ J, x ∈ ball i.val (r/8))
    {K : ℝ} (hb : ∀ i : Directions n, moment (cell L i.val s r) p w ≤ K) :
    shellFactor n 1 (1+r/32) * sphereMoment s (s+length (n+1) L r) p V ≤ J.card * K := by
  let S (i : Directions n) := cell L i.val s r
  let A := shell n 1 (1+r/32) ×ˢ Ico s (s+length (n+1) L r)
  have hc : ∀ q ∈ A, ∃ i ∈ J, q ∈ S i := by
    intro q hq
    obtain ⟨i,hi,hx⟩ := hJ q.1 hq.1
    exact ⟨i,hi,hx,hq.2⟩
  have hs (i : Directions n) : S i ⊆ shell n (1/2) 2 ×ˢ Ico s (s+length (n+1) L r) := by
    intro q hq
    have hh := abs_norm_sub_norm_le q.1 i.val
    rw [norm_eq_of_mem_sphere,← dist_eq_norm] at hh
    have hh' := abs_lt.mp (hh.trans_lt (mem_ball.mp hq.1))
    exact ⟨⟨by linarith [hh'.1],by linarith [hh'.2]⟩,hq.2⟩
  rw [← h.moment_eq hp zero_lt_one (by linarith) ht]
  apply cover_integral J S A _ ((measurable_shell _ _ _).prod measurableSet_Ico)
    (h.integrable hp zero_lt_one ht) hc (fun _ => measurableSet_ball.prod measurableSet_Ico)
    (fun i => (h.integrable hp (by norm_num : (0:ℝ) < 1 / 2) ht).mono_set (hs i)) _ hb
  intro i q hq
  have ht' : q.2 ∈ Icc s T := ⟨hq.2.1,hq.2.2.le.trans ht⟩
  rw [h.value _ ht' _ (shell_ne (by norm_num) (hs i hq).1)]
  exact Real.rpow_nonneg (h.nonneg _ ht' _) _


theorem span_lower (N : ℕ) (hd : 0 < d) : 8*d ≤ span N d := by
  unfold span
  exact mul_le_mul_of_nonneg_right (by simp) hd.le

theorem Harnack.angular (hn : 0 < n) (H : Harnack (n+1) l L B p C R) (hL : 0 < L)
    (hr : 0 < r) (hr' : r ≤ 1) (hrR : r ≤ R)
    (hρ : 10 * √((n+1 : ℕ) : ℝ) * r ≤ 1/8)
    {N : ℕ} (hN : 0 < N) (hNr : 16 / (N:ℝ) ≤ r) (hd : d = length (n+1) L r) :
    ∃ D > 0, ∀ {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ} {s t : ℝ},
      Angular s (s+span N d) w V →
      Super (tube n ×ˢ Icc s (s+span N d)) l L B 0 w →
      t ∈ Icc (s+span N d-4*d) (s+span N d) →
      ∀ y, sphereMoment s (s+d) p V ^ (1 / p) ≤ D * V t y := by
  subst d
  let d := length (n+1) L r
  let A := advances (n+1) L r C p (N+N) * cost (n+1) L r C p
  have hm := Nat.succ_pos n
  have hd : 0 < d := length_pos hm hL hr
  have hA : 0 < A := mul_pos (advances_pos hm hL hr H.constant _ _) (cost_pos hm hL hr H.constant _)
  have he := span_lower N hd
  obtain ⟨J,hJ⟩ := cover_shell n hr
  let F := shellFactor n 1 (1+r/32)
  have hF : 0 < F := shellFactor_pos _ zero_lt_one (by linarith)
  let K := ((J.card:ℝ)+1) * A / F
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K ^ (1 / p),by positivity,?_⟩
  intro w V s t hw h ht y
  have ht' : t ∈ Icc s (s+span N d) := ⟨by linarith [ht.1],ht.2⟩
  have hV := hw.nonneg _ ht' y
  have hb (i : Directions n) : moment (cell L i.val s r) p w ≤ A * (V t y)^p := by
    rw [← hw.on_sphere ht' y]
    exact H.sphere hn hL hr hrR hρ hN hNr s h ht i y
  have hs : s+d ≤ s+span N d := by linarith
  have hp := H.exponent.1
  have hk : sphereMoment s (s+d) p V ≤ K * (V t y)^p := by
    unfold K
    rw [div_mul_eq_mul_div,le_div_iff₀ hF,mul_comm]
    apply (hw.sum_le hp hr hr' hs J hJ hb).trans
    rw [mul_assoc ((J.card:ℝ)+1) A]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hA.le (Real.rpow_nonneg hV _))
  have hv := Real.rpow_le_rpow (hw.moment_nonneg hp hs) hk (by positivity : 0 ≤ 1/p)
  rwa [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hV,
    mul_one_div_cancel hp.ne',Real.rpow_one] at hv

end ChristoffelMinkowski.Parabolic
