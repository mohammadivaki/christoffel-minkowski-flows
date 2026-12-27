module

public import ChristoffelMinkowski.ZhangKernelMixed
public import ChristoffelMinkowski.ZhangKernelPointwise
import Mathlib.Tactic.Linarith

/-!
# The even kernel in the openness argument of Zhang

Let $p=p_k(f)$ and $q=p_k(f+tg)$, where $D p_k(f)[g]=0$. Choose a small
nonzero $t$ with $t\int g p\ge 0$. Concavity yields $q\le p$.
Write $V=\int f p$, $I=\int f q$ and $W=\int (f+tg)q$.
The support estimate $4ktg\le f$ implies
$4k(I-W)\le V-I$. On the other hand, $W^k V\le I^{k+1}$ by (1.5).
Bernoulli's inequality and $2I\ge V$ force equality $I=V$.
Thus $q=p$, and uniqueness up to translation together with evenness
implies $g=0$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise Pointwise ENNReal

namespace ChristoffelMinkowski.Zhang

open Spherical Introduction ConvexBody TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}

namespace Kernel

private theorem equality {I V W : ℝ} (hI : 0 < I) (hV : 0 < V) (hW : 0 < W)
    (hi : I ≤ V) (hv : V ≤ 2 * I)
    (hw : (4 * (k : ℝ) + 1) * I ≤ 4 * (k : ℝ) * W + V)
    (hm : W ^ k * V ≤ I ^ (k+1)) : I = V := by
  have hb : (1 + (k : ℝ) * (W / I - 1)) * V ≤ I := by
    have hc := one_add_mul_le_pow (show -2 ≤ W / I - 1 by linarith [div_pos hW hI]) k
    rw [add_sub_cancel] at hc
    refine le_trans (mul_le_mul_of_nonneg_right hc hV.le) ?_
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hI k), mul_comm I, ← pow_succ]
    exact hm
  have ha : (I + (k : ℝ) * (W-I)) * V ≤ I * I := by
    apply (div_le_iff₀ hI).mp
    convert hb using 1
    field_simp
  by_contra he
  have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne hi he))
    (show 0 < 4 * I - V by linarith)
  linarith only [ha, mul_le_mul_of_nonneg_right hw hV.le, hpos]

private theorem integral_bound (hf : Regular f) (hg : Regular g)
    {t : ℝ} (ht : 0 ≤ t * moment k f g)
    (hsmall : ∀ u : Directions n, 4 * (k : ℝ) * t * g u.val ≤ f u.val)
    (hle : ∀ u, P k (f + t • g) u ≤ P k f u) :
    (4 * (k : ℝ) + 1) * moment k (f + t • g) f ≤
      4 * (k : ℝ) * moment k (f + t • g) (f + t • g) + moment k f f := by
  let c := 4 * (k : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have ha := hf.add (hg.smul t)
  have hu : (c+1) * moment k (f + t • g) f + c * t * moment k f g ≤
      c * moment k (f + t • g) (f + t • g) + moment k f f := by
    unfold moment
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((moment_integrable k ha hf).const_mul _) ((moment_integrable k hf hg).const_mul _),
      ← integral_add ((moment_integrable k ha ha).const_mul _) (moment_integrable k hf hf)]
    refine integral_mono
      (((moment_integrable k ha hf).const_mul _).add ((moment_integrable k hf hg).const_mul _))
      (((moment_integrable k ha ha).const_mul _).add (moment_integrable k hf hf)) (fun u => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
    linarith only [mul_le_mul_of_nonneg_right (hsmall u) (sub_nonneg.mpr (hle u))]
  exact le_trans (le_add_of_nonneg_right (by rw [mul_assoc]; exact mul_nonneg hc ht)) hu

private theorem eq_of_perturbation (hk : 0 < k) (hkn : k ≤ n) (hf : Regular f)
    (hp : Positive f) (hg : Regular g) (he : ∀ u, D k f g u = 0)
    {t : ℝ} (ht : 0 ≤ t * moment k f g) (htp : Positive (f + t • g))
    (hsmall : ∀ u : Directions n, 4 * (k : ℝ) * t * g u.val ≤ f u.val ∧
      P k f u ≤ 2 * P k (f + t • g) u) : f + t • g = f := by
  have ha := hf.add (hg.smul t)
  have hle := P_le hk hkn hf hp hg he htp
  have hmono (u : Directions n) : f u.val * P k (f + t • g) u ≤ f u.val * P k f u :=
    mul_le_mul_of_nonneg_left (hle u) (hp.value u).le
  have hi := moment_integrable k ha hf
  have hv := moment_integrable k hf hf
  have hbound : moment k f f ≤ 2 * moment k (f + t • g) f := by
    unfold moment
    rw [← integral_const_mul]
    refine integral_mono hv (hi.const_mul 2) fun u => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hsmall u).2 (hp.value u).le
  have heq : moment k (f + t • g) f = moment k f f :=
    equality (moment_pos hk hkn ha htp hf hp) (moment_pos hk hkn hf hp hf hp)
      (moment_pos hk hkn ha htp ha htp) (integral_mono hi hv hmono) hbound
      (integral_bound hf hg ht (fun u => (hsmall u).1) hle) (minkowski hk hkn ha htp hf hp)
  have hae := (integral_eq_iff_of_ae_le hi hv (ae_of_all _ hmono)).mp heq
  have hfun := ((hf.cont_value.mul (ha.cont_P k)).ae_eq_iff_eq _
    (hf.cont_value.mul (hf.cont_P k))).mp hae
  apply eq_of_P_eq hk hkn ha htp hf hp
  exact funext fun u => mul_left_cancel₀ (hp.value u).ne' (congrFun hfun u)

end Kernel

open Kernel

/-- The linearization of $p_k$ at a positive admissible support has trivial
kernel on even $C^2$ functions. -/
theorem kernel (hk : 0 < k) (hkn : k ≤ n) (hf : Regular f) (hp : Positive f)
    (hg : Regular g) (he : ∀ u, D k f g u = 0) : g = 0 := by
  have ha := perturbation hk hkn hf hp hg
  have hex : ∃ t : ℝ, t ≠ 0 ∧ f + t • g = f := by
    rcases le_total 0 (moment k f g) with h | h
    · have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, hp', hs⟩ := (hpos.and (ha.filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨t, ht.ne', eq_of_perturbation hk hkn hf hp hg he (mul_nonneg ht.le h) hp' hs⟩
    · have hneg : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
      obtain ⟨t, ht, hp', hs⟩ := (hneg.and (ha.filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨t, ht.ne, eq_of_perturbation hk hkn hf hp hg he
        (mul_nonneg_of_nonpos_of_nonpos ht.le h) hp' hs⟩
  obtain ⟨t, ht, h⟩ := hex
  have h₀ : t • g = 0 := add_left_cancel (show f + t • g = f + 0 by rw [h, add_zero])
  exact (smul_eq_zero.mp h₀).resolve_left ht

end ChristoffelMinkowski.Zhang
