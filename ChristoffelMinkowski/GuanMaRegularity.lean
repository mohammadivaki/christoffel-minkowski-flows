module

public import ChristoffelMinkowski.GuanMaAmbient
import Mathlib.Tactic.Linarith

/-!
# Elliptic regularity in Section 7

We isolate the interior Evans–Krylov and Schauder estimates on round caps.
The first bounds the Hölder seminorm of the second derivatives. The second
increases the order by one. Their inputs are local estimates on the data,
a bound through order two on the solution, concavity and ellipticity.

From these two inputs we prove the finite order bounds in Guan and Ma,
Theorem 3.3, for the strictly convex solutions used in Corollary 1.2.
-/

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Newton Continuation

variable {n k ℓ : ℕ} {δ M R a b L α C : ℝ} {s φ ψ : Ambient n → ℝ}
    {B : WeakLimit.Support (Ambient n) n}

/-- A Hölder bound on the derivative of order m, using chordal distance. -/
def Seminorm (s : Ambient n → ℝ) (m : ℕ) (α C : ℝ) (U : Set (Directions n)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, dist (iteratedFDeriv ℝ m s u.val) (iteratedFDeriv ℝ m s v.val) ≤
    C * dist u v ^ α

def Derivatives (s : Ambient n → ℝ) (m : ℕ) (C : ℝ) (U : Set (Directions n)) : Prop :=
  ∀ i ≤ m, ∀ u ∈ U, ‖iteratedFDeriv ℝ i s u.val‖ ≤ C

/-- At each point of the cap the eigenvalues are principal radii,
and the linearization gives an upper supporting plane for G. -/
structure Patch (k ℓ : ℕ) (δ M R a b L : ℝ) (s ψ : Ambient n → ℝ)
    (U : Set (Directions n)) : Prop where
  smooth : ∀ u ∈ U, ContDiffAt ℝ ∞ s u.val ∧ ContDiffAt ℝ ∞ ψ u.val
  rays : ∀ u ∈ U, ∀ r : ℝ, 0 < r → s (r • u.val) = s u.val ∧ ψ (r • u.val) = ψ u.val
  lower : ∀ u ∈ U, δ ≤ ψ u.val
  data : Derivatives ψ ℓ M U
  lip : Seminorm ψ ℓ 1 M U
  low : Derivatives s 2 L U
  equation : ∀ u ∈ U, ∃ r : Fin n → ℝ, ∃ e : OrthonormalBasis (Fin n) ℝ (Tangent u),
    (∀ v : Tangent u, form s u.val v.val v.val = ∑ i, r i * ⟪e i,v⟫^2) ∧
    (∀ i, r i ∈ Ioc 0 R) ∧ pk k r = ψ u.val ∧
    (∀ i, fderiv ℝ (normalizedRoot n k ∘ pk k) r (Pi.single i 1) ∈ Icc a b) ∧
    (∀ y : Fin n → ℝ, (∀ i, 0 < y i) → ∀ A ∈ doublyStochastic ℝ (Fin n),
      normalizedRoot n k (pk k y) ≤ fderiv ℝ (normalizedRoot n k ∘ pk k) r (A *ᵥ y))

/-- The two interior regularity inputs. The bounds hold uniformly in the
center of the cap by rotational invariance. No positive lower bound on
an individual principal radius or on the support is imposed. -/
structure Interior (n k : ℕ) : Prop where
  evansKrylov : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ δ M R a b L : ℝ,
    0 < δ → 0 < M → 0 < R → 0 < a → 0 < L →
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ u : Directions n, ∀ s ψ : Ambient n → ℝ,
      Patch k ℓ δ M R a b L s ψ (ball u 1) → Seminorm s 2 α C (ball u (1/2))
  schauder : ∀ ℓ m : ℕ, 2 ≤ m → m ≤ ℓ → ∀ δ M R a b L α C : ℝ,
    0 < δ → 0 < M → 0 < R → 0 < a → 0 < L → α ∈ Ioo (0 : ℝ) 1 → 0 < C →
    ∃ D > 0, ∀ u : Directions n, ∀ s ψ : Ambient n → ℝ,
      Patch k ℓ δ M R a b L s ψ (ball u 1) →
      Derivatives s m C (ball u 1) → Seminorm s m α C (ball u 1) →
      Derivatives s (m+1) D (ball u (1/2)) ∧ Seminorm s (m+1) α D (ball u (1/2))

private theorem fixed_ray (u : Directions n) {r : ℝ} (hr : 0 < r) : unit (r • u.val) = u.val := by
  simp [unit, norm_smul, abs_of_pos hr, smul_smul, hr.ne']

theorem solution_patch (hk : 0 < k) (hkn : k ≤ n) (hR : 0 < R) (hd : DataBound ℓ δ M ψ)
    (hs : B.Strict) (he : B.Solves k ψ) (hc : Control k R a b (radial B))
    (U : Set (Directions n)) :
    Patch k ℓ δ M R a b (4*(n*R + 2*R) + 8*R) (B.s ∘ unit) (ψ ∘ unit) U := by
  refine ⟨?_,?_,?_,fun i hi u _ => hd.jets i hi u,?_,fun i hi u _ => hc.low_jets hR hs i hi u,?_⟩
  · intro u _
    have h : ContDiffAt ℝ ∞ ψ (unit u.val) := by rw [unit_dir]; exact hd.smooth u
    exact ⟨(radial B).smooth u,h.comp _ (unit_smooth (norm_ne_zero_iff.mp (by simp)))⟩
  · intro u _ r hr
    simp [fixed_ray u hr]
  · intro u _
    rw [Function.comp_apply,unit_dir]
    exact hd.lower u
  · intro u _ v _
    rw [Real.rpow_one]
    exact hd.lip u v
  · intro u _
    refine ⟨B.radii u,basis (radial B) u,quadratic (radial B) u,
      fun i => ⟨hs u i,hc.radius u i⟩,?_,hc.elliptic u,?_⟩
    · rw [Function.comp_apply,unit_dir,he u]
    intro y hy A hA
    rw [(linear_derivative hk hkn (pk_pos hkn (hs u))).fderiv]
    exact linear_supporting hk hkn (hs u) hy hA

private theorem combine {m : ℕ} (hα : α ∈ Ioo (0 : ℝ) 1) (hL : 0 < L) (hC : 0 < C)
    (hl : Derivatives s m L univ)
    (hc : ∀ u : Directions n, Seminorm s m α C (ball u (1/2))) :
    Derivatives s m (L+C+4*L) univ ∧ Seminorm s m α (L+C+4*L) univ := by
  refine ⟨fun i hi u hu => (hl i hi u hu).trans (by linarith),?_⟩
  intro u _ v _
  rcases lt_or_ge (dist v u) (1/2 : ℝ) with h | h
  · exact (hc u _ (mem_ball_self (by norm_num)) _ h).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  have hd : (1/2 : ℝ) ≤ dist u v ^ α := by
    rw [dist_comm]
    exact (Real.self_le_rpow_of_le_one (by norm_num) (by norm_num)
      hα.2.le).trans (Real.rpow_le_rpow (by norm_num) h hα.1.le)
  exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hl _ le_rfl _ trivial)
    (hl _ le_rfl _ trivial)).trans (by nlinarith))

private theorem restrict {m : ℕ} {U : Set (Directions n)}
    (h : Derivatives s m C univ ∧ Seminorm s m α C univ) :
    Derivatives s m C U ∧ Seminorm s m α C U :=
  ⟨fun i hi u _ => h.1 i hi u trivial,fun u _ v _ => h.2 u trivial v trivial⟩

/-- The Hölder estimate on a half-cap controls nearby pairs. For pairs
farther apart we use the bound for the derivative itself. This allows
each Schauder step to start on a full cap. -/
theorem Interior.uniform (h : Interior n k) (hl : 1 ≤ ℓ)
    (hδ : 0 < δ) (hM : 0 < M) (hR : 0 < R) (ha : 0 < a) (hL : 0 < L) (b : ℝ) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∀ m : ℕ, 2 ≤ m → m ≤ ℓ+1 → ∃ C > 0,
    ∀ s ψ : Ambient n → ℝ, (∀ u : Directions n, Patch k ℓ δ M R a b L s ψ (ball u 1)) →
      Derivatives s m C univ ∧ Seminorm s m α C univ := by
  obtain ⟨α,hα,H,hH,hh⟩ := h.evansKrylov ℓ hl δ M R a b L hδ hM hR ha hL
  refine ⟨α,hα,?_⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    refine ⟨L+H+4*L,by positivity,fun s ψ hp => combine hα hL hH ?_ (fun u => hh u s ψ (hp u))⟩
    exact fun i hi u _ => (hp u).low i hi u (mem_ball_self one_pos)
  | succ m hm ih =>
    intro hm'
    obtain ⟨C,hC,hc⟩ := ih (by omega)
    obtain ⟨D,hD,hd⟩ := h.schauder ℓ m hm (by omega) δ M R a b L α C hδ hM hR ha hL hα hC
    refine ⟨D+D+4*D, by positivity, fun s ψ hp => ?_⟩
    have hu (u : Directions n) :=
      hd u s ψ (hp u) (restrict (U := ball u 1) (hc s ψ hp)).1
        (restrict (U := ball u 1) (hc s ψ hp)).2
    exact combine hα hD hD (fun i hi u _ =>
      (hu u).1 i hi u (mem_ball_self (by norm_num))) (fun u => (hu u).2)

/-- The integer part of (3.8) follows from the interior estimates. The
constants in the second order estimate already control translations of
supports that are positive on the sphere. -/
theorem Interior.estimate (h : Interior n k) (hk : 0 < k) (hkn : k ≤ n) : Estimate n k := by
  intro ℓ hl δ M hδ hM
  obtain ⟨R,a,b,hR,ha,hc⟩ := second_order hk hkn hl hδ hM
  let L := 4*(n*R + 2*R) + 8*R
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨α,_,hu⟩ := h.uniform hl hδ hM hR ha hL b
  obtain ⟨C,_,hb⟩ := hu (ℓ+1) (by omega) le_rfl
  refine ⟨C,fun ψ hd B hs _ _ he i hi u => ?_⟩
  have hp := solution_patch hk hkn hR hd hs he (hc ψ hd (radial B) hs he)
  exact (hb _ _ (fun v => hp (ball v 1))).1 i hi u trivial

/-- The compactness input of Section 7 after proving normalization,
second order estimates, uniform ellipticity and the passage to all
orders on one common neighborhood. -/
theorem Interior.precompact (h : Interior n k) (hk : 0 < k) (hkn : k ≤ n)
    (hc : Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val) :
    WeakLimit.Precompact (area n) n k φ :=
  (h.estimate hk hkn).precompact hk hc hp

end ChristoffelMinkowski.GuanMa
