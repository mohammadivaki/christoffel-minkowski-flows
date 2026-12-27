module

public import ChristoffelMinkowski.FrozenHolder
public import Mathlib.Data.Set.Finite.List

/-!
# One step of the spatial Schauder argument

The size of the smaller cylinder and the ellipticity constants are
common to the family of solutions. Time differentiation of the
equation is unnecessary.
-/

@[expose] public section
noncomputable section

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal BoundedContinuousFunction
open PaperLib.Analysis.PDE.EvansKrylov

namespace ChristoffelMinkowski.SpatialSchauder

variable {n : ℕ}

variable {Ω K : Set (Jets n)} {k j : ℕ} {u : Scalar n} {z : Space n × ℝ} {c : ℝ}
    {G : Jets n → ℝ} {R : Expression n}
variable {β D C C' τ l₀ L₀ s a T : ℝ} {μ : ℝ → ℝ} {S : Region n} {U W W' : Set (Space n)}

structure Setting (U : Set (Space n)) (K : Set (Jets n)) (G : Jets n → ℝ)
    (β l₀ L₀ : ℝ) : Prop where
  domain : IsOpen U
  compact : IsCompact K
  smooth : ∃ Ω, IsOpen Ω ∧ K ⊆ Ω ∧ ContDiffOn ℝ ∞ G Ω
  exponent : β ∈ Ioo (0:ℝ) 1
  lower : 0 < l₀
  upper : l₀ ≤ L₀
  elliptic : ∀ q ∈ K, IsUniformlyParabolicMatrix l₀ L₀ (lin G q)

structure Solves (U : Set (Space n)) (K : Set (Jets n)) (G : Jets n → ℝ)
    (s T : ℝ) (u : Scalar n) (μ : ℝ → ℝ) : Prop where
  smooth : ∀ z ∈ U ×ˢ Ioc s T, ContDiffAt ℝ ∞ (uncurry u) z
  range : ∀ z ∈ U ×ˢ Ioc s T, variableJet μ u z ∈ K
  equation : ∀ z ∈ U ×ˢ Ioc s T, deriv (u z.1) z.2 = G (variableJet μ u z)

theorem Setting.step (H : Setting U K G β l₀ L₀)
    (hw : IsOpen W) (hc : IsCompact (closure W)) (hi : closure W ⊆ U)
    (hw' : closure W' ⊆ W) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (D : ℝ) (hC : 0 ≤ C) (l : List (Fin n)) (hl : l ≠ []) :
    ∃ B ≥ 0, ∀ {s T a u μ}, s < a → a + τ < T → Solves U K G s T u μ →
      JetControl K β D (closure W ×ˢ Icc a T) u μ →
      Bounds (l.length+1) β C (closure W ×ˢ Icc a T) u →
      ∀ i j, HasParHolder β B (closure W' ×ˢ Icc (a+τ) T) (partials (i::j::l) u) := by
  obtain ⟨O,ho,hK,hg⟩ := H.smooth
  obtain ⟨R,hr,he⟩ := differentiate H.domain ho hg hl
  obtain ⟨B,hB,hb⟩ := hr.bound ho H.compact hK β D hC
  obtain ⟨A,hA,hf⟩ := lin_bound ho H.compact hK hg β D
  obtain ⟨M,hM,hm⟩ := linear_step hw hc hi hw' H.lower H.upper H.exponent.1 H.exponent.2
    hτ.1 hτ.2 hC hA hB
  refine ⟨M,hM,?_⟩
  intro s T a u μ hs ht hu hj hd
  have hp := hm s T a u (fun z => lin G (variableJet μ u z)) (fun z => R (μ z.2) u z)
    (spatial l) hs ht hu.smooth (fun z hz => H.elliptic _ (hj.range _ hz)) (hf hj) (hb hj hd)
  have he' (z) (hz : z ∈ U ×ˢ Ioc s T) :
      dt l u z = leading G l (μ z.2) u z + R (μ z.2) u z :=
    he u (μ z.2) z.2 (fun x hx => hu.smooth _ ⟨hx,hz.2⟩)
      (fun x hx => hK (hu.range (x,z.2) ⟨hx,hz.2⟩))
      (fun x hx => hu.equation (x,z.2) ⟨hx,hz.2⟩) _ hz.1
  exact (hp he' (hd l (Nat.le_succ _)) (fun i => hd (i::l) le_rfl)).2


theorem Setting.next_order (H : Setting U K G β l₀ L₀)
    (hw : IsOpen W) (hc : IsCompact (closure W)) (hi : closure W ⊆ U)
    (hw' : closure W' ⊆ W) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (D : ℝ) (hC : 0 ≤ C) (hk : 2 ≤ k) :
    ∃ B ≥ 0, ∀ {s T a u μ}, s < a → a + τ < T → Solves U K G s T u μ →
      JetControl K β D (closure W ×ˢ Icc a T) u μ →
      Bounds k β C (closure W ×ˢ Icc a T) u →
      Bounds (k+1) β B (closure W' ×ˢ Icc (a+τ) T) u := by
  classical
  let L := {l : List (Fin n) | l.length = k-1}
  have hL : L.Finite := List.finite_length_eq _ _
  let : Fintype L := hL.fintype
  have hn (l : L) : l.val ≠ [] := List.length_pos_iff_ne_nil.mp
    (by rw [show l.val.length = k-1 from l.prop]; omega)
  choose B hB hb using fun l : L => H.step hw hc hi hw' hτ D hC l.val (hn l)
  have hc' : C ≤ C + ∑ l, B l := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hB l)
  refine ⟨_,hC.trans hc',?_⟩
  intro s T a u μ hs ht hu hj hd m hm
  by_cases h : m.length ≤ k
  · have hs' : closure W' ×ˢ Icc (a+τ) T ⊆ closure W ×ˢ Icc a T :=
      prod_mono (hw'.trans subset_closure) (Icc_subset_Icc_left (le_add_of_nonneg_right hτ.1.le))
    exact hd.mono hs' hc' m h
  match m with
  | [] => simp at h
  | [_] => simp at h; omega
  | i::j::l =>
    simp only [List.length_cons] at h hm
    let l' : L := ⟨l,by change l.length = k-1; omega⟩
    have hl : l'.val.length+1 = k := by change l.length+1 = k; omega
    have hb' : B l' ≤ C + ∑ l, B l :=
      (Finset.single_le_sum (fun l _ => hB l) (Finset.mem_univ _)).trans
        (le_add_of_nonneg_left hC)
    exact (hb l' hs ht hu hj (by rwa [hl]) i j).mono_const hb'

end ChristoffelMinkowski.SpatialSchauder
