module

public import ChristoffelMinkowski.SchauderSpatialStep

/-!
# Interior estimates of all spatial orders

At each step we reserve half the remaining time and work on a
slightly smaller spatial domain. No constant depends on the
starting time.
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

theorem Setting.all_orders (H : Setting U K G β l₀ L₀)
    (D : ℝ) (hC : 0 ≤ C) (k : ℕ) {A : Set (Space n)}
    (hA : IsCompact A) (hi : A ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ B ≥ 0, ∀ {s T u μ}, s + ε ≤ T → Solves U K G s T u μ →
      JetControl K β D (U ×ˢ Ioc s T) u μ →
      Bounds 2 β C (U ×ˢ Ioc s T) u →
      Bounds (k+2) β B (A ×ˢ Icc (s+ε) T) u := by
  induction k generalizing A ε with
  | zero =>
    exact ⟨C,hC,fun {_ _ _ _} _ _ _ hd =>
      hd.mono (prod_mono hi (fun _ ht => ⟨(lt_add_of_pos_right _ hε).trans_le ht.1,ht.2⟩)) le_rfl⟩
  | succ k ih =>
    obtain ⟨W,hw,ha,hw',hc⟩ := exists_open_between_and_isCompact_closure hA H.domain hi
    obtain ⟨W',_,ha',hw'',_⟩ := exists_open_between_and_isCompact_closure hA hw ha
    obtain ⟨C',hC',h⟩ := ih hc hw' (half_pos hε)
    let τ := min (ε/4) 1
    have hτ : τ ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by positivity) zero_lt_one,min_le_right _ _⟩
    obtain ⟨B,hB,hb⟩ := H.next_order hw hc hw' hw'' hτ D hC' (by omega : 2 ≤ k+2)
    refine ⟨B,hB,?_⟩
    intro s T u μ ht hu hj hd
    have ht' : s+ε/2+τ < s+ε := by linarith [show τ ≤ ε/4 from min_le_left _ _]
    have hs : s < s+ε/2 := by linarith
    have hj' := hj.mono (prod_mono hw' (show Icc (s+ε/2) T ⊆ Ioc s T from
      fun _ h => ⟨hs.trans_le h.1,h.2⟩))
    exact (hb hs (ht'.trans_le ht) hu hj' (h (by linarith) hu hj hd)).mono
      (prod_mono (ha'.trans subset_closure) (Icc_subset_Icc_left ht'.le)) le_rfl

end ChristoffelMinkowski.SpatialSchauder
