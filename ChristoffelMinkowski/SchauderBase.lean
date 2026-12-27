module

public import ChristoffelMinkowski.SchauderNorm
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep

/-!
# Interior derivative estimates from the two-jet bound

Each coordinate of a spatial derivative of order at most two is
a coordinate of the jet. The multiplier occupies a separate slot.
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

def projection (l : List (Fin n)) (q : Jets n) : ℝ :=
  match l with
  | [] => q.2.2.1
  | [i] => q.2.2.2.1 i
  | [i,j] => q.2.2.2.2 i j
  | _ => 0

theorem projection_norm (l : List (Fin n)) (q : Jets n) :
    |projection l q| ≤ ‖q‖ := by
  have hh : ‖q.2.2‖ ≤ ‖q‖ := (norm_snd_le _).trans (norm_snd_le _)
  have he := (norm_snd_le q.2.2).trans hh
  match l with
  | [] => exact (Real.norm_eq_abs _).symm.trans_le ((norm_fst_le _).trans hh)
  | [i] =>
    exact (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le _ i).trans ((norm_fst_le _).trans he))
  | [i,j] =>
    exact (Real.norm_eq_abs _).symm.trans_le
      ((Matrix.norm_apply_le_norm q.2.2.2.2).trans ((norm_snd_le _).trans he))
  | _::_::_::_ => simp [projection]

theorem projection_sub (l : List (Fin n)) (q r : Jets n) :
    projection l q - projection l r = projection l (q-r) := by
  match l with
  | [] | [_] | [_,_] => rfl
  | _::_::_::_ => simp [projection]

theorem projection_eq (hu : ContDiffAt ℝ ∞ (uncurry u) z) (l : List (Fin n)) (hl : l.length ≤ 2) :
    partials l u z = projection l (variableJet μ u z) := by
  match l with
  | [] => rfl
  | [i] => exact parDeriv_inl_uncurry_of_diff (hu.differentiableAt (by simp)) i
  | [i,j] => exact parDeriv_inl_inl_uncurry_of_c2 (hu.of_le (by simp)) i j
  | _::_::_::_ => simp at hl

theorem JetControl.base (hK : IsCompact K) (β D : ℝ) :
    ∃ B ≥ 0, ∀ {S u μ}, JetControl K β D S u μ →
      (∀ z ∈ S, ContDiffAt ℝ ∞ (uncurry u) z) → Bounds 2 β B S u := by
  obtain ⟨M,hm⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨max 0 (max M D),le_max_left _ _,?_⟩
  intro S u μ h hu l hl
  constructor
  · intro z hz
    rw [projection_eq (μ := μ) (hu z hz) l hl]
    exact (projection_norm _ _).trans ((hm _ (h.range _ hz)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · intro z hz y hy
    rw [projection_eq (μ := μ) (hu z hz) l hl,projection_eq (μ := μ) (hu y hy) l hl,projection_sub]
    exact (projection_norm _ _).trans ((h.holder _ hz _ hy).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (parabolicDist_nonneg z y) _)))


/-- Interior estimates on the last slice. The starting time and the
length of the interval are allowed to vary. -/
theorem Setting.estimates (H : Setting U K G β l₀ L₀) (D : ℝ)
    {A : Set (Space n)} (hA : IsCompact A) (hi : A ⊆ U) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ B ≥ 0, ∀ {s T u μ}, s + ε ≤ T → Solves U K G s T u μ →
      JetControl K β D (U ×ˢ Ioc s T) u μ → ∀ x ∈ A, ‖iteratedFDeriv ℝ m (fun y => u y T) x‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := JetControl.base H.compact β D
  obtain ⟨B,hB,hb⟩ := H.all_orders D hC m hA hi hε
  refine ⟨(n:ℝ) ^ m * B,by positivity,?_⟩
  intro s T u μ ht hu hj x hx
  have hh := hb ht hu hj (h hj hu.smooth)
  exact hh.norm (z := (x,T)) hB ⟨hx,ht,le_rfl⟩
    (hu.smooth _ ⟨hi hx,(lt_add_of_pos_right _ hε).trans_le ht,le_rfl⟩) (by omega)

end ChristoffelMinkowski.SpatialSchauder
