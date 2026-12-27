module

public import ChristoffelMinkowski.ZhangCompact
public import ChristoffelMinkowski.ZhangStep
public import ChristoffelMinkowski.ZhangTrace

/-!
# Solvability of the linearized prescription problem
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

variable {A R B : ℝ} {F : (Ambient n → ℝ) → Directions n → ℝ}

theorem Local.solve (hF : Local F) (hα : 0 < α) (ha : 0 < A) (hr : 2*A*B ≤ R)
    (hi : Improves α R A B F) :
    ∃ x, Bound α R x ∧ F x = 0 := by
  obtain ⟨x,hx,ht⟩ := hi.sequence ha hr
  obtain ⟨v,σ,hσ,hv,_,hd⟩ := bound_subseq hα hx
  refine ⟨v,hv,funext fun u => ?_⟩
  have hh : Tendsto (fun j => F (x (σ j)) u) atTop (𝓝 (F v u)) := by
    obtain ⟨Φ,hc,he⟩ := hF u
    have he' (i) := he (x i) (hx i).toRegular
    simp only [he v hv.toRegular,he']
    exact (hc.tendsto _).comp (hd u)
  exact tendsto_nhds_unique hh ((ht u).comp hσ.tendsto_atTop)

theorem ball_solvable (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hest : Estimate α A k (fun x : Ambient n => ‖x‖)) :
    Solvable α k (fun x : Ambient n => ‖x‖) := by
  intro p B hp hc
  obtain ⟨M,hM,g,hg,ht,hl⟩ := approximate_trace hα ha (hk.trans_le hkn) hp hc.nonneg hc
  let c : ℝ := ((n-1).choose (k-1) : ℝ)
  let Y : Ambient n → ℝ := fun x => ‖x‖
  have hpos : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hg' (i) := (hg i).choose_spec
  have he (i) : D k Y (g i) =
      c • (fun u : Directions n => (hessianMatrix (g i) u.val).trace) :=
    funext fun u => D_ball hk hkn (hg' i).toRegular u
  have hb (i) : Bound α (A*(‖c‖*M)) (g i) :=
    hest (hg' i).toRegular (by rw [he i]; exact (ht i).smul c)
  obtain ⟨v,σ,hσ,hv,_,hd⟩ := bound_subseq hα hb
  refine ⟨c⁻¹ • v,hv.toRegular.smul _,?_⟩
  rw [D_smul _ _ hv.toRegular]
  ext u
  have ht' : Tendsto (fun i => (hessianMatrix (g (σ i)) u.val).trace)
      atTop (𝓝 (hessianMatrix v u.val).trace) := by
    have htr : Continuous (fun A : Mat n => A.trace) := continuous_id.matrix_trace
    exact (htr.tendsto _).comp (hd u)
  rw [Pi.smul_apply,D_ball hk hkn hv.toRegular]
  change c⁻¹ * (c * _) = _
  rw [inv_mul_cancel_left₀ hpos.ne']
  exact tendsto_nhds_unique ht' ((hl u).comp hσ.tendsto_atTop)

theorem solve_path (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hf : Bound α R f) (hA : 0 < A)
    (hest : ∀ t ∈ Icc (0:ℝ) 1, Estimate α A k (path f t)) :
    Solvable α k f := by
  obtain ⟨M,_,hm⟩ := path_bound hα ha hf
  obtain ⟨δ,hδ,hd⟩ := linear_correction α M k n hA
  refine along_path (Q := Solvable α k) hα ha hf hδ ?_ ?_
  · have hh : Estimate α A k (path f 0) := hest 0 (left_mem_Icc.mpr zero_le_one)
    rw [path_zero] at hh
    intro p B hp hc
    exact ball_solvable hk hkn hα ha hh hp hc
  intro s hs t ht he hi p B hp hc
  have hc' := hd (hm s hs) hi (hest s hs) (hm t ht) he hp hc
  obtain ⟨g,hg,hg'⟩ := (linear_local k (path f t) p).solve hα hA le_rfl hc'
  exact ⟨g,hg.toRegular,(sub_eq_zero.mp hg').symm⟩

end ChristoffelMinkowski.Zhang
