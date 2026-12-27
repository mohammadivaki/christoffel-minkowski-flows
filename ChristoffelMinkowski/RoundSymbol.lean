module

public import ChristoffelMinkowski.RayDerivatives
public import ChristoffelMinkowski.PrincipalBasis
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Diagonalization of the principal part of (6.2)

The principal directions of the hypersurface project to a basis of the
tangent space of the round sphere. They need no longer be orthogonal.
We diagonalize the resulting symmetric operator at a single point.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

variable {n : ℕ} {u : Directions n} {x : Ambient n} {a : Fin n → Ambient n}

theorem TangentFrame.toNewton (h : TangentFrame x a) : Newton.Frame x a := by
  have hn : ‖x‖ = 1 := by
    have hh := h.unit
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg x]
  refine ⟨hn,h.tangent,h.orthogonal,fun y => ?_⟩
  have he (i) : ⟪Newton.project x y,a i⟫ = ⟪a i,y⟫ := by
    rw [Newton.project,inner_sub_left,real_inner_smul_left,h.tangent,mul_zero,
      sub_zero,real_inner_comm]
  simpa only [he] using h.expansion _ (Newton.project_normal hn y)

theorem Newton.Frame.norm_dir (h : Newton.Frame x a) (i : Fin n) : ‖a i‖ = 1 := by
  have hh := h.orth i i
  rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at hh
  nlinarith [norm_nonneg (a i)]

end ChristoffelMinkowski.Spherical

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical Newton

variable {n : ℕ} {u : Directions n} {a : Fin n → Ambient n} {g : Ambient n → ℝ}

theorem OnRays.expand (h : OnRays g) (ha : Frame u.val a) (v : Ambient n) :
    fderiv ℝ g u.val v = ∑ i, ⟪a i,v⟫ * fderiv ℝ g u.val (a i) := by
  rw [← h.project_first u v,← ha.expansion]
  simp only [map_sum,map_smul,smul_eq_mul]

def symbolEntry (c : Fin n → ℝ) (e a : Fin n → Ambient n) (j : Fin n) :=
  ∑ i, c i * ⟪a j,e i⟫ ^ 2

theorem diagonalize (u : Directions n) (c : Fin n → ℝ) (e : Fin n → Ambient n) :
    ∃ a : Fin n → Ambient n, Frame u.val a ∧
      ∀ H : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ,
      (∑ i, c i * H (project u.val (e i)) (project u.val (e i))) =
        ∑ j, symbolEntry c e a j * H (a j) (a j) := by
  let w (i) : Tangent u := ⟨project u.val (e i),
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (project_normal (norm_eq_of_mem_sphere u) _)⟩
  let T : Tangent u →ₗ[ℝ] Tangent u :=
    { toFun := fun v => ∑ i, (c i * ⟪v,w i⟫) • w i
      map_add' := by
        intro v y
        simp only [inner_add_left,mul_add,add_smul,sum_add_distrib]
      map_smul' := by
        intro r v
        simp only [real_inner_smul_left,RingHom.id_apply,smul_sum,smul_smul,mul_left_comm r] }
  have hs : T.IsSymmetric := by
    intro v y
    change ⟪∑ i, (c i * ⟪v,w i⟫) • w i,y⟫ = ⟪v,∑ i, (c i * ⟪y,w i⟫) • w i⟫
    rw [sum_inner,inner_sum]
    exact sum_congr rfl fun i _ => by
      rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm y]; ring
  have hn : Module.finrank ℝ (Tangent u) = n := by
    let : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨by simp [Ambient]⟩
    exact Submodule.finrank_orthogonal_span_singleton (n := n) (norm_ne_zero_iff.mp (by simp))
  let b := hs.eigenvectorBasis hn
  let a := fun j => (b j).val
  have ha : Frame u.val a := TangentFrame.toNewton ⟨by simp,fun i =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).prop,b.inner_eq_ite⟩
  have he (j) : (∑ i, (c i * ⟪a j,e i⟫) • project u.val (e i)) =
      hs.eigenvalues hn j • a j := by
    have hh : T (b j) = hs.eigenvalues hn j • b j := hs.apply_eigenvectorBasis hn j
    have hw (i) : ⟪b j,w i⟫ = ⟪a j,e i⟫ := ha.project_inner _ _
    change (∑ i, (c i * ⟪b j,w i⟫) • w i) = _ at hh
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,hw,w] using!
      congrArg (fun v : Tangent u => v.val) hh
  have hd (j) : symbolEntry c e a j = hs.eigenvalues hn j := by
    have hh := congrArg (fun v => ⟪a j,v⟫) (he j)
    simpa only [inner_sum,real_inner_smul_right,ha.orth,ite_true,mul_one,
      ha.project_inner,mul_assoc,symbolEntry,sq] using hh
  refine ⟨a,ha,fun H => ?_⟩
  calc
    _ = ∑ i, ∑ j, (c i * ⟪a j,e i⟫) * H (a j) (project u.val (e i)) := by
      refine sum_congr rfl fun i _ => ?_
      conv_lhs => arg 2; lhs; arg 2; rw [← ha.expansion]
      simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,mul_sum,mul_assoc]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simpa only [map_sum,map_smul,smul_eq_mul,hd] using congrArg (H (a j)) (he j)

end ChristoffelMinkowski.Continuation.Radial
