module

public import ChristoffelMinkowski.SmoothSymbolForm

/-!
# Independence of the frame

The second fundamental form is represented in an orthonormal frame
of the hyperplane perpendicular to the normal. Its curvature speed
is invariant under any change of that frame. This permits smooth local
choices of frame without a global trivialization of the tangent bundle.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.SmoothSymbol

open Spherical Pinching TauCeti.PDE SpatialSchauder BellmanChart
open PaperLib.Analysis.PDE.EvansKrylov

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {P : Continuation.Bounds} {q : Jets (n+1)} {a b : Fin n → Ambient n} {N : Ambient n}

def components (Q : Form n) (a : Fin n → Ambient n) : Mat n :=
  fun i j => Q (a i) (a j)

def change (a b : Fin n → Ambient n) : Square n :=
  Matrix.of (fun i j => ⟪b i,a j⟫)

theorem change_orthogonal (ha : Newton.Frame N a) (hb : Newton.Frame N b) :
    change a b * (change a b)ᵀ = 1 := by
  have ht : TangentFrame N a := ⟨by rw [real_inner_self_eq_norm_sq,ha.unit,one_pow],
    ha.normal,ha.orth⟩
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply,← hb.orth,ht.inner _ _ (hb.normal i)]
  rfl

theorem change_expansion (ha : Newton.Frame N a) (hb : Newton.Frame N b) (i : Fin n) :
    basis a (change a b i) = b i := by
  simp only [basis_apply,change,Matrix.of_apply,real_inner_comm (a _) (b i),
    ha.expansion,Newton.project,hb.normal,zero_smul,sub_zero]

theorem change_components (ha : Newton.Frame N a) (hb : Newton.Frame N b) (Q : Form n) :
    components Q b = congruence (change a b) (components Q a) := by
  funext i j
  rw [congruence_apply,components,← change_expansion ha hb i,← change_expansion ha hb j]
  simp only [components,basis_apply,map_sum,map_smul,smul_eq_mul,sum_apply,smul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem speed_eq (ha : Newton.Frame N a) (hb : Newton.Frame N b) (k : ℕ) (Q : Form n) :
    matrixSpeed k (components Q a) = matrixSpeed k (components Q b) := by
  rw [change_components ha hb,rotation (change_orthogonal ha hb)]

end ChristoffelMinkowski.Continuation.Radial.SmoothSymbol
