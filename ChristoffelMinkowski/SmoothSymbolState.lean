module

public import ChristoffelMinkowski.SmoothSymbolRange

/-!
# Values of the operator on a radial graph

The normal and the second fundamental form at a point of the graph
can be read from its spatial jet anywhere on the same ray.
In a principal frame the resulting matrix is diagonal, with entries
the principal curvatures of the hypersurface.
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

variable {p : Ambient n} {I : Set ℝ}

def state (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (p : Ambient n) :=
  variableJet (mu k φ W) (fun x s => radius W z s x) (p,t)

theorem state_eq (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (z : Ambient n)
    (t : ℝ) (p : Ambient n) :
    state k φ W z t p =
      (p,mu k φ W t,radius W z t p,_root_.gradient (radius W z t) p,
        hessianMatrix (radius W z t) p) := by
  rw [state,variableJet,jet,jetMap_def]
  rfl

theorem radius_ray (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (hp : p ≠ 0) :
    radius W z t p = radius W z t (directionOf p).val := by
  have he := radius_scale W z t (directionOf p).val (norm_pos_iff.mpr hp)
  rwa [norm_smul_directionOf] at he

theorem gradient_ray (h : Regular W z t) (hp : p ≠ 0) :
    fderiv ℝ (radius W z t) p = ‖p‖⁻¹ • fderiv ℝ (radius W z t) (directionOf p).val := by
  have he := (regular_rays h).first (tube_ne (tube_sphere n (directionOf p).prop))
    (norm_pos_iff.mpr hp)
  rwa [norm_smul_directionOf] at he

theorem hessian_ray (h : Regular W z t) (hp : p ≠ 0) (v w : Ambient n) :
    fderiv ℝ (fderiv ℝ (radius W z t)) p v w =
      ‖p‖⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ (radius W z t)) (directionOf p).val v w := by
  have he := (regular_rays h).second (tube_ne (tube_sphere n (directionOf p).prop))
    (norm_pos_iff.mpr hp) v w
  rwa [norm_smul_directionOf] at he

theorem state_valid (h : Regular W z t) (hp : p ≠ 0) : valid (state k φ W z t p) := by
  rw [state_eq]
  exact ⟨hp,(h.positive _).trans_eq (radius_ray W z t hp).symm⟩

theorem state_ray (hp : p ≠ 0) : ray (state k φ W z t p) = (directionOf p).val := by
  rw [state_eq,ray,directionOf,dite_eq_right hp]

theorem state_data (h : Regular W z t) (hp : p ≠ 0) :
    data (state k φ W z t p) = (dataAt (radius W z t) (directionOf p)).1 := by
  rw [data,state_ray hp,state_eq]
  simp only [dataAt,_root_.gradient,LinearIsometryEquiv.apply_symm_apply]
  rw [gradient_ray h hp,smul_inv_smul₀ (norm_ne_zero_iff.mpr hp),radius_ray W z t hp]

theorem state_normal (g : BellmanChart.Geometry k φ P W z t) (hp : p ≠ 0) :
    normal (state k φ W z t p) = outer W z t (directionOf p) := by
  rw [normal,state_data g.regular hp]
  exact Shape.normal_at g.regular _ g.radii

theorem state_theta (g : BellmanChart.Geometry k φ P W z t) (hp : p ≠ 0) :
    theta (state k φ W z t p) = angle W z t (directionOf p) := by
  rw [theta,state_normal g hp,state_ray hp]

theorem state_hessian (h : Regular W z t) (hp : p ≠ 0) (v w : Ambient n) :
    sym n (state k φ W z t p).2.2.2.2 v w =
      ‖p‖⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ (radius W z t)) (directionOf p).val v w := by
  rw [state_eq]
  exact (sym_hessian ((regular_rays h).smooth _ hp) v w).trans (hessian_ray h hp v w)

theorem state_radial (h : Regular W z t) (hp : p ≠ 0) :
    radial (state k φ W z t p) = 0 := by
  have hn := tube_ne (tube_sphere n (directionOf p).prop)
  rw [radial,state_hessian h hp,state_ray hp,(regular_rays h).mixed hn,
    (regular_rays h).radial hn,neg_zero,mul_zero]

theorem state_form (g : BellmanChart.Geometry k φ P W z t) (hp : p ≠ 0) {v w : Ambient n}
    (hv : ⟪outer W z t (directionOf p),v⟫ = 0) (hw : ⟪outer W z t (directionOf p),w⟫ = 0) :
    form (state k φ W z t p) v w = UnitGradient.form (Signed.N W t)
      ((W t).X (label W z t (directionOf p))) v w := by
  rw [form_apply,scale,state_theta g hp,state_ray hp,state_hessian g.regular hp,
    form_at g.regular g.solves hv hw,state_eq]
  dsimp only
  rw [radius_ray W z t hp]
  have h₀ := norm_pos_iff.mpr hp
  have h₁ := g.regular.positive (directionOf p)
  field_simp

theorem state_diagonal (g : BellmanChart.Geometry k φ P W z t) (hp : p ≠ 0) :
    ∃ a : Fin n → Ambient n, Diagonal (state k φ W z t p) a
      ((W t).κ (label W z t (directionOf p))) := by
  let y := label W z t (directionOf p)
  obtain ⟨a,hn,ho,he⟩ := Signed.eigenframe g.solves y
  rw [(Signed.on_surface g.solves y).2] at hn
  have ha : TangentFrame ((W t).ν y).val a := ⟨by simp,hn,ho⟩
  refine ⟨a,state_valid g.regular hp,?_,?_⟩
  · rw [state_normal g hp]
    exact ha.toNewton
  · funext i j
    rw [components,state_form g hp (hn i) (hn j),UnitGradient.form]
    change ⟪fderiv ℝ (Signed.N W t) ((W t).X y) (a i),a j⟫ = Newton.diag ((W t).κ y) i j
    rw [he,real_inner_smul_left,ho,Newton.diag]
    simp [mul_ite]

theorem state_equation (h : ∀ s ∈ I, Regular W z s) (ht : t ∈ I) (g : BellmanChart.Geometry k φ P W z t)
    (he : (graph h).Evolves k φ) (hp : p ≠ 0) :
    deriv (fun s => radius W z s p) t = op k φ (state k φ W z t p) := by
  obtain ⟨a,ha⟩ := state_diagonal g hp
  have hr : (fun s => radius W z s p) = (fun s => (graph h).ρ s (directionOf p).val) :=
    funext fun s => radius_ray W z s hp
  rw [hr,(he t ht _).deriv,op,state_theta g hp,state_radial g.regular hp,
    ha.curvature_eq,forcing,state_normal g hp,state_eq,add_zero,div_eq_mul_inv]
  rfl

end ChristoffelMinkowski.Continuation.Radial.SmoothSymbol
