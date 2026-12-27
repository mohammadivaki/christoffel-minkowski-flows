module

public import ChristoffelMinkowski.BellmanFrame

/-!
# The affine expression (6.3) on a radial chart

We write the second fundamental form in an orthonormal frame. The linear
part acting on the chart Hessian is a positive multiple of a congruence.
The remaining terms arise by differentiating the degree zero extension.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

open RadialSlice

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {u y : Directions n} {v w : Ambient n} {P : Continuation.Bounds} {e : Basis n}


def leading (Y u N : Ambient n) (r d : ℝ) (a b : Fin n → Ambient n) : Mat n →L[ℝ] Mat n :=
  (⟪u,N⟫ * d ^ 2 / r ^ 2) • congruence (transition Y u d a b)

def offset (Y u N : Ambient n) (r d : ℝ) (b : Fin n → Ambient n) : Mat n :=
  fun i j => (⟪u,N⟫ / r) * (⟪b i,b j⟫ - ⟪u,b i⟫ * ⟪u,b j⟫ +
    d * (⟪Y,b i⟫ * ⟪u,b j⟫ + ⟪Y,b j⟫ * ⟪u,b i⟫))

def shape (Y u N : Ambient n) (r d : ℝ) (a b : Fin n → Ambient n) (H : Mat n) : Mat n :=
  offset Y u N r d b - leading Y u N r d a b H

theorem horizontal_hessian (h : Regular W z t) (hv : ⟪outer W z t u,v⟫ = 0)
    (hw : ⟪outer W z t u,w⟫ = 0) (Y : Ambient n) (d : ℝ) :
    fderiv ℝ (fderiv ℝ (radius W z t)) u.val (horizontal Y u.val d v) (horizontal Y u.val d w) =
      fderiv ℝ (fderiv ℝ (radius W z t)) u.val v w +
      d * radius W z t u.val * (⟪Y,v⟫ * ⟪u.val,w⟫ + ⟪Y,w⟫ * ⟪u.val,v⟫) := by
  have hn := tube_ne (tube_sphere n u.prop)
  simp only [horizontal,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
  rw [(h.spatial u).isSymmSndFDerivAt (by simp) u.val w]
  simp only [(regular_rays h).mixed hn,(regular_rays h).radial hn,tangent_radius h hv,
    tangent_radius h hw]
  ring

theorem shape_form {Y : Ambient n} {a b : Fin n → Ambient n} {d : ℝ}
    (h : Regular W z t) (hs : SolvesAt k φ W t) (ha : Newton.Frame Y a)
    (hb : Newton.Frame (outer W z t u) b) (hd : 0 < d) (hd' : ⟪Y,d • u.val⟫ = 1) (i j : Fin n) :
    shape Y u.val (outer W z t u) (radius W z t u.val) d a b
      (fun l m => fderiv ℝ (fderiv ℝ (radius W z t)) (d • u.val) (a l) (a m)) i j =
      UnitGradient.form (Signed.N W t) ((W t).X (label W z t u)) (b i) (b j) := by
  have hn := tube_ne (tube_sphere n u.prop)
  rw [shape,Pi.sub_apply,Pi.sub_apply,leading,smul_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,transition_form ha b hd',(regular_rays h).second hn hd,
    horizontal_hessian h (hb.normal i) (hb.normal j),form_at h hs (hb.normal i) (hb.normal j)]
  unfold offset angle
  have hr := h.positive u
  field_simp
  ring


theorem form_principal {b : Fin n → Ambient n} (hs : SolvesAt k φ W t) (u : Directions n)
    (hb : Newton.Frame ((W t).ν u).val b) :
    ∃ R : Square n, Principal
      (fun i j => UnitGradient.form (Signed.N W t) ((W t).X u) (b i) (b j)) R ((W t).κ u) := by
  obtain ⟨a,h₁,h₂,h₃⟩ := Signed.eigenframe hs u
  have ha : PrincipalBasis (Signed.N W t) ((W t).X u) ((W t).κ u) a :=
    ⟨⟨by rw [(Signed.on_surface hs u).2]; simp,h₁,h₂⟩,h₃⟩
  have ht (i) : ⟪Signed.N W t ((W t).X u),b i⟫ = 0 := by
    rw [(Signed.on_surface hs u).2,hb.normal]
  let R : Square n := Matrix.of (fun i j => ⟪b i,a j⟫)
  refine ⟨R,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply,Matrix.one_apply,← hb.orth,ha.inner _ _ (ht i)]
    rfl
  · funext i j
    rw [congruence_diag,UnitGradient.form,ha.weingarten _ (ht i),sum_inner]
    exact Finset.sum_congr rfl fun l _ => by rw [real_inner_smul_left,real_inner_comm (b j) (a l)]; rfl

def chartHessian (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (e : Basis n) (y : Directions n)
    (x : Fin n → ℝ) : Mat n :=
  fun i j => fderiv ℝ (fderiv ℝ (radius W z t)) (point e y x) (e y i) (e y j)

def chartShape (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (e : Basis n) (y : Directions n)
    (x : Fin n → ℝ) (H : Mat n) : Mat n :=
  let u := map e y x
  let N := outer W z t u
  shape y.val u.val N (radius W z t u.val) ‖point e y x‖ (e y) (transport y.val N (e y)) H

def chartLeading (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (e : Basis n) (y : Directions n) :
    Mat n →L[ℝ] Mat n :=
  leading y.val y.val (outer W z t y) (radius W z t y.val) 1 (e y)
    (transport y.val (outer W z t y) (e y))

theorem chartShape_sub (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (e : Basis n) (y : Directions n)
    (A B : Mat n) :
    chartShape W z t e y 0 A - chartShape W z t e y 0 B = -chartLeading W z t e y (A-B) := by
  simp only [chartShape,chartLeading,shape,map_zero,point_zero,norm_eq_of_mem_sphere,map_sub]
  abel

theorem chartShape_principal (h : Regular W z t) (hs : SolvesAt k φ W t) (he : Newton.Frame y.val (e y))
    {x : Fin n → ℝ} (hd : 1 + ⟪y.val,outer W z t (map e y x)⟫ ≠ 0) :
    ∃ R : Square n, Principal (chartShape W z t e y x (chartHessian W z t e y x))
      R ((W t).κ (label W z t (map e y x))) := by
  let u := map e y x
  let N := outer W z t u
  let b := transport y.val N (e y)
  have hb : Newton.Frame N b := transport_frame he (norm_eq_of_mem_sphere _) hd
  have hm : ‖point e y x‖ • u.val = point e y x := norm_smul_directionOf _
  have hh : ⟪y.val,‖point e y x‖ • u.val⟫ = 1 := by rw [hm,point_orthogonal he]
  have heq : chartShape W z t e y x (chartHessian W z t e y x) =
      fun i j => UnitGradient.form (Signed.N W t) ((W t).X (label W z t u)) (b i) (b j) := by
    funext i j
    have ht := shape_form h hs he hb (norm_pos_iff.mpr (point_ne he x)) hh i j
    rw [hm] at ht
    exact ht
  rw [heq]
  exact form_principal hs _ hb

theorem chartShape_admissible (h : Regular W z t) (hs : SolvesAt k φ W t)
    (hp : ∀ u i, P.ε * (∑ j, (W t).κ u j) ≤ (W t).κ u i)
    (he : Newton.Frame y.val (e y)) {x : Fin n → ℝ}
    (hd : 1 + ⟪y.val,outer W z t (map e y x)⟫ ≠ 0) :
    chartShape W z t e y x (chartHessian W z t e y x) ∈ cone P.ε n ∧
    matrixSpeed k (chartShape W z t e y x (chartHessian W z t e y x)) =
      speedF k W t (label W z t (map e y x)) := by
  obtain ⟨R,hR⟩ := chartShape_principal h hs he hd
  exact ⟨⟨R,_,hR,fun i => inv_pos.mp ((hs.radii _).1 i),hp _⟩,hR.matrix.speed_eq k⟩

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
