module

public import ChristoffelMinkowski.ProductSupport

/-!
# The right hand side of the equation on the annulus

We evaluate the density in Lemma 7.1 at the parameters read from the
additional components of the gradient. Positivity of the translated
support functions holds also at the endpoint of the homotopy.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.ProductSupport
open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {a : Param n}

def gap (k : ℕ) (φ : Ambient n → ℝ) (a : Param n) (x : Ambient n) :=
  1 - a.ofLp.1 + a.ofLp.1 * φ x ^ (-(1 : ℝ) / k) - ⟪a.ofLp.2,x⟫

def data (k : ℕ) (φ : Ambient n → ℝ) (a : Param n) :=
  Homotopy.extension k φ a.ofLp

theorem data_eq (k : ℕ) (φ : Ambient n → ℝ) (a : Param n) (x : Ambient n) :
    data k φ a x = (gap k φ a x ^ k)⁻¹ := rfl

def admissible (k : ℕ) (φ : Ambient n → ℝ) :=
  {a : Param n | ∀ u : Directions n, 0 < gap k φ a u.val}

def domain (k : ℕ) (φ : Ambient n → ℝ) :=
  {q : E n × E n | point n q.1 ≠ 0 ∧ 0 < gap k φ (parameter n q.2) (unit (point n q.1))}

def rhs (k : ℕ) (φ : Ambient n → ℝ) (q : E n × E n) :=
  ‖point n q.1‖⁻¹ * data k φ (parameter n q.2) (unit (point n q.1)) ^ ((k : ℝ)⁻¹)

theorem mem_domain {x p : E n} (hx : point n x ≠ 0)
    (hp : parameter n p ∈ admissible k φ) : (x,p) ∈ domain k φ :=
  ⟨hx,hp ⟨_,unit_mem hx⟩⟩

private theorem variables_smooth {q : E n × E n} (hq : point n q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : E n × E n =>
      ((parameter n w.2).ofLp, unit (point n w.1))) q := by
  have hf := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient n)).contDiff.contDiffAt
    (n := ∞) (x := parameter n q.2)
  exact (hf.comp (f := fun w : E n × E n => parameter n w.2) q
    ((parameter n).contDiff.contDiffAt.comp _ contDiffAt_snd)).prodMk
    ((unit_smooth hq).comp (f := fun w : E n × E n => point n w.1) q ((point n).contDiff.contDiffAt.comp _ contDiffAt_fst))

theorem domain_open (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val) :
    IsOpen (domain k φ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  let u : Directions n := ⟨_,unit_mem hq.1⟩
  have hv := (variables_smooth hq.1).continuousAt
  have ht := hv.fst.fst
  have hd := (hc u).continuousAt.rpow_const (p := -(1:ℝ) / k) (Or.inl (hp u).ne')
  have hf := (((continuousAt_const (y := (1 : ℝ))).sub ht).add
    (ht.mul (hd.comp (f := fun w : E n × E n => unit (point n w.1)) hv.snd))).sub
      (hv.fst.snd.inner hv.snd)
  exact (((point n).continuous.continuousAt.comp (f := Prod.fst) continuousAt_fst).eventually_ne
    hq.1).and (hf.eventually (Ioi_mem_nhds hq.2))

theorem rhs_smooth (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val)
    {q : E n × E n} (hq : q ∈ domain k φ) : ContDiffAt ℝ ∞ (rhs k φ) q := by
  let u : Directions n := ⟨_,unit_mem hq.1⟩
  have he := Homotopy.smooth_extension (k := k) (p := (parameter n q.2).ofLp)
    (hc u) (hp u) hq.2
  have hd : 0 < data k φ (parameter n q.2) (unit (point n q.1)) :=
    inv_pos.mpr (pow_pos hq.2 k)
  have hg := he.comp (f := fun w : E n × E n =>
    ((parameter n w.2).ofLp, unit (point n w.1))) q (variables_smooth hq.1)
  exact (((contDiffAt_norm ℝ hq.1).comp q ((point n).contDiff.contDiffAt.comp _
    contDiffAt_fst)).inv (norm_ne_zero_iff.mpr hq.1)).mul (hg.rpow_const_of_ne hd.ne')

end ChristoffelMinkowski.Spherical.ProductSupport
