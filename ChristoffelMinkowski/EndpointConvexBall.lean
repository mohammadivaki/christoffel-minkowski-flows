module

public import ChristoffelMinkowski.InitialHypersurface
public import ChristoffelMinkowski.SupportCriterion

/-!
# An enclosing tangent ball at every point

In Remark 3.3, the pinching estimate and Lemma 5.3 bound the
principal radii from above on a finite time interval. If R bounds
these radii, then R − s has nonnegative spherical Hessian plus
(R − s) times the metric. The comparison along a great circle yields
the supporting inequality for the ball of radius R tangent at X(y).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Endpoint

open Continuation Homotopy

variable {n : ℕ} {R : ℝ} {s : Directions n → ℝ} {x : Ambient n}
    {X Y : C(Directions n, Ambient n)} {u v y : Directions n}

/-- Support of the closed ball with center x − Ru and radius R. -/
def ballSupport (x : Ambient n) (u : Directions n) (R : ℝ) (v : Directions n) : ℝ :=
  R - ⟪R • u.val - x,v.val⟫

theorem ballSupport_value (x : Ambient n) (u : Directions n) (R : ℝ) :
    ballSupport x u R u = ⟪x,u.val⟫ := by
  simp [ballSupport,inner_sub_left,real_inner_smul_left]

theorem ballSupport_prescribed (x : Ambient n) (u : Directions n) (hR : 0 < R) :
    Prescribed 1 (ballSupport x u R) (fun _ => pk 1 (fun _ : Fin n => R)) := by
  have h : Prescribed 1 (fun _ : Directions n => R) (fun _ => pk 1 (fun _ : Fin n => R)) :=
    fun w => ⟨_,principal_constant w hR,rfl⟩
  exact h.translate (R • u.val - x)

/-- Every height of the image is bounded above by the support
function of the tangent ball at X(y). -/
def Enclosed (X : C(Directions n, Ambient n)) (y u : Directions n) (R : ℝ) : Prop :=
  ∀ z v : Directions n, ⟪X z,v.val⟫ ≤ ballSupport (X y) u R v

theorem Enclosed.contact (h : Enclosed X y u R) : Embedding.Contact X u y :=
  fun z => (h z u).trans_eq (ballSupport_value _ _ _)

theorem Enclosed.support (h : Enclosed X y u R) (v : Directions n) :
    Embedding.support X v ≤ ballSupport (X y) u R v := by
  have : Nonempty (Directions n) := ⟨v⟩
  obtain ⟨z,hz⟩ := (Embedding.support_max X v).1
  exact hz.symm.le.trans (h z v)

theorem Enclosed.unique (h : Enclosed X y u R) (hR : 0 < R)
    (hx : x ∈ Approximation.body (Embedding.support X))
    (he : ⟪x,u.val⟫ = Embedding.support X u) : X y = x := by
  have : Nonempty (Directions n) := ⟨u⟩
  have h₀ := (ballSupport_value (X y) u R).symm
  exact eq_of_supporting_plane (ballSupport_prescribed (X y) u hR)
    (h y) (fun w => (hx w).trans (h.support w)) u h₀
    (he.trans ((Embedding.contact_value h.contact).trans h₀))

/-- Passage to the limit requires only pointwise convergence of the
positions and convergence of one normal at the chosen label. -/
theorem Enclosed.limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → C(Directions n, Ambient n)} {ν : ι → Directions n}
    (h : ∀ᶠ i in l, Enclosed (F i) y (ν i) R)
    (hx : ∀ z, Tendsto (fun i => F i z) l (𝓝 (Y z))) (hu : Tendsto ν l (𝓝 u)) :
    Enclosed Y y u R := by
  intro z v
  have hv := (continuous_subtypeVal.tendsto u).comp hu
  have hh := ((hv.const_smul R).sub (hx y)).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := v.val))
  exact le_of_tendsto_of_tendsto
    ((hx z).inner (𝕜 := ℝ) (tendsto_const_nhds (x := v.val)))
    ((tendsto_const_nhds (x := R)).sub hh) (h.mono fun _ hi => hi z v)

theorem radius_difference
    (hr : ∀ w, ∃ r, PrincipalRadii s w r ∧ ∀ i, r i ≤ R)
    (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    ∃ r ≥ 0, HasRadius u v ho (fun w => R - s w) r := by
  obtain ⟨r,⟨_,e,he⟩,h⟩ := hr u
  let w := tangentVector u v ho
  have hn : ‖w‖ = 1 := norm_eq_of_mem_sphere v
  obtain ⟨d,hd,hd'⟩ := he v ho
  refine ⟨R - (∑ i, r i * ⟪e i,w⟫ ^ 2),sub_nonneg.mpr ?_,fun t => -d t,?_,?_⟩
  · calc
      _ ≤ ∑ i, R * ⟪e i,w⟫ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
      _ = R := by rw [← Finset.mul_sum,e.sum_sq_inner_right,hn]; ring
  · filter_upwards [hd] with r hdr
    exact hdr.const_sub R
  · exact hd'.neg.congr_deriv (by unfold w; ring)

theorem tangent_ball
    (hr : ∀ w, ∃ r, PrincipalRadii s w r ∧ ∀ i, r i ≤ R)
    (hw : s u + s (-u) ≤ 2 * R)
    (hx : ∀ w : Directions n, ⟪x,w.val⟫ ≤ s w) (hu : ⟪x,u.val⟫ = s u)
    (w : Directions n) : s w ≤ ballSupport x u R w := by
  rcases Approximation.circle_or_parallel u w with rfl | rfl | ⟨v,ho,θ,hθ,rfl⟩
  · rw [ballSupport_value,hu]
  · rw [ballSupport,coe_neg_sphere,inner_neg_right,inner_sub_left,real_inner_smul_left,hu,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one]
    linarith
  let g := fun t => R - s (circle u v ho t)
  have hg := Approximation.radius_along_circle (radius_difference hr) u v ho
  have h₀ : circle u v ho 0 = u := Subtype.ext (by simp [circle])
  let p := fun t => R - ⟪x,(circle u v ho t).val⟫
  have hp : HasDerivAt p (-⟪x,v.val⟫) 0 := by
    simpa only [inner_zero_left,add_zero] using!
      (((hasDerivAt_const (0:ℝ) x).inner ℝ
        (InitialHypersurface.circle_velocity u v ho)).const_sub R)
  have he : deriv g 0 = -⟪x,v.val⟫ := by
    have hm : IsLocalMax (fun r => g r - p r) 0 := by
      refine Eventually.of_forall fun r => ?_
      simp only [g,p,h₀,hu,sub_self]
      exact sub_nonpos.mpr (sub_le_sub_left (hx _) _)
    exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero ((hg 0).1.sub hp))
  have hi := Approximation.comparison (g := g) hθ hg
  rw [he] at hi
  simp only [g,h₀] at hi
  change _ ≤ R - ⟪R • u.val - x,Real.cos θ • u.val + Real.sin θ • v.val⟫
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_left,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,hu,ho]
  linarith only [hi]

end ChristoffelMinkowski.Spherical.Endpoint
