module

public import ChristoffelMinkowski.PrincipalFrame
public import ChristoffelMinkowski.SmoothSpace

/-!
# Strict convexity and the choice of origin in the space of supports

The support Hessian varies continuously in the support and the unit
tangent direction. Compactness of the set of orthogonal pairs gives
a positive lower bound on the principal radii in a neighborhood of a
strictly convex support. An interior point remains interior there after
shrinking the neighborhood.
-/

public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Space

variable {n k : ℕ} {x : Space n} {p : Directions n → ℝ}

/-- The value of the support Hessian on unit tangent vectors is continuous
in the norm of order two. The formula extends to all pairs of directions. -/
theorem continuous_radius (n : ℕ) :
    Continuous (fun a : Space n × (Directions n × Directions n) =>
      WeakLimit.radius (extend (S n a.1)) a.2.1 a.2.2.val) := by
  have hu : Continuous (fun a : Space n × (Directions n × Directions n) => a.2.1) :=
    continuous_snd.fst
  have hv : Continuous (fun a : Space n × (Directions n × Directions n) => a.2.2.val) :=
    continuous_subtypeVal.comp continuous_snd.snd
  have h₀ := ((S n).continuous.comp continuous_fst).eval hu
  have h₁ := ((first n).continuous.comp continuous_fst).eval hu
  have h₂ := ((second n).continuous.comp continuous_fst).eval hu
  simp only [WeakLimit.radius, extend_dir, ← first_apply, ← second_apply]
  exact (((h₂.clm_apply hv).clm_apply hv).sub
    (h₁.clm_apply (continuous_subtypeVal.comp hu))).add h₀

theorem radius_pos (hp : Prescribed k (S n x) p)
    (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    0 < WeakLimit.radius (extend (S n x)) u v.val := by
  obtain ⟨r, ⟨hr, e, he⟩, _⟩ := hp u
  have h := WeakLimit.hasRadius_ambient u v ho (smooth x u)
  simp only [extend_dir] at h
  rw [radius_unique h (he v ho)]
  have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
  have hsum : (∑ i, ⟪e i,tangentVector u v ho⟫ ^ 2) = 1 := by
    rw [e.sum_sq_inner_right, hn, one_pow]
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hr j).le (sq_nonneg _))
    ⟨i, hi, mul_pos (hr i) ((sq_nonneg _).lt_of_ne hne.symm)⟩

set_option maxHeartbeats 600000 in
/-- All sufficiently close supports have a common positive lower bound
on their principal radii. -/
theorem radius_near (hp : Prescribed k (S n x) p) :
    ∃ ρ > 0, ∀ᶠ z in 𝓝 x, ∀ u, ∃ r, PrincipalRadii (S n z) u r ∧ ∀ i, ρ ≤ r i := by
  let K := {a : Directions n × Directions n | ⟪a.1.val,a.2.val⟫ = 0}
  have hK : IsCompact K :=
    (isClosed_eq ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd)) continuous_const).isCompact
  let R := fun (z : Space n) (a : Directions n × Directions n) =>
    WeakLimit.radius (extend (S n z)) a.1 a.2.val
  have hc : Continuous (R x) :=
    (continuous_radius n).comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, hmin⟩ := hK.exists_forall_le' hc.continuousOn
    (fun a ha => radius_pos hp a.1 a.2 ha)
  have hn : ∀ᶠ z in 𝓝 x, ∀ a ∈ K, δ / 2 < R z a := by
    apply hK.eventually_forall_of_forall_eventually
    intro a ha
    exact ((continuous_radius n).tendsto (x,a)).eventually_const_lt
      ((half_lt_self hδ).trans_le (hmin a ha))
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hn] with z hz
  intro u
  refine principalRadii_of_lower_bound (S n z) (smooth z) u _ (half_pos hδ) ?_
  intro v hv
  exact (hz (u,v) (by change ⟪u.val,v.val⟫ = 0; rw [real_inner_comm, hv])).le

/-- The same point c lies in the interior for every nearby support. -/
theorem center_near {c : Ambient n} (hc : ∀ u : Directions n, 0 < S n x u - ⟪c,u.val⟫) :
    ∀ᶠ z in 𝓝 x, ∀ u : Directions n, 0 < S n z u - ⟪c,u.val⟫ := by
  apply Homotopy.pos_near (g := fun z u => S n z u - ⟪c,u.val⟫) _ hc
  exact (((S n).continuous.comp continuous_fst).eval continuous_snd).sub
    (continuous_const.inner (continuous_subtypeVal.comp continuous_snd))

end ChristoffelMinkowski.Spherical.Space
