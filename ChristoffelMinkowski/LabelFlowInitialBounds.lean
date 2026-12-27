module

public import ChristoffelMinkowski.LabelFlowNewton
public import ChristoffelMinkowski.MotionExtension

/-!
# Initial estimates in Gauss coordinates

We use the radial graph in the initial data. The angular map is
invertible, with estimates uniform in the prescribed curvature set.
Composing the support function with radial projection extends the
estimates from the sphere to the closed annulus.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}

variable {P : Bounds} {B : ℕ → ℝ} {K : Set (Fin n → ℝ)}

theorem height_lower (ρ : Ambient n → ℝ) (label : Directions n → Directions n)
    (he : ∀ u, Z.X (label u) = z + ρ u.val • u.val) (u : Directions n) :
    ρ u.val ≤ Embedding.support Z.X u - ⟪z,u.val⟫ := by
  have : Nonempty (Directions n) := ⟨u⟩
  have h : ⟪Z.X (label u),u.val⟫ ≤ Embedding.support Z.X u :=
    (Embedding.support_max Z.X u).2 (mem_range_self (label u))
  rw [he,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,mul_one] at h
  exact le_sub_iff_add_le'.mpr h

theorem initial_chart (h : Initial k Z P.δ P.D K B) : Nonempty (RadialSlice Z P B) := by
  obtain ⟨z,ρ,he,hρ⟩ := h.graph
  have hout (u : Directions n) : ∃ y, Z.X y = z + ρ u.val • u.val := by
    change z + ρ u.val • u.val ∈ range Z.X
    rw [he]
    exact mem_range_self u
  choose label hl using hout
  refine ⟨⟨z,ρ,label,?_,hl,fun y => (hρ y).2.1,fun y => (hρ y).1,
    fun j y => (hρ y).2.2 j,?_⟩⟩
  · intro y
    obtain ⟨u,hu⟩ := (show Z.X y ∈ range (fun u : Directions n => z + ρ u.val • u.val) by
      rw [← he]; exact mem_range_self y)
    exact ⟨u,h.injective ((hl u).trans hu)⟩
  · intro u
    exact sub_nonneg.mp (((mul_pos zero_lt_two P.radius_pos).le.trans
      (hρ u).1.1).trans (height_lower ρ label hl u))

theorem initial_angular (h : Initial k Z P.δ P.D K B) (R : RadialSlice Z P B) : Angular R :=
  ⟨fun u => R.normal_formula u h.outward, R.injective h.outward h.radii,
    fun u v => R.differential_bound u v h.outward (h.radii _)⟩

theorem form_lower {S : Ambient n → ℝ} {u : Directions n} {r : Fin n → ℝ} {c : ℝ}
    (hs : Newton.Smooth S) (hr : PrincipalRadii (fun w => S w.val) u r)
    (hc : ∀ j, c ≤ r j) (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    c ≤ Newton.form S u.val v.val v.val := by
  obtain ⟨e,he⟩ := hr.2
  have hh : Newton.form S u.val v.val v.val = WeakLimit.radius S u v.val := by
    rw [Newton.form, WeakLimit.radius, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    ring
  rw [hh, radius_unique (WeakLimit.hasRadius_ambient u v ho (hs u)) (he v ho)]
  have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
  calc
    c = ∑ j, c * ⟪e j,tangentVector u v ho⟫ ^ 2 := by
      rw [← Finset.mul_sum,e.sum_sq_inner_right,hn,one_pow,mul_one]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

variable {ι : Type*} {W : ι → Slice n}

theorem graph_supports (H : ∀ i, Initial k (W i) P.δ P.D K B)
    (R : ∀ i, RadialSlice (W i) P B)
    {c : ℝ} (hc : 0 < c) (hl : ∀ κ ∈ K, ∀ j, c ≤ κ j) :
    ∃ S : ι → Ambient n → ℝ,
      (∀ m : ℕ, JetBound (annulus n) S m) ∧
      (∀ i, ∀ u : Directions n, S i u.val = Embedding.support (W i).X u - ⟪(R i).z,u.val⟫) ∧
      ∀ i u, ∃ κ ∈ K, PrincipalRadii (fun w => S i w.val) u (fun j => (κ j)⁻¹) := by
  obtain ⟨q,hq,hb⟩ := angular_coordinates hc R (fun i => initial_angular (H i) (R i))
    (fun i => (H i).outward) (fun i y => hl _ ((H i).curvatures y))
  let p := fun i w => (R i).label (q i w)
  let F := fun i w => ⟪(W i).X (p i w) - (R i).z,w⟫
  let S := fun i => F i ∘ unit
  have hj (m : ℕ) : JetBound (tube n) F m :=
    angular_support (center := fun i => (R i).z) R hb
      (fun i => by simpa using P.diameter_pos.le) (fun _ _ _ => rfl) m
  have he (i : ι) (u : Directions n) : (W i).ν (p i u.val) = u :=
    (hq i u.val (tube_sphere _ u.prop)).trans (direction_unit u)
  have hv (i : ι) (u : Directions n) :
      S i u.val = Embedding.support (W i).X u - ⟪(R i).z,u.val⟫ := by
    have : Nonempty (Directions n) := ⟨u⟩
    have hh := Embedding.contact_value ((H i).outward.supporting (p i u.val))
    rw [he] at hh
    simp only [S,Function.comp_apply,F,show unit u.val = u.val from by simp [unit],
      inner_sub_left,hh]
  refine ⟨S, fun m => (hj m).comp (unit_bound n m)
    (fun _ _ hw => tube_sphere _ (unit_mem (annulus_ne hw))), hv, ?_⟩
  intro i u
  refine ⟨_,(H i).curvatures (p i u.val),?_⟩
  have hr := ((H i).radii (p i u.val)).translate (R i).z
  rw [he] at hr
  rw [funext (hv i)]
  exact hr

theorem radius_floor (hK : IsCompact K) (hp : ∀ κ ∈ K, ∀ j, 0 < κ j) :
    ∃ b > 0, ∀ κ ∈ K, ∀ j, b ≤ (κ j)⁻¹ := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  refine ⟨(|M|+1)⁻¹,by positivity,?_⟩
  intro κ hκ j
  have hu : κ j ≤ |M|+1 := (le_abs_self _).trans ((norm_le_pi_norm κ j).trans
    ((hM κ hκ).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))))
  simpa only [one_div] using one_div_le_one_div_of_le (hp κ hκ j) hu

/-- Uniform initial estimates for the support equation. -/
theorem initial_bounds (hk : 0 < k) (hkn : k ≤ n) : InitialBounds n k := by
  intro δ D hδ hD K hK hp B
  by_cases hn : K.Nonempty
  · obtain ⟨d,hd,hl⟩ := cone_lower (hk.trans_le hkn) hK hp hn
    obtain ⟨b,hb,hb'⟩ := radius_floor hK hp
    let P : Bounds := ⟨1,δ,D,0,0,0,zero_lt_one,hδ,hD,le_rfl,le_rfl,le_rfl⟩
    let I := {Z : Slice n // Initial k Z δ D K B}
    let R := fun i : I => (initial_chart (P := P) i.prop).some
    obtain ⟨S,hS,hv,hr⟩ := graph_supports (W := fun i : I => i.val)
      (fun i => i.prop) R hd hl
    have hs (i : I) : Newton.Smooth (S i) :=
      fun u => (hS 0).smooth i _ (mem_annulus u)
    have hF : JetBound (annulus n) (fun i => initialSpeed k (S i)) 3 := by
      apply speed_bound (hS 5) hkn hK hp
      intro i u
      obtain ⟨κ,hκ,he⟩ := hr i u
      exact ⟨κ,hκ,Newton.density_eq k (hs i) he⟩
    obtain ⟨C,hC,hC'⟩ := (hS 5).uniform
    obtain ⟨A,_,hA⟩ := hF.uniform
    refine ⟨min (2*δ) b, max C A, lt_min (mul_pos zero_lt_two hδ) hb,
      lt_max_of_lt_left (zero_lt_one.trans_le hC),?_⟩
    intro Z hZ
    let i : I := ⟨Z,hZ⟩
    refine ⟨(R i).z,S i,initialSpeed k (S i), hv i,?_,?_,initialSpeed_apply _ _,
      (hS 0).smooth i,hF.smooth i,?_,?_⟩
    · intro u
      rw [hv]
      exact (min_le_left _ _).trans (((R i).bounds u).1.trans
        (height_lower _ _ (R i).radial u))
    · intro u v ho
      obtain ⟨κ,hκ,he⟩ := hr i u
      exact (min_le_right _ _).trans (form_lower (hs i) he (hb' κ hκ) v ho)
    · exact fun m hm x hx => (hC' m hm i x hx).trans (le_max_left _ _)
    · exact fun m hm x hx => (hA m hm i x hx).trans (le_max_right _ _)
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro Z hZ
    exact (hn ⟨_,hZ.curvatures (directions_nonempty _).some⟩).elim

end ChristoffelMinkowski.LabelFlow
