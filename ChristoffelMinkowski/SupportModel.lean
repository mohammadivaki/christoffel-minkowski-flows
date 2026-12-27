module

public import ChristoffelMinkowski.SmoothSpace
public import ChristoffelMinkowski.DifferentiableDensity
public import ChristoffelMinkowski.DensityScale

/-!
# The support function space and the variation in Lemma 4.1

The norm controls two derivatives. The density is computed in the ambient
space without choosing a continuous principal frame. After differentiating
we can evaluate the derivative at any one direction in a principal frame.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical.Space
open Newton

variable {n k : ℕ}

set_option maxHeartbeats 800000 in
theorem differentiable_density (n k : ℕ) :
    family (fun y : Space n => density k (extend (S n y))) :=
  family.density_family (s := fun y : Space n => extend (S n y))
    ⟨_, (S n).contDiff, fun y u => (extend_dir (S n y) u).symm⟩
    ⟨_, (first n).contDiff, first_apply⟩
    ⟨_, (second n).contDiff, second_apply⟩ k

def P (n k : ℕ) := (differentiable_density n k).choose

theorem contDiff_P (n k : ℕ) : ContDiff ℝ ∞ (P n k) :=
  (differentiable_density n k).choose_spec.1

theorem differentiable_P (n k : ℕ) : Differentiable ℝ (P n k) :=
  (contDiff_P n k).differentiable (by simp)

theorem P_apply (y : Space n) (u : Directions n) :
    P n k y u = density k (extend (S n y)) u :=
  (differentiable_density n k).choose_spec.2 y u

theorem prescribed (y : Space n) (p : Directions n → ℝ)
    (h : Prescribed k (S n y) p) : ⇑(P n k y) = p := by
  funext u
  obtain ⟨r, hr, he⟩ := h u
  rw [P_apply, ← he]
  exact density_eq k (smooth y) (by simpa only [extend_dir] using hr)

theorem invariant (y : Space n) (c : Ambient n) : P n k (y + L n c) = P n k y := by
  ext u
  rw [P_apply, P_apply, map_add, restrict]
  exact density_extend_add_linear k (smooth y) c u

theorem homogeneous (y : Space n) (a : ℝ) : P n k (a • y) = a ^ k • P n k y := by
  ext u
  rw [P_apply, map_smul, smul_apply, smul_eq_mul, P_apply]
  exact density_extend_smul k (smooth y) a u

/-- A translation into the interior allows the use of the Newton formulas
for a positive support. Translation does not change the area density. -/
theorem translated_support (y : Space n) (hp : ∃ p, Prescribed k (S n y) p)
    {c : Ambient n} (hc : ∀ u : Directions n, 0 < S n y u - ⟪c, u.val⟫) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.s = extend (S n (y + L n (-c))) := by
  obtain ⟨p, hp⟩ := hp
  let z := y + L n (-c)
  have he (u : Directions n) : S n z u = S n y u - ⟪c, u.val⟫ := by
    simp only [z, map_add, restrict, add_apply]
    change S n y u + ⟪-c, u.val⟫ = _
    rw [inner_neg_left, sub_eq_add_neg]
  have hr : Prescribed k (S n z) p := by
    rw [funext he]
    exact hp.translate c
  choose r h _ using hr
  exact ⟨{ s := extend (S n z)
           smooth := smooth z
           positive := fun u => by rw [extend_dir, he]; exact hc u
           radii := fun u => r u ∘ Tuple.sort (r u)
           ordered := fun u => Tuple.monotone_sort _
           principal := fun u => by
             simp only [extend_dir]
             exact ((h u).reorder (Tuple.sort _)).2 }, rfl⟩

theorem deriv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → C(Directions n, ℝ)} {y : E} (h : DifferentiableAt ℝ f y)
    (w : E) (u : Directions n) :
    HasDerivAt (fun t : ℝ => f (y + t • w) u) (fderiv ℝ f y w u) 0 := by
  have ha : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add y)
  have hb : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using h.hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => f (y + t • w)) (fderiv ℝ f y w) 0 :=
    hb.comp_hasDerivAt 0 ha
  exact (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt 0 hc

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem derivative (l : ℕ) {y : Space n} {B : WeakLimit.Support (Ambient n) n}
    {c : Ambient n} (he : B.s = extend (S n (y + L n c))) (w : Space n) (u : Directions n) :
    fderiv ℝ (P n (l+1)) y w u = operator B l (extend (S n w)) u := by
  apply (deriv_eval (differentiable_P n (l+1) y) w u).unique
  apply (density_derivative B l (smooth w) u).congr_of_eventuallyEq
  filter_upwards with t
  rw [← invariant (y + t • w) c, add_right_comm, P_apply, he, map_add (S n) (y + L n c), map_smul,
    extend_add, extend_smul]
  rfl

/-- The functions on the sphere with smooth homogeneous extensions of
degree one, equipped with the norm of order two. -/
def model (n k : ℕ) (hk : 0 < k) : SupportSpace (Space n) n k where
  S := S n
  L := L n
  restrict := restrict
  injective := injective n
  norm_bound := norm_bound
  P := P n k
  continuous := (differentiable_P n k).continuous
  invariant := invariant
  homogeneous := fun y a _ => homogeneous y a
  prescribed := prescribed
  lift := lift
  newton := by
    intro y hp hi
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨c, hc⟩ := hi
    obtain ⟨B, he⟩ := translated_support y hp hc
    exact ⟨_, (differentiable_P n (l+1) y).hasFDerivAt,
      newton_from_operator _ _ B l smooth (derivative l he)⟩

end ChristoffelMinkowski.Spherical.Space

