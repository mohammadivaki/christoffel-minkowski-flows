module

public import ChristoffelMinkowski.Embedding
public import ChristoffelMinkowski.Centroid
public import ChristoffelMinkowski.Divergence
public import ChristoffelMinkowski.Gauss

/-!
# The last step of Theorem 1.1

The existence of a smooth flow on the whole half-line, the geometric
identities, compactness in a space of smooth supports and the cited
uniqueness theorem up to translation enter as hypotheses.
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski.Spherical

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ}

/-- The map X describes the hypersurface and D its velocity. The states
x and z represent the support functions before and after subtraction of
the centroid. The compact set K is the closure of the translated orbit.
At time zero we use differentiable extensions to an open interval. -/
structure GlobalFlow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (φ : Ambient n → ℝ) where
  S : E →L[ℝ] C(Directions n, ℝ)
  P : E → C(Directions n, ℝ)
  x : ℝ → E
  z : ℝ → E
  J : E → Set (Ambient n)
  X : ℝ → C(Directions n, Ambient n)
  D : ℝ → Directions n → Ambient n
  ν : ℝ → Directions n → Directions n
  κ : ℝ → Directions n → Fin n → ℝ
  regular : ∀ t, 0 ≤ t → Embedding.RegularAt X D t
  outward : ∀ t, 0 ≤ t → Embedding.Outward (X t) (ν t)
  radii : ∀ t, 0 ≤ t → ∀ y, PrincipalRadii (Embedding.support (X t)) (ν t y)
    (fun i => (κ t y i)⁻¹)
  normal : ∀ t, 0 ≤ t → ∀ y, D t y =
    (multiplier (area n) k (P (x t)) (fun u => φ u.val) *
      φ (ν t y).val ^ (-(1 : ℝ) / k) - curvatureSpeed k (κ t y)) • (ν t y).val
  path : ∀ t, 0 ≤ t → DifferentiableAt ℝ x t
  represented : ∀ r, 0 ≤ r → S (x r) = Embedding.support (X r)
  scale : ∀ t, 0 ≤ t → ∀ a : ℝ, 0 < a → P (a • x t) = a ^ k • P (x t)
  linearization : ∀ t, 0 ≤ t → ∃ L, HasFDerivAt P L (x t) ∧ Nonempty (NewtonTensor S L)
  invariant : ∀ y w, S y - S w ∈ (linear n).range → P y = P w
  original : ∀ t, 0 ≤ t → IsCompact (J (x t)) ∧ (interior (J (x t))).Nonempty ∧
    Support.IsSupport (J (x t)) (S (x t))
  centered : ∀ t, 0 ≤ t → J (z t) = (fun v => v - centroid (J (x t))) '' J (x t)
  K : Set E
  closure_eq : K = closure (z '' Ici 0)
  compact : IsCompact K
  continuous : ContinuousOn P K
  centroid_continuous : ContinuousOn (fun y => centroid (J y)) K
  bodies : ∀ y ∈ K, IsCompact (J y) ∧ (interior (J y)).Nonempty ∧ Support.IsSupport (J y) (S y)
  faithful : InjOn S K
  afj : ∀ y ∈ K, ∀ w ∈ K, P y = P w → ∃ c : Ambient n, J w = (fun v => v + c) '' J y
  B : E → WeakLimit.Support (Ambient n) n
  values : ∀ y ∈ K, ∀ u, S y u = (B y).s u.val
  density : ∀ y ∈ K, ∀ u, P y u = pk k ((B y).radii u)
  strict : ∀ y ∈ K, (B y).Strict

namespace GlobalFlow
variable (F : GlobalFlow E k φ)

theorem mem {t : ℝ} (ht : 0 ≤ t) : F.z t ∈ F.K := by
  rw [F.closure_eq]
  exact subset_closure (mem_image_of_mem _ ht)

theorem center {y : E} (hy : y ∈ F.K) : centroid (F.J y) = 0 := by
  have hc := F.compact.isClosed.isClosed_eq F.centroid_continuous
    (continuousOn_const (c := (0 : Ambient n)))
  have hs : F.z '' Ici 0 ⊆ {w | w ∈ F.K ∧ centroid (F.J w) = 0} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨F.mem ht, ?_⟩
    rw [F.centered t ht]
    exact centroid_sub_centroid (F.original t ht).1 (F.original t ht).2.1
  rw [F.closure_eq] at hy
  exact (closure_minimal hs hc hy).2

theorem unique : InjOn F.P F.K := by
  refine injOn_of_centroid (body := F.J) (fun y hy => (F.bodies y hy).1)
    (fun y hy => (F.bodies y hy).2.1) (fun _ hy => F.center hy) ?_ F.afj
  apply injOn_body_of_support (S := fun y => ⇑(F.S y)) (fun y hy => (F.bodies y hy).2.2)
  exact fun _ hy _ hw he => F.faithful hy hw (DFunLike.coe_injective he)

theorem translated {t : ℝ} (ht : 0 ≤ t) (u : Directions n) :
    F.S (F.z t) u = F.S (F.x t) u - ⟪centroid (F.J (F.x t)), u.val⟫ := by
  have hz := (F.bodies _ (F.mem ht)).2.2
  rw [F.centered t ht] at hz
  exact (hz u).unique (support_sub_centroid (F.original t ht).2.2 u)

theorem translate (t : ℝ) (ht : 0 ≤ t) :
    F.S (F.z t) - F.S (F.x t) ∈ (linear n).range := by
  refine ⟨-centroid (F.J (F.x t)), ?_⟩
  ext u
  change ⟪-centroid (F.J (F.x t)), u.val⟫ = F.S (F.z t) u - F.S (F.x t) u
  rw [inner_neg_left, F.translated ht]
  ring

theorem uncentered (t : ℝ) (ht : 0 ≤ t) :
    Prescribed k (Embedding.support (F.X t)) (F.P (F.x t)) := by
  have hz : Prescribed k (F.S (F.z t)) (F.P (F.z t)) := by
    rw [funext (F.values _ (F.mem ht))]
    exact fun u => ⟨_, ⟨F.strict _ (F.mem ht) u, (F.B (F.z t)).principal u⟩,
      (F.density _ (F.mem ht) u).symm⟩
  rw [← F.represented t ht, ← F.invariant _ _ (F.translate t ht)]
  have he : ⇑(F.S (F.x t)) = fun u : Directions n =>
      F.S (F.z t) u - ⟪-centroid (F.J (F.x t)), u.val⟫ := by
    funext u
    rw [inner_neg_left, F.translated ht]
    ring
  rw [he]
  exact hz.translate _

theorem motion (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (t : ℝ) (ht : 0 ≤ t) :
    FlowAt (area n) k (fun u => φ u.val) F.S F.P F.x t := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hφ : Positive (fun u : Directions n => φ u.val) :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hd.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  obtain ⟨L, hL, ⟨N⟩⟩ := F.linearization t ht
  exact Embedding.flowAt_of_embedding hkn hφ (F.regular t ht) (F.outward t ht)
    (F.uncentered t ht) (F.radii t ht) (F.normal t ht) (F.path t ht)
    ht F.represented (F.scale t ht) ⟨L, hL, N.symmetricVariation⟩

def toCompactFlow (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ) :
    CompactFlow E k φ where
  S := F.S
  P := F.P
  x := F.x
  z := F.z
  motion := F.motion hkn hd
  translate := F.translate
  invariant := F.invariant
  K := F.K
  compact := F.compact
  mem _ ht := F.mem ht
  continuous := F.continuous
  unique := F.unique
  B := F.B
  values := F.values
  density := F.density
  strict := F.strict

/-- The Gauss parametrization describes exactly the translated hypersurface.
Only the supporting property and the derivative of the support function
at contact are needed for this identification. -/
theorem centered_image (t : ℝ) (ht : 0 ≤ t) :
    range (fun y => F.X t y - centroid (F.J (F.x t))) =
    range (fun u : Directions n => (F.B (F.z t)).gauss u.val) := by
  have : Nonempty (Directions n) := directions_nonempty _
  let M := range (F.X t)
  let c := centroid (F.J (F.x t))
  have hs : Support.IsSupport M (F.S (F.x t)) := by
    rw [F.represented t ht]
    intro u
    rw [show M = range (F.X t) from rfl, ← Set.range_comp]
    exact Embedding.support_max (F.X t) u
  have hS : Support.IsSupport ((fun v => v - c) '' M)
      (fun u => (F.B (F.z t)).s u.val) := by
    have he (u : Directions n) : (F.B (F.z t)).s u.val = F.S (F.x t) u - ⟪c, u.val⟫ :=
      (F.values _ (F.mem ht) u).symm.trans (F.translated ht u)
    rw [funext he]
    exact hs.translate c
  apply Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    refine ⟨F.ν t y, Eq.symm ((F.B (F.z t)).eq_gauss hS
      ⟨_, mem_range_self y, rfl⟩ _ ?_)⟩
    rw [inner_sub_left, ← F.values _ (F.mem ht), F.translated ht, F.represented t ht,
      Embedding.contact_value ((F.outward t ht).supporting y)]
  · rintro _ ⟨u, rfl⟩
    obtain ⟨v, ⟨y, rfl⟩, he⟩ := (F.B (F.z t)).gauss_mem hS u
    exact ⟨y, he⟩

/-- Smooth convergence in Gauss parametrization, with the scale in (6.6).
The derivatives are those of the displayed smooth extensions to Euclidean space. -/
theorem convergence (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hreg : ∀ m : ℕ, ContinuousOn
      (fun p : E × Ambient n => iteratedFDeriv ℝ m (F.B p.1).s p.2)
      (F.K ×ˢ Metric.sphere (0 : Ambient n) 1)) :
    (∀ t, 0 ≤ t → range (fun y => F.X t y - centroid (F.J (F.x t))) =
      range (fun u : Directions n => (F.B (F.z t)).gauss u.val)) ∧
    ∃ y ∈ F.K, centroid (F.J y) = 0 ∧ Tendsto F.z atTop (𝓝 y) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (F.B (F.z t)).gauss)
        (iteratedFDeriv ℝ m (F.B y).gauss) atTop (Metric.sphere (0 : Ambient n) 1)) ∧
      ∃ γ : ℝ, 0 < γ ∧
        γ = pairing (area n) (F.S (F.x 0)) (F.P (F.x 0)) /
          pairing (area n) (F.S y) (fun u => φ u.val) ∧
        Prescribed k (F.S y) (fun u => γ * φ u.val) ∧
        Prescribed k (fun u => γ ^ (-(1 : ℝ) / k) * F.S y u) (fun u => φ u.val) := by
  let G := F.toCompactFlow hkn hd
  obtain ⟨y, hy, ht, hg, _⟩ := G.gauss_limit hk hkn hd hreg
  obtain ⟨w, hw, hw', γ, hγ, he, hp, _⟩ := G.limit hk hkn hd
  obtain rfl := tendsto_nhds_unique ht hw'
  have hsol : Prescribed k (F.S y) (fun u => γ * φ u.val) := by
    rw [funext (F.values _ hy)]
    exact fun u => ⟨_, ⟨F.strict _ hy u, (F.B y).principal u⟩,
      (F.density _ hy u).symm.trans (hp u)⟩
  exact ⟨F.centered_image, y, hy, F.center hy, ht, hg, γ, hγ, he, hsol, hsol.normalize hk hγ⟩

end GlobalFlow


end ChristoffelMinkowski.Spherical
