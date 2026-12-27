module

public import ChristoffelMinkowski.BellmanEllipticity

/-!
# The affine supporting planes in Lemma 6.2(i)

At each point we use every Hessian whose shape operator belongs to
the pinched cone. Euler's identity turns a tangent plane into the
differential of the speed acting on an arbitrary shape matrix.
Its uniform norm bound ensures the lower finiteness of the infimum.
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


variable {l L U : ℝ} {I J : Set ℝ} {A B : Mat n}

def slope (k : ℕ) (W : ℝ → Slice n) (z : Ambient n) (t : ℝ)
    (e : Basis n) (y : Directions n) (B : Mat n) : Mat n →ₗ[ℝ] ℝ :=
  -((fderiv ℝ (matrixSpeed k) (chartShape W z t e y 0 B)).comp
    (chartLeading W z t e y)).toLinearMap

theorem affine (hk : 0 < k) (hkn : k ≤ n) (hB : chartShape W z t e y 0 B ∈ cone P.ε n)
    (A : Mat n) :
    matrixSpeed k (chartShape W z t e y 0 B) + slope k W z t e y B (A-B) =
    fderiv ℝ (matrixSpeed k) (chartShape W z t e y 0 B) (chartShape W z t e y 0 A) := by
  let D := fderiv ℝ (matrixSpeed k) (chartShape W z t e y 0 B)
  have he := congrArg D (chartShape_sub W z t e y A B)
  rw [map_sub,map_neg] at he
  change _ + -D (chartLeading W z t e y (A-B)) = D _
  rw [← he,← euler hk hkn hB]
  change D _ + (D _ - D _) = D _
  abel

def planes (hk : 0 < k) (hkn : k ≤ n) (g : Geometry k φ P W z t)
    (b : Bounds n k P.ε l L) (he : ∀ y, Newton.Frame y.val (e y)) :
    Planes n (lower P l) (upper P L) where
  admissible y := {A | chartShape W z t e y 0 A ∈ cone P.ε n}
  nonempty y := ⟨_,(g.center (he y)).1⟩
  value y A := matrixSpeed k (chartShape W z t e y 0 A)
  slope := slope k W z t e
  supporting := by
    intro y A hA B hB
    rw [affine (P := P) hk hkn hB]
    exact supporting hk hkn hB hA
  lower := by
    intro y A
    refine ⟨-(normBound n L * ‖chartShape W z t e y 0 A‖),fun B hB => ?_⟩
    rw [affine (P := P) hk hkn hB]
    exact (abs_le.mp (b.derivative hB _)).1
  elliptic := by
    intro y B hB q
    have hh := g.elliptic b (he y) hB q ⟨le_rfl,le_max_left _ _⟩
    rw [one_mul] at hh
    change - -_ ∈ _
    rw [neg_neg]
    exact hh


theorem chartHessian_zero (h : ∀ s ∈ I, Regular W z s) (ht : t ∈ I)
    (he : Newton.Frame y.val (e y)) :
    SpatialHessian (graph h) (map e) t y = chartHessian W z t e y 0 := by
  funext i j
  exact hessian he (radiallyConstant h) ht 0 i j

theorem admissible (hk : 0 < k) (hkn : k ≤ n) (g : Geometry k φ P W z t)
    (b : Bounds n k P.ε l L) (he : ∀ y, Newton.Frame y.val (e y))
    (h : ∀ s ∈ I, Regular W z s) (ht : t ∈ I) (y : Directions n) :
    SpatialHessian (graph h) (map e) t y ∈ (planes hk hkn g b he).admissible y := by
  rw [chartHessian_zero h ht (he y)]
  exact (g.center (he y)).1

theorem curvature (hk : 0 < k) (hkn : k ≤ n) (g : Geometry k φ P W z t)
    (b : Bounds n k P.ε l L) (he : ∀ y, Newton.Frame y.val (e y))
    (h : ∀ s ∈ I, Regular W z s) (ht : t ∈ I) (y : Directions n) :
    (planes hk hkn g b he).value y (SpatialHessian (graph h) (map e) t y) =
      (graph h).F k t y := by
  rw [chartHessian_zero h ht (he y)]
  exact (g.center (he y)).2

theorem equation (hk : 0 < k) (hkn : k ≤ n) (g : Geometry k φ P W z t)
    (b : Bounds n k P.ε l L) (he : ∀ y, Newton.Frame y.val (e y))
    (h : ∀ s ∈ I, Regular W z s) (ht : t ∈ I) (y : Directions n) :
    (planes hk hkn g b he).bellman.op y (SpatialHessian (graph h) (map e) t y) =
      (graph h).F k t y :=
  ((planes hk hkn g b he).agrees y _ (admissible hk hkn g b he h ht y)).trans
    (curvature hk hkn g b he h ht y)

/-- We extend the family to all real times by fixing a reference time in I. -/
def family (hk : 0 < k) (hkn : k ≤ n) (hI : I.Nonempty)
    (g : ∀ s ∈ I, Geometry k φ P W z s) (b : Bounds n k P.ε l L)
    (he : ∀ y, Newton.Frame y.val (e y)) (s : ℝ) : Planes n (lower P l) (upper P L) := by
  classical
  exact if hs : s ∈ I then planes hk hkn (g s hs) b he else
    planes hk hkn (g hI.choose hI.choose_spec) b he

theorem family_at (hk : 0 < k) (hkn : k ≤ n) (hI : I.Nonempty)
    (g : ∀ s ∈ I, Geometry k φ P W z s) (b : Bounds n k P.ε l L)
    (he : ∀ y, Newton.Frame y.val (e y)) (ht : t ∈ I) :
    family hk hkn hI g b he t = planes hk hkn (g t ht) b he := by
  rw [family,dite_eq_left ht]

theorem exists_planes (hk : 0 < k) (hkn : k ≤ n) (hI : I.Nonempty)
    (d : Data k φ P W J U) (hi : I ⊆ J)
    (hz : ∀ s ∈ I, closedBall z (2 * P.δ) ⊆ body (W s)) (h : ∀ s ∈ I, Regular W z s)
    (b : Bounds n k P.ε l L) (he : ∀ y, Newton.Frame y.val (e y)) :
    ∃ p : ℝ → Planes n (lower P l) (upper P L),
      (∀ s ∈ I, ∀ y, SpatialHessian (graph h) (map e) s y ∈ (p s).admissible y) ∧
      (∀ s ∈ I, ∀ y, (p s).value y (SpatialHessian (graph h) (map e) s y) =
        (graph h).F k s y) ∧
      (∀ s ∈ I, ∀ y, (p s).bellman.op y (SpatialHessian (graph h) (map e) s y) =
        (graph h).F k s y) := by
  have g (s) (hs : s ∈ I) := geometry_of_data d (hi hs) (hz s hs) (h s hs)
  refine ⟨family hk hkn hI g b he,fun s hs y => ?_,fun s hs y => ?_,fun s hs y => ?_⟩
  · rw [family_at hk hkn hI g b he hs]
    exact admissible hk hkn _ b he h hs y
  · rw [family_at hk hkn hI g b he hs]
    exact curvature hk hkn _ b he h hs y
  · rw [family_at hk hkn hI g b he hs]
    exact equation hk hkn _ b he h hs y

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
