# Christoffel–Minkowski flows

This repository contains a Lean 4 formalization of [Christoffel–Minkowski flows](https://doi.org/10.1090/tran/8683) by Paul Bryan, Mohammad N. Ivaki and Julian Scheuer, *Trans. Amer. Math. Soc.* **376** (2023), 2373–2393 ([arXiv:2005.14680](https://arxiv.org/abs/2005.14680)).

- [**Theorem 1.1**](ChristoffelMinkowski/PaperResult.lean) proves global existence and uniqueness for (1.4) and smooth convergence after centering, with the normalization in (6.6). The flow preserves $W_{n-k}$ for $1\le k\le n$.
- [**Corollary 1.2**](ChristoffelMinkowski/Statements.lean) gives a smooth, strictly convex solution of (1.1) under the weak inequality in (1.3) for $1\le k<n$. The [area measure formulation](ChristoffelMinkowski/PaperCorollary.lean) gives uniqueness up to translation.

[Comments on the paper](#comments-on-the-paper) · [Build and verification](#build-and-verification) · [Source correspondence](#source-correspondence)

## Comments on the paper

### Theorem 1.1 and the normalization in (6.6)

Page 2376 defines $p_k$ as the elementary symmetric sum of degree $k$ in the principal radii. Lean uses this convention in [`pk`](ChristoffelMinkowski/Radii.lean). Write $p_k[s]=p_k(\bar\nabla^2s+s\bar g)$ and let $s_0$ and $\tilde s_\infty$ denote the support functions of the initial body and the centered limit. Lemma 4.1 and (6.6) give

$$
p_k[\tilde s_\infty]=\gamma\varphi,
$$

$$
\gamma=\frac{\displaystyle\int_{\mathbb{S}^n}s_0\thinspace p_k[s_0]\thinspace d\omega}
{\displaystyle\int_{\mathbb{S}^n}\tilde s_\infty\thinspace \varphi\thinspace d\omega}.
$$

Thus the centered limit solves (1.1) exactly when $\gamma=1$. In general, [dilating the limit](ChristoffelMinkowski/PaperDilation.lean) by $\gamma^{-1/k}$ gives a solution of (1.1). For example, when $n=2$, $k=1$ and $\varphi=1$, the [unit sphere](ChristoffelMinkowski/Supplement/StationaryEmbedding.lean) is stationary with $p_1=2$. In this case the solution of (1.1) has radius $1/2$.

### Area measures and the comparisons in Lemmas 4.2 and 4.3

For a ball of radius $R$, the sum $p_j$ equals $\binom{n}{j}R^j$. With this definition of $p_j$, the area measure formula on p. 2376 requires the factor $1/\binom{n}{j}$ for $j=n-i$. With the Steiner formula and first variation on p. 2375, [SmoothArea](ChristoffelMinkowski/SmoothArea.lean) and [PaperArea](ChristoffelMinkowski/PaperArea.lean) prove

$$
dS_{n-k}(K)=\frac{p_k[s_K]}{\binom{n}{k}}\thinspace d\omega,
$$

$$
\int_{\mathbb{S}^n}s_K p_k[s_K]\thinspace d\omega=(n+1)\binom{n}{k}W_{n-k}(K).
$$

Let $\tilde s$ be the support function with the centroid as origin. Write $a=\min\tilde s$, $b=\max\tilde s$ and $p_j=p_j[\tilde s]$. The [mixed-volume comparison](ChristoffelMinkowski/MixedComparison.lean) in Lemma 4.2 reads

$$
\frac{1}{|\mathbb{S}^n|}\int_{\mathbb{S}^n}\tilde s p_k\thinspace d\omega
\le \binom{n}{k}b^{k+1}.
$$

The bounds in Lemma 4.3 follow by taking $j=k-1$ and $j=k$ in the inequalities

$$
\binom{n}{j}a^j
\le \frac{1}{|\mathbb{S}^n|}\int_{\mathbb{S}^n}p_j\thinspace d\omega
\le \binom{n}{j}b^j.
$$

### The difference quotient in Lemma 6.2

In a fixed coordinate chart set $\xi_0=\xi$ and $\xi_1=\xi+\tau e_\ell$, with $\tau\ne 0$. Write $q_i=q(t,\xi_i)$ for any function $q$ and $\delta_\tau q=(q_1-q_0)/\tau$. At the two points, (6.1) reads

$$
\partial_t\rho_i=v_i\bigl(\mu(t)f_i-F_i\bigr),
$$

where $f_i=f(\nu_i)$ and $F_i=F(A_i)$. The multiplier $\mu(t)$ is independent of $\xi$. Subtracting these equations and dividing by $\tau$, we obtain

$$
\partial_t\delta_\tau\rho
=\mu(t)\delta_\tau(vf)-\delta_\tau(vF).
$$

In the last display on p. 2387 a single $v$ appears outside the difference. Since $v^2=1+\rho^{-2}|\bar\nabla\rho|^2$, its values at the two points can differ. In particular,

$$
\delta_\tau(vF)=\frac{v_1 F_1-v_0 F_0}{\tau}.
$$

The same formula holds with $f$ in place of $F$. The first calculation on p. 2388 uses both values of $v$. Differentiating the first factor of the product $vF$ accounts for the term containing $\partial_{\xi_\ell}v$. See [`Regularity.SegmentData.quotient` and `Regularity.difference_equation`](ChristoffelMinkowski/Regularity.lean).

### Smooth convergence and the choice of parameters

The proof at the end of §6 identifies all subsequential limits up to translation. The centroid fixes the translation. [StrictTheorem.lean](ChristoffelMinkowski/StrictTheorem.lean) proves smooth convergence in the inverse Gauss parametrization. The additional argument in [FixedLabels.lean](ChristoffelMinkowski/FixedLabels.lean) uses decay of the normal speed to prove smooth convergence with the original labels in (1.4).

### The strict and weak cases

[VerifyStrict.lean](VerifyStrict.lean) checks that Theorem 1.1 is independent of the constant rank theorem and the approximation argument in §7. For Corollary 1.2, [GuanMaFullRank.lean](ChristoffelMinkowski/GuanMaFullRank.lean) proves the required full-rank conclusion by applying the maximum principle to the least principal radius. A related proof on the round sphere appears in [crt-viscosity](https://github.com/mohammadivaki/crt-viscosity/blob/dfad9419f3cc04437d1ce74f7dae66f433162b10/CrtViscosity/Applications/SpaceformApps.lean#L289).

## Build and verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```bash
lake exe cache get
lake build ChristoffelMinkowski ChristoffelMinkowski.Supplement
lake env lean Verify.lean
lake env lean VerifyStrict.lean
lake env lean VerifySupplement.lean
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins mathlib. The bundled [PaperLib and TauCeti sources](Vendor/README.md) retain their upstream licenses. See [formalization.yaml](formalization.yaml) for the paper and theorem metadata.

The [main audit](Verify.lean) checks 6,719 theorem declarations across 537 modules. The [supplementary audit](VerifySupplement.lean) checks 155 declarations across 11 modules. The 73,726 lines of Lean source contain no `sorry`, `admit` or custom axioms. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

For an independent check, run `python3 VerifyExport.py` after building. The [script](VerifyExport.py) exports selected theorems with their dependencies and replays them using six checkers in the pinned toolchain.

The formalization was developed with AI assistance. Lean verifies the stated theorems. The comments above explain how their hypotheses and conclusions correspond to the published paper.

## Source correspondence

The numbering follows the published version. [ChristoffelMinkowski.lean](ChristoffelMinkowski.lean) imports the main results. The declarations below belong to the namespace `ChristoffelMinkowski` unless otherwise indicated.

<details>
<summary>Main declarations and hypotheses</summary>

- [Theorem 1.1](ChristoffelMinkowski/PaperResult.lean). Global existence and uniqueness for (1.4), preservation of $W_{n-k}$ and smooth convergence with (6.6), $1\le k\le n$. `Paper.theorem_1_1_normalized`, `Paper.existsUnique_equation`.
- [Corollary 1.2](ChristoffelMinkowski/Statements.lean). Smooth, strictly convex solution of (1.1) under the weak inequality in (1.3), $1\le k<n$. `Paper.corollary_1_2`.
- [Corollary 1.2, area measures](ChristoffelMinkowski/PaperCorollary.lean). Uniqueness after centering and regularity of every convex body with the prescribed area measure. `Paper.corollary_1_2_centered`, `Paper.corollary_1_2_measure`.

The types of the theorems specify their mathematical hypotheses. To read them in Lean, open the project and run the following commands in a Lean file.

~~~lean
import ChristoffelMinkowski
open ChristoffelMinkowski
open Paper in
#print theorem_1_1_normalized
#print Paper.Flow
#print Paper.CenteredLimit
#print Paper.corollary_1_2

open Spherical in
#print InitialHypersurface
#print Spherical.Prescribed
~~~

</details>

<details>
<summary>Theorem 1.1 · The initial hypersurface, uniqueness and the limit in (6.6)</summary>

The datum $\varphi$ is smooth and positive and satisfies (1.2) and (1.3). The [radius form](ChristoffelMinkowski/PaperSphere.lean) on a unit tangent vector is the second derivative along the corresponding unit speed great circle plus the value of the function. [`InitialHypersurface`](ChristoffelMinkowski/InitialHypersurface.lean) expresses the assumption of a smooth embedding onto the boundary of a strictly convex body with positive definite second fundamental form. The equivalence with the support function formulation is proved in both directions. [InitialEmbedding](ChristoffelMinkowski/InitialEmbedding.lean) and [StrictInitial](ChristoffelMinkowski/StrictInitial.lean) construct the normal, the radial graph and the initial bounds.

[`Paper.Flow`](ChristoffelMinkowski/PaperMotion.lean) describes a classical solution of (1.4). The family of embeddings is the only unknown. It has a smooth extension in space and time near the sphere, up to $t=0$. The equation is imposed for $t\ge0$, with a right derivative at zero. Strict convexity with positive curvatures holds at each time. [PaperLift](ChristoffelMinkowski/PaperLift.lean) proves equivalence with the formulation in principal frames. [NormalMotion](ChristoffelMinkowski/NormalMotion.lean) derives (1.4) from (1.8). [SmoothMaximum](ChristoffelMinkowski/SmoothMaximum.lean) and [SupportRegularity](ChristoffelMinkowski/SupportRegularity.lean) prove smoothness of the homogeneous support along the motion.

[ConvexOpen](ChristoffelMinkowski/ConvexOpen.lean) proves that the strictly convex slices form an open set of times. [MotionInterval](ChristoffelMinkowski/MotionInterval.lean) applies Remark 3.3 at a possible first loss of convexity. Consequently [PaperConvexity](ChristoffelMinkowski/PaperConvexity.lean) requires a smooth competitor to satisfy the equation only at its strictly convex slices. With the prescribed initial embedding, strict convexity, immersion and injectivity follow at every later time. `Paper.Flow.unique_on` includes the finite endpoint even when the equation holds only on the half-open interval.

`Spherical.flow_uniqueness` compares the supports along the segment joining them. [FamilyVariation](ChristoffelMinkowski/FamilyVariation.lean) and [SegmentVariation](ChristoffelMinkowski/SegmentVariation.lean) use the symmetry in §4 to control the difference of multipliers by the uniform distance between supports. [SegmentComparison](ChristoffelMinkowski/SegmentComparison.lean) applies the maximum principle. [LabelUniqueness](ChristoffelMinkowski/LabelUniqueness.lean) then proves equality with the initial labels fixed.

[PaperConservation](ChristoffelMinkowski/PaperConservation.lean) identifies the quotient in (6.6) with preservation of $W_{n-k}$. In particular the volume is constant for $k=n$. [PaperDilation](ChristoffelMinkowski/PaperDilation.lean) proves that the centered limit solves (1.1) exactly when $\gamma=1$. The embeddings

<p align="center">$\displaystyle y\longmapsto\gamma^{-1/k}\bigl(x(t,y)-C(K_t)\bigr)$</p>

converge smoothly to an embedding with the prescribed density $\varphi$. The dilation is independent of time. The constant $\gamma$ in (6.6), the multiplier $\mu(t)$ in (1.4) and the exponential weight in Lemma 6.4 are separate quantities.

[PaperLimit](ChristoffelMinkowski/PaperLimit.lean) proves uniqueness of the pair consisting of the centered limit body and the coefficient in (6.6), even among solutions specified only by their area measures. Write $K_\varphi$ for the centered solution of (1.1) and $K_0$ for the initial body. Since $W_{n-k}$ is homogeneous of degree $k+1$, [PaperScale](ChristoffelMinkowski/PaperScale.lean) also identifies the coefficient by

<p align="center">$\displaystyle \gamma=\left(\frac{W_{n-k}(K_0)}{W_{n-k}(K_\varphi)}\right)^{k/(k+1)}.$</p>

For a stationary sphere of radius $a$ and constant datum $b>0$, [Round.scale_eq](ChristoffelMinkowski/Supplement/Round.lean) computes $\gamma=\binom{n}{k} a^k/b$. For $n=2$, $k=1$, $\varphi=1$ the unit inclusion has $p_1=2$, zero normal velocity and zero centroid. Its limit has radius one. The solution with the prescribed density has radius $1/2$. The [supplement](ChristoffelMinkowski/Supplement/StationaryEmbedding.lean) verifies the hypotheses and the normal motion, and excludes an unscaled limit for the supports, the original labels and the inverse Gauss parametrization. The theorem `StationaryEmbedding.unscaled_statement_false` proves the incompatibility of uniqueness of the motion with even pointwise convergence to a solution for the unchanged datum in this example. The example uses no local existence or uniqueness hypothesis.

</details>

<details>
<summary>§1 · Mixed volumes, area measures and solvability</summary>

- [§1, quermassintegrals](ChristoffelMinkowski/Quermass.lean). First variation and the representation by area measures. `Introduction.parallel_volume_derivative`, `Introduction.quermass_measure`.
- [Eq. (1.5)](ChristoffelMinkowski/MixedMinimum.lean). Mixed-volume inequality and equality up to homothety. Prescribed area measures determine a body up to translation. `Introduction.minimum_1_5`, `Introduction.solution_translate`.
- [Eqs. (1.6)–(1.7)](ChristoffelMinkowski/SurfaceMeasure.lean). Necessary and sufficient conditions for the classical Minkowski problem. `Introduction.minkowski_iff`.
- [§1, Zhang’s theorem](ChristoffelMinkowski/Zhang.lean). Openness of the set of realizable even data in the Hölder topology. `Zhang.zhang_6_8`.
- [§1, condition (2)](ChristoffelMinkowski/Nonnecessity.lean). An example showing that the weak convexity assumption is not necessary. `Paper.guan_ma_not_necessary`.

[QuermassSteiner](ChristoffelMinkowski/QuermassSteiner.lean), [QuermassSurface](ChristoffelMinkowski/QuermassSurface.lean) and [Quermass](ChristoffelMinkowski/Quermass.lean) treat the Steiner formula, surface area, first variation and the representation by area measures. [MixedMinimum](ChristoffelMinkowski/MixedMinimum.lean) proves (1.5) and the characterization of equality for $0\le i < n$. This is the uniqueness up to translation used in [AreaUniqueness](ChristoffelMinkowski/AreaUniqueness.lean) after (6.6).

For a finite Borel measure, [SurfaceNormalize](ChristoffelMinkowski/SurfaceNormalize.lean) justifies the restriction of the minimization to $\mathcal{K}'$. [SurfaceNecessity](ChristoffelMinkowski/SurfaceNecessity.lean) proves (1.6) and (1.7) for every area measure in the range $0\le i < n$. For $i=0$, [SurfaceCompact](ChristoffelMinkowski/SurfaceCompact.lean), [SurfaceVariation](ChristoffelMinkowski/SurfaceVariation.lean) and [SurfaceMeasure](ChristoffelMinkowski/SurfaceMeasure.lean) prove sufficiency using compactness, Wulff variations and a final dilation. The statement is `Introduction.minkowski_iff`. The question about arbitrary measures for the intermediate area measures is a problem posed in the introduction.

[`Zhang.zhang_6_8`](ChristoffelMinkowski/Zhang.lean) proves the neighborhood theorem quoted on pp. 2376–2377 for $0<\alpha<1$. [ZhangMetric](ChristoffelMinkowski/ZhangMetric.lean) defines the $C^\alpha$ metric on even data. [ZhangPolarBoundary](ChristoffelMinkowski/ZhangPolarBoundary.lean) relates the regularity of the support to that of a defining function on the boundary, with positive tangential Hessian. The proof of this cited result uses the mixed inequality for the [kernel](ChristoffelMinkowski/ZhangKernel.lean), [Schauder estimates](ChristoffelMinkowski/ZhangEstimate.lean) along the segment from the unit ball, [solvability at the ball](ChristoffelMinkowski/ZhangTrace.lean) by approximation and [successive corrections](ChristoffelMinkowski/ZhangOpen.lean). It also proves uniqueness in the origin-symmetric class.

[Nonnecessity](ChristoffelMinkowski/Nonnecessity.lean) verifies the assertion that the weak inequality in the introduction is not necessary. The following explicit example is an addition to the discussion on p. 2376. For a unit vector $a$ take

<p align="center">$\displaystyle s(u)=1+\frac14\langle a,u\rangle^4,\qquad \varphi=p_k[s].$</p>

All radii are at least $1/4$. At $a$ they are all $1/4$. At $u,v$ with $u+v=a$ they are at least $3/4$. Thus $\varphi(u),\varphi(v)>2^k\varphi(a)$. The function $\varphi^{-1/k}$ violates the support inequality at this triple. The example works for every $1\le k\le n$. The strict inequality persists in a neighborhood in the even Hölder space, where the neighborhood theorem yields solvability.

#### Normalized area densities

For $0<a\le s\le b$, [MixedComparison](ChristoffelMinkowski/MixedComparison.lean) proves

<p align="center">$\displaystyle a^j\le\frac{1}{|\mathbb{S}^n|}\int_{\mathbb{S}^n}\frac{p_j[s]}{\binom{n}{j}}\thinspace d\omega \le b^j,$</p>

<p align="center">$\displaystyle \frac{1}{|\mathbb{S}^n|}\int_{\mathbb{S}^n}s\frac{p_k[s]}{\binom{n}{k}}\thinspace d\omega \le b^{k+1}.$</p>

For fixed $\varphi$, dividing $p_k$ by $\binom{n}{k}$ in (1.4) multiplies the normal speed by $\binom{n}{k}^{1/k}$, which amounts to a constant change of time. In (6.6) the coefficient $\gamma$ is then divided by $\binom{n}{k}$. The dependence on the initial body remains. For instance, every sphere of radius $R$ is stationary for $\varphi=1$. With the normalized polynomial it solves (1.1) precisely when $R=1$.

</details>

<details>
<summary>§§2–5 · Evolution, pinching and curvature estimates</summary>

- [§2, Gauss equation](ChristoffelMinkowski/GaussEquation.lean). The induced connection and curvature commutator in local coordinates. `Spherical.gauss_equation`.
- [Lemma 2.1](ChristoffelMinkowski/EndpointEvolution.lean). Evolution equations in a principal frame, including the initial time. `Spherical.lemma_2_1`, `Spherical.lemma_2_1_initial`.
- [Proposition 3.1](ChristoffelMinkowski/FinitePinching.lean). Pinching with a constant independent of the existence interval. `Spherical.finite_pinching`.
- [Remark 3.2](ChristoffelMinkowski/GeneralPinching.lean). Tensor estimate for a nonnegative multiplier under the gradient and reaction inequalities. `Spherical.remark_3_2`.
- [Remark 3.3](ChristoffelMinkowski/EndpointConvex.lean). Persistence of strict convexity at a smooth endpoint. `Spherical.remark_3_3`.
- [Lemma 4.1](ChristoffelMinkowski/PaperMonotonicity.lean). Conservation of $\int s p_k\thinspace d\omega$, monotonicity of $\int s\varphi\thinspace d\omega$ and the equality case. `Spherical.lemma_4_1`, `Spherical.stationary_motion`.
- [Lemmas 4.2–4.3](ChristoffelMinkowski/FiniteSize.lean). Bounds for the centered support, inradius and global term $\mu$. `Spherical.finite_size`.
- [Lemmas 5.1–5.3](ChristoffelMinkowski/PaperFinite.lean). Persistence of interior balls, upper curvature bounds and a positive lower bound for $F$ on finite intervals. `Spherical.finite_estimates`.

The file names below follow the order of the argument in the article. The statements for the flow use the spherical measure induced by Lebesgue measure on $\mathbb{R}^{n+1}$.

**§1.** [Moment](ChristoffelMinkowski/Moment.lean) deduces the necessity of (1.2) from translation invariance and proves (1.6) and (1.7) for smooth positive densities of strictly convex solutions. [Radii](ChristoffelMinkowski/Radii.lean), [Sphere](ChristoffelMinkowski/Sphere.lean), [Speed](ChristoffelMinkowski/Speed.lean) and [Embedding](ChristoffelMinkowski/Embedding.lean) relate the two expressions for the normal velocity and the support equation.

**Conventions in §2.** [GaussEquation](ChristoffelMinkowski/GaussEquation.lean) constructs the projected connection and proves the Gauss formula and the curvature commutator in coordinates. [SupportRadius](ChristoffelMinkowski/SupportRadius.lean) proves nonnegativity of the support Hessian and identifies the principal radii with the reciprocals of the principal curvatures.

**Lemma 2.1 and Proposition 3.1.** [Evolution](ChristoffelMinkowski/Evolution.lean) derives the evolution equations in a principal frame. [SignedDistance](ChristoffelMinkowski/SignedDistance.lean) and [TubeChart](ChristoffelMinkowski/TubeChart.lean) construct the local extensions and frames. [AndrewsInequality](ChristoffelMinkowski/AndrewsInequality.lean) proves the gradient inequality for the quotient speed, including at repeated principal curvatures. [PinchingTest](ChristoffelMinkowski/PinchingTest.lean) proves the test at a first null vector by varying the vector in the quadratic form. [Pinching](ChristoffelMinkowski/Pinching.lean) and [FinitePinching](ChristoffelMinkowski/FinitePinching.lean) prove the sign of the reaction term and obtain a pinching constant independent of the existence interval.

**Lemma 4.1.** [SmoothSpace](ChristoffelMinkowski/SmoothSpace.lean) uses homogeneous extensions of degree one and a norm controlling two derivatives. [SpacePath](ChristoffelMinkowski/SpacePath.lean) proves time differentiability in this norm. [NewtonRecursion](ChristoffelMinkowski/NewtonRecursion.lean), [NewtonCodazzi](ChristoffelMinkowski/NewtonCodazzi.lean), [Stokes](ChristoffelMinkowski/Stokes.lean), [SupportModel](ChristoffelMinkowski/SupportModel.lean) and [Divergence](ChristoffelMinkowski/Divergence.lean) prove the first variation and its symmetry. [Andrews](ChristoffelMinkowski/Andrews.lean), [Variation](ChristoffelMinkowski/Variation.lean) and [FiniteSupports](ChristoffelMinkowski/FiniteSupports.lean) prove the weighted inequality, its equality case, conservation and monotonicity.

**Lemmas 4.2 and 4.3.** [CentroidInclusion](ChristoffelMinkowski/CentroidInclusion.lean), [MixedComparison](ChristoffelMinkowski/MixedComparison.lean) and [FiniteSize](ChristoffelMinkowski/FiniteSize.lean) bound the translated supports, inradius, diameter and multiplier before continuation.

**Lemmas 5.1–5.3.** [SpatialData](ChristoffelMinkowski/SpatialData.lean) connects the geometric differentiations to the moving embedding. [InteriorBall](ChristoffelMinkowski/InteriorBall.lean), [Quotient](ChristoffelMinkowski/Quotient.lean), [Recip](ChristoffelMinkowski/Recip.lean) and [FiniteEstimates](ChristoffelMinkowski/FiniteEstimates.lean) treat the squared distance, $F/(s-\delta)$ and $1/F$.

The paper cites a width comparison in Lemma 4.2. [WidthComparison](ChristoffelMinkowski/WidthComparison.lean) proves the required estimate for $n\ge2$ by restriction to two-spheres. For $n=1$ the pinching condition is automatic. [CurveWidth](ChristoffelMinkowski/CurveWidth.lean) uses an ellipse and the conserved integral in this case. These are additional proofs of an input to Lemma 4.2.

The following statements collect the estimates and specify the dependence of their constants.

* [EndpointEvolution](ChristoffelMinkowski/EndpointEvolution.lean) proves Lemma 2.1 also at the initial time, using derivatives from the right.
* [GeneralPinching](ChristoffelMinkowski/GeneralPinching.lean) proves the tensor estimate of Remark 3.2 under the gradient inequality, ellipticity and the sign of the reaction term. It allows a nonnegative multiplier, including zero. For (1.4) positivity of the multiplier is proved. [EndpointConvex](ChristoffelMinkowski/EndpointConvex.lean) proves Remark 3.3 at a smooth endpoint.
* [PaperMonotonicity](ChristoffelMinkowski/PaperMonotonicity.lean) proves Lemma 4.1 and identifies vanishing dissipation with stationarity. [PaperFinite](ChristoffelMinkowski/PaperFinite.lean) collects Proposition 3.1 and Lemmas 4.2–5.3 with constants chosen before the final time.

</details>

<details>
<summary>§6 · Short-time existence, regularity and continuation</summary>

- [Short-time existence](ChristoffelMinkowski/ShortExistence.lean). Construction of the smooth motion for the prescribed initial embedding. `Short.short_time`.
- [Lemmas 6.1–6.2](ChristoffelMinkowski/FullInterval.lean). Hölder estimates for the speed and the spatial derivatives of the radial function. `Spherical.lemma_6_1`, `Spherical.lemma_6_2`.
- [Proposition 6.3](ChristoffelMinkowski/Continuation.lean). Continuation past any proposed finite maximal time. `Continuation.proposition_6_3`.
- [Eq. (6.5)](ChristoffelMinkowski/LocalMaximum.lean). Local maximum estimate for every positive exponent. `Spherical.equation_6_5`.
- [Lemmas 6.4–6.5](ChristoffelMinkowski/PaperGlobal.lean). A uniform positive lower bound for $F$ and uniform smooth estimates after centering. `Spherical.lemma_6_4`, `Spherical.lemma_6_5`.
- [End of §6](ChristoffelMinkowski/StrictTheorem.lean). Smooth convergence of the centered hypersurfaces in the inverse Gauss parametrization. `Spherical.theorem_1_1`.
- [Eq. (6.6)](ChristoffelMinkowski/PaperLimit.lean). Uniqueness of the centered body and $\gamma$ at fixed $W_{n-k}$. `Paper.unique_limit_6_6`.
- [Eqs. (6.6) and (1.1)](ChristoffelMinkowski/PaperDilation.lean). Dilation by $\gamma^{-1/k}$ and the criterion $\gamma=1$ for the unscaled limit. `Paper.scale_limit`, `Paper.original_density_iff`.

**Lemmas 6.1 and 6.2.** [RadialRegularity](ChristoffelMinkowski/RadialRegularity.lean) derives the linear equation in radial coordinates. [Bellman](ChristoffelMinkowski/Bellman.lean) takes the infimum of affine supporting functions. [Regularity](ChristoffelMinkowski/Regularity.lean) evaluates the difference quotient of $vF$. [IntegralCoordinates](ChristoffelMinkowski/IntegralCoordinates.lean) and [Schauder](ChristoffelMinkowski/Schauder.lean) control both integrals in $\mu$ and combine the Hölder estimates.

**Proposition 6.3.** [Patching](ChristoffelMinkowski/Patching.lean) joins compatible solutions on overlapping intervals. [Continuation](ChristoffelMinkowski/Continuation.lean) restarts the solution before a possible finite endpoint. The uniform time of existence contradicts finiteness of the maximal time.

**Lemmas 6.4 and 6.5.** [LiebermanWindows](ChristoffelMinkowski/LiebermanWindows.lean) and [LowerSpeed](ChristoffelMinkowski/LowerSpeed.lean) combine the estimates on the two time intervals to bound $F$ from below. [UniformWindows](ChristoffelMinkowski/UniformWindows.lean), [Angular](ChristoffelMinkowski/Angular.lean) and [UniformRegularity](ChristoffelMinkowski/UniformRegularity.lean) pass from radial estimates to estimates on all spatial derivatives of the centered supports.

**End of §6.** [Orbit](ChristoffelMinkowski/Orbit.lean), [CentroidLimit](ChristoffelMinkowski/CentroidLimit.lean) and [CompactOrbit](ChristoffelMinkowski/CompactOrbit.lean) establish compactness and continuity of the centroid. [Asymptotics](ChristoffelMinkowski/Asymptotics.lean) applies Lemma 4.1 and uniqueness up to translation. The common value of $\gamma$ and the zero centroid identify the limit independently of the subsequence.

* [FullInterval](ChristoffelMinkowski/FullInterval.lean) proves Lemmas 6.1 and 6.2 in the radial coordinates of their proof, on the whole intersection of each chart interval with the time interval of existence. [FiniteInterval](ChristoffelMinkowski/FiniteInterval.lean) obtains these estimates before continuation. [FullIntervalLabels](ChristoffelMinkowski/FullIntervalLabels.lean) proves the additional version of Lemma 6.1 in the original labels using their convergence.
* [LocalMaximum](ChristoffelMinkowski/LocalMaximum.lean) proves (6.5) for every positive exponent. [PaperGlobal](ChristoffelMinkowski/PaperGlobal.lean) states Lemmas 6.4 and 6.5 for the global motion.

Section 2 cites Makowski for short-time existence. [Short.short_time](ChristoffelMinkowski/ShortExistence.lean) proves the assertion needed at the initial time and at a restart. The time of existence is uniform for a family with the bounds in [Continuation.Initial](ChristoffelMinkowski/Continuation.lean). [LabelFlowInitialBounds](ChristoffelMinkowski/LabelFlowInitialBounds.lean) passes from radial graphs to bounds for the supports.

* [ShortCauchy](ChristoffelMinkowski/ShortCauchy.lean), [ShortProjection](ChristoffelMinkowski/ShortProjection.lean) and [ShortLinear](ChristoffelMinkowski/ShortLinear.lean) solve the linear problem on the sphere. The proof extends the coefficients to Euclidean space and uses radial averaging.
* [ShortMultiplier](ChristoffelMinkowski/ShortMultiplier.lean) bounds the quotient in (1.4). [ShortPrimitive](ChristoffelMinkowski/ShortPrimitive.lean) and [ShortPerturbation](ChristoffelMinkowski/ShortPerturbation.lean) estimate its time integral. [ShortContraction](ChristoffelMinkowski/ShortContraction.lean), [ShortProblem](ChristoffelMinkowski/ShortProblem.lean) and [ShortClassical](ChristoffelMinkowski/ShortClassical.lean) construct a strictly convex solution on a common time interval.
* [ShortSmoothOrbit](ChristoffelMinkowski/ShortSmoothOrbit.lean) proves smooth dependence on rotations with the scalar multiplier held fixed. [LabelFlowBootstrap](ChristoffelMinkowski/LabelFlowBootstrap.lean) recovers the time derivatives from the equation. [LabelFlowSlab](ChristoffelMinkowski/LabelFlowSlab.lean) extends the smooth map through the initial time. [LabelFlowField](ChristoffelMinkowski/LabelFlowField.lean), [LabelFlowODE](ChristoffelMinkowski/LabelFlowODE.lean) and [LabelFlowMotion](ChristoffelMinkowski/LabelFlowMotion.lean) cancel the tangential velocity of the inverse Gauss map and recover (1.4) with the prescribed initial parametrization.

[RadialInverse](ChristoffelMinkowski/RadialInverse.lean), [RadialEvolution](ChristoffelMinkowski/RadialEvolution.lean) and [RadialSecond](ChristoffelMinkowski/RadialSecond.lean) construct the graph, prove (6.1) and bound its first two spatial derivatives. [GaussJacobian](ChristoffelMinkowski/GaussJacobian.lean), [RadialChange](ChristoffelMinkowski/RadialChange.lean) and [RadialWeight](ChristoffelMinkowski/RadialWeight.lean) prove the change of variables and the bounds on the weight in Lemma 6.2.

[**Spherical.chart_theory**](ChristoffelMinkowski/ChartAnalysis.lean) proves the estimates for continuation and the bounds on later time intervals. In the proof, the Hölder estimate for $F$ precedes Lemma 6.2. The three estimates of Lemma 6.2 then yield the estimate for $\mu$ and complete the proof of Lemma 6.1 for $\mu f-F$.

1. [RoundEquation](ChristoffelMinkowski/RoundEquation.lean) proves the equation for $F$ in radial coordinates. [AnnulusEquation](ChristoffelMinkowski/AnnulusEquation.lean) extends it to a uniformly parabolic equation on an annulus. [ParabolicHarnack](ChristoffelMinkowski/ParabolicHarnack.lean), [ParabolicOscillation](ChristoffelMinkowski/ParabolicOscillation.lean) and [SpeedEstimate](ChristoffelMinkowski/SpeedEstimate.lean) prove Hölder continuity by oscillation decay.
2. [BellmanDerivative](ChristoffelMinkowski/BellmanDerivative.lean) and [BellmanPlanes](ChristoffelMinkowski/BellmanPlanes.lean) construct the supporting planes of (6.4). [CabreRadial](ChristoffelMinkowski/CabreRadial.lean) applies the interior estimate to the degree zero extension of $-\rho$. [CabreDifference](ChristoffelMinkowski/CabreDifference.lean), [CabreOscillation](ChristoffelMinkowski/CabreOscillation.lean) and [CabreEstimate](ChristoffelMinkowski/CabreEstimate.lean) establish the estimate used here from the supporting plane inequalities and weak Harnack. The ellipticity constants are independent of a lower bound for $F$.
3. [SegmentsGeometry](ChristoffelMinkowski/SegmentsGeometry.lean) and [SegmentsIntegral](ChristoffelMinkowski/SegmentsIntegral.lean) integrate along the segment of shape operators. [AndrewsTime](ChristoffelMinkowski/AndrewsTime.lean) proves the two time estimates by difference quotients. The calculation on p. 2388 is given below. [Schauder](ChristoffelMinkowski/Schauder.lean) estimates both integrals in $\mu$ and concludes Lemmas 6.1 and 6.2.
4. [SmoothSymbol](ChristoffelMinkowski/SmoothSymbol.lean) proves uniform parabolicity for the radial equation once the curvatures lie in a compact subset of the positive cone. [LinearCylinder](ChristoffelMinkowski/LinearCylinder.lean), [FrozenEquation](ChristoffelMinkowski/FrozenEquation.lean) and [SchauderSpatial](ChristoffelMinkowski/SchauderSpatial.lean) differentiate only in space. The argument uses the Hölder bound for $\mu$ without differentiating $\mu$ in time. [SchauderRadial](ChristoffelMinkowski/SchauderRadial.lean) treats the half-open interval of Proposition 6.3 and the moving intervals in Lemma 6.5.
5. [WeightInequalities](ChristoffelMinkowski/WeightInequalities.lean) proves the two inequalities for the exponentially weighted speeds in Lemma 6.4. [SphericalHarnack](ChristoffelMinkowski/SphericalHarnack.lean), [SphericalMaximum](ChristoffelMinkowski/SphericalMaximum.lean) and [LiebermanProof](ChristoffelMinkowski/LiebermanProof.lean) prove the weak Harnack and local maximum estimates on the sphere. These estimates yield the uniform positive lower bound for $F$.

#### The calculation on p. 2388

For the [difference quotient in Lemma 6.2](#the-difference-quotient-in-lemma-62) set $A_s=(1-s)A_0+sA_1$. To compute $\delta_\tau(vF)$, differentiate

<p align="center">$\displaystyle v(t,\xi+s\tau e_\ell)F(A_s)$</p>

with respect to $s$. Differentiation of the first factor accounts for the integral involving $\partial_{\xi_\ell}v$. Differentiation of the second factor yields the coefficient of $\delta_\tau A$. In [Regularity.lean](ChristoffelMinkowski/Regularity.lean), `Regularity.SegmentData.quotient` proves this decomposition and `Regularity.difference_equation` applies it to the equation for $\delta_\tau\rho$.

</details>

<details>
<summary>§6 · Convergence with the original labels</summary>

- [Original parametrization](ChristoffelMinkowski/FixedLabels.lean). Smooth convergence with the initial labels fixed, using additional decay estimates. `Spherical.theorem_1_1_fixed_labels`.

The argument after (6.6) identifies every subsequential limit of the centered hypersurfaces. [CenteredConvergence](ChristoffelMinkowski/CenteredConvergence.lean) and [SmoothLabels](ChristoffelMinkowski/SmoothLabels.lean) express this result by smooth convergence of the inverse Gauss maps. The parameter there is the normal $u$. In (1.4) the parameter $y$ is fixed by the initial embedding, and $u=\nu_t(y)$ varies with time. The following additional argument is used only to control this change of parameters.

Write $J(t)=\int_{\mathbb{S}^n}s_t\varphi\thinspace d\omega$ and let $v_t$ be the normal velocity as a function of $u$. On the compact family constructed in §6, [StabilityFamily](ChristoffelMinkowski/StabilityFamily.lean) proves

<p align="center">$\displaystyle 0\le J(t)-J(\infty)\le C\bigl(-J'(t)\bigr),$</p>

<p align="center">$\displaystyle \int_{\mathbb{S}^n}v_t^2\thinspace d\omega\le M\bigl(-J'(t)\bigr).$</p>

For the first inequality, [StabilityGap](ChristoffelMinkowski/StabilityGap.lean) and [StabilityPairing](ChristoffelMinkowski/StabilityPairing.lean) quantify the equality case of the Newton tensor comparison. [TraceControl](ChristoffelMinkowski/TraceControl.lean) applies the spherical Poincaré inequality to the difference of the inverse Gauss maps after a translation. [StabilityScale](ChristoffelMinkowski/StabilityScale.lean) uses conservation of the mixed integral. The comparison density is $\mu(t)^{-k}\varphi$, obtained by dilating the limit in (6.6). [StabilityPower](ChristoffelMinkowski/StabilityPower.lean) estimates both squared differences, of the densities and of their negative powers, by the dissipation in Lemma 4.1.

[StabilityTime](ChristoffelMinkowski/StabilityTime.lean) first proves exponential decay of $J(t)-J(\infty)$. The uniform Lipschitz bound for $J'$ in [SpeedRegularity](ChristoffelMinkowski/SpeedRegularity.lean) then implies exponential decay of the squared $L^2$ norm of $v_t$. [DecayInterpolation](ChristoffelMinkowski/DecayInterpolation.lean) passes to all spatial derivatives. If $G_t$ denotes the inverse Gauss map, the tangential part of (1.4) reads

<p align="center">$\displaystyle DG_t(\nu_t(y))\thinspace \partial_t\nu_t(y)=-\bar\nabla v_t(\nu_t(y)).$</p>

[NormalDrift](ChristoffelMinkowski/NormalDrift.lean), [NormalLimit](ChristoffelMinkowski/NormalLimit.lean) and [LabelComposition](ChristoffelMinkowski/LabelComposition.lean) prove smooth convergence of the normal maps to a diffeomorphism and pass to the compositions. [FixedLabels](ChristoffelMinkowski/FixedLabels.lean) concludes the proof with $y$ fixed. The definition [`Paper.CenteredLimit`](ChristoffelMinkowski/PaperDilation.lean) requires uniform convergence of the spatial derivatives of every order, computed on extensions constant along rays.

</details>

<details>
<summary>§7 · Approximation, the Guan–Ma theorem and Corollary 1.2</summary>

- [Lemma 7.1](ChristoffelMinkowski/LemmaSeven.lean). Approximation by strictly convex data with vanishing first moment. `Spherical.lemma_7_1`.
- [Lemma 7.1, minimization](ChristoffelMinkowski/ClosedEntropy.lean). Existence and uniqueness of the interior minimizer on the closed body. `Paper.lemma_7_1_closed`.
- [§1, condition (3)](ChristoffelMinkowski/FullHomotopy.lean). Continuity of the homotopy in the $C^\infty$ topology, including both endpoints. `Spherical.continuous_homotopy`.
- [§7, uniform estimates](ChristoffelMinkowski/UniformHomotopy.lean). Bounds of every order along the family after translation to Steiner point zero. `Paper.section_7_estimates`.
- [§7, Guan–Ma](ChristoffelMinkowski/GuanMaFullRank.lean). Positive definiteness of the limiting support Hessian. `GuanMa.constant_rank`.
- [Proof of Corollary 1.2](ChristoffelMinkowski/GuanMaFamily.lean). Passage from strict solvability to a smooth solution for weakly convex data. `Spherical.weak_case_from_strict`.

[**Spherical.lemma_7_1**](ChristoffelMinkowski/LemmaSeven.lean) proves the approximation on the whole interval under the moment condition, weak convexity, smoothness and positivity for $k>0$. Write $s_{L_\tau}=1-\tau+\tau\varphi^{-1/k}$. [SupportCriterion](ChristoffelMinkowski/SupportCriterion.lean) and [InterpolatedBody](ChristoffelMinkowski/InterpolatedBody.lean) verify that this is a support function. [EntropyExistence](ChristoffelMinkowski/EntropyExistence.lean) adapts the reflection argument of [Ivaki, Lemma 3.1](https://doi.org/10.1016/j.jfa.2016.07.003) to this family. For $\tau < 1$ minimization first takes place on $\tau L_1$, where the support gaps are at least $1-\tau$. For $k>1$ division of the entropy by $k-1$ leaves the minimizer unchanged. [Homotopy](ChristoffelMinkowski/Homotopy.lean) and [Approximation](ChristoffelMinkowski/Approximation.lean) verify the moment condition and the bound on $z_\tau$. [EntropyContinuity](ChristoffelMinkowski/EntropyContinuity.lean) proves the continuity needed at the endpoint. The moment condition implies $z_1=0$. All spatial derivatives of the approximating data converge uniformly on the sphere.

[ClosedEntropy](ChristoffelMinkowski/ClosedEntropy.lean) treats the functional on the closed body, including a possible infinite value at a boundary point. The unique minimizer is interior. [UniformHomotopy](ChristoffelMinkowski/UniformHomotopy.lean) proves the estimates of §7 for all $0\le\tau < 1$ and all orders, after translation to Steiner point zero.

[**Spherical.continuous_homotopy**](ChristoffelMinkowski/FullHomotopy.lean) proves condition 3 in the introduction from conditions 1 and 2. Both endpoint translations vanish. The interpolating densities join the constant function one to the prescribed datum. The entropy point is continuous throughout the closed interval, and the spatial derivatives of each order vary continuously in the uniform norm on the sphere.

[**Spherical.corollary_1_2_smooth**](ChristoffelMinkowski/Theorem.lean) starts the strict flows at the [unit sphere](ChristoffelMinkowski/InitialSphere.lean). [WeakCompactness](ChristoffelMinkowski/WeakCompactness.lean) extracts a subsequence and passes to a smooth solution with nonnegative radii. The midpoint of the origin and a nonzero contact point is interior to the limit body. This argument avoids a uniform positive lower bound on the supports of the approximants.

For $1\le k < n$ this proof applies Theorem 1.1 to the unit sphere along the strict part of the homotopy. The two results needed from Guan and Ma are proved for this application.

[Steiner](ChristoffelMinkowski/Steiner.lean) fixes the translation of each solution. [GuanMaSecond](ChristoffelMinkowski/GuanMaSecond.lean) proves uniform estimates through order two. [GuanMaFamily](ChristoffelMinkowski/GuanMaFamily.lean) proves the higher derivative bounds along the family of Lemma 7.1. The proof uses the interior estimates for a single equation in Euclidean space. Write $a=(\tau,z_\tau)$ and set

<p align="center">$\displaystyle u_a(x,w)=\lVert x\rVert s_\tau(x/\lVert x\rVert)+\langle a,w\rangle .$</p>

By [ConeSupport](ChristoffelMinkowski/ConeSupport.lean), [ProductSupport](ChristoffelMinkowski/ProductSupport.lean) and [HessianDensity](ChristoffelMinkowski/HessianDensity.lean), the nonzero eigenvalues of $D^2u_a$ are $r_i/\lVert x\rVert$. The remaining eigenvalues vanish. Since $D_wu_a=a$, the right-hand side can be written as a fixed smooth function of $x$ and $D_wu_a$. [NewtonParabolic](ChristoffelMinkowski/NewtonParabolic.lean) proves ellipticity and concavity on the required sets. [EllipticInterior](ChristoffelMinkowski/EllipticInterior.lean) applies the parabolic Evans–Krylov and Schauder estimates to the stationary functions $u_a$ on the time interval $(0,1]$. [EllipticBounds](ChristoffelMinkowski/EllipticBounds.lean) verifies the compactness hypotheses. Restriction to $w=0$ and $\lVert x\rVert=1$ yields bounds for every spatial derivative of the supports.

For the limiting support function, the proof of the Guan–Ma full-rank theorem begins with the [Minkowski identities](ChristoffelMinkowski/MinkowskiIdentity.lean). For $0\le\ell < n$ these read

<p align="center">$\displaystyle (n-\ell)\int s p_\ell\thinspace d\omega =(\ell+1)\int p_{\ell+1}\thinspace d\omega.$</p>

Here both integrals are over $\mathbb{S}^n$. Dividing by $(n-\ell)\binom{n}{\ell}$ gives the equivalent identity

<p align="center">$\displaystyle \int s\frac{p_\ell}{\binom{n}{\ell}}\thinspace d\omega =\int\frac{p_{\ell+1}}{\binom{n}{\ell+1}}\thinspace d\omega.$</p>

Since $s>0$ after translation and the radii are nonnegative, iteration from $p_0=1$ shows that the integral of $p_n$ is positive. Hence all the radii are positive at some point. [GuanMaVariation](ChristoffelMinkowski/GuanMaVariation.lean) varies an eigenvector corresponding to the least principal radius along geodesics. [GuanMaInverse](ChristoffelMinkowski/GuanMaInverse.lean) and [GuanMaError](ChristoffelMinkowski/GuanMaError.lean) control the quadratic terms at a contact point. The [spherical cap barrier](ChristoffelMinkowski/GuanMaBarrier.lean) and [GuanMa.constant_rank](ChristoffelMinkowski/GuanMaFullRank.lean) exclude any zero of the least principal radius.

[GaussEmbedding](ChristoffelMinkowski/GaussEmbedding.lean) reconstructs the smooth strictly convex hypersurface, its outward normal and the differential of its inverse Gauss map. Its eigenvalues are the principal radii $r_1,\ldots,r_n$ and satisfy $p_k(r_1,\ldots,r_n)=\varphi$.

[PaperCorollary](ChristoffelMinkowski/PaperCorollary.lean) centers the solution by its centroid. The equality case of (1.5) shows that every convex body of nonempty interior with the same area measure is a translate of this smooth, strictly convex solution.

</details>

<details>
<summary>Libraries and supplementary results</summary>

The project uses the [Gårding cone](Vendor/PaperLib/Analysis/NonlinearPotentialPDE/KHW/GardingCone.lean) and [Evans–Krylov](Vendor/PaperLib/Analysis/NonlinearParabolicRegularity/EvansKrylov/InteriorRegularity.lean) results from [Google DeepMind’s PaperLib](https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5). The proof of the required constant rank theorem is local to this project.

[Supplement](ChristoffelMinkowski/Supplement.lean) contains the round examples, [a smooth explicit example outside the weak convexity assumption](ChristoffelMinkowski/Supplement/Nonnecessity.lean) and independent arguments for comparison, including the local approximation near $\tau=1$ and the minimum argument for a support already known to have constant rank. The proof of Corollary 1.2 uses the entropy minimization on the full interval and the least principal radius argument above.

</details>
