# On Chebyshev's problem and the rigidity of Cartan's cubics

How small can the peak of $`\|T(x,x)\|^2`$ on the unit sphere be for a nonzero real symmetric trilinear form of fixed Frobenius norm? The vector $`T(x,x)`$ is defined by $`\langle T(x,x),y\rangle=T(x,x,y)`$. In dimension $`n\ge3`$, averaging gives the lower bound $`2\|T\|_F^2/(n(n+2))`$. Equality holds precisely for the nonzero multiples of Cartan's cubics, up to orthogonal change of variables, in dimensions 5, 8, 14 and 26.

The Cartan cone consists of zero and all equality cases. The largest relative deviation $`\delta(T)`$ of the squared length from the bound over all unit vectors controls the Frobenius distance to this cone uniformly in $`n`$. In every other dimension $`n\ge3`$, this deviation is at least $`1/14`$. Only the Chebyshev form $`s^3-3s|y|^2`$ in three variables attains that value there, up to scale and orthogonal change of variables. The Lean proof finds a family of symmetric operators at a maximizer of the cubic form. An argument using at most five directions in that family gives the dimension restriction. A related argument gives a quantitative version of Hurwitz's theorem for bilinear products. In dimension $`n\ge3`$, under the rescaled one-loop Wess–Zumino flow, each nonzero symmetric coupling whose quartic excess $`X`$, defined below, is at most $`1/196`$ converges to a single scaled Cartan cubic.

This repository formalizes Robert R. MacGregor's paper [*On Chebyshev's problem and the rigidity of Cartan's cubics*](https://hexagonmath.org/abs/2612.02956v2), version 2 of 24 December 2026, in Lean 4. The numbering below follows that version.

This is version 1.0.1 of the package. Its Lean code, dependency pins and toolchain are those of version 1.0.0 (commit [`1c921b988e92d1661df6d328449ff43a8aab879d`](https://github.com/macgregor-sudo/cartan-cubic-rigidity/tree/1c921b988e92d1661df6d328449ff43a8aab879d), tag `v1.0.0`, registered as [PALOMAR-2026-12-20-000130](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000130&version=1) version 1). Only comments, documentation and package metadata were revised, to follow version 2 of the paper.

[comparator.json](comparator.json) selects three theorems for one comparison. In it the program Comparator checks that the statement proved is the one in `Challenge.lean`, that the proof uses only the permitted axioms, and that the Lean kernel accepts it. The [statement file](src/CartanCubicRigidity/Challenge.lean) imports only Mathlib and contains the definitions used in the statements. The [solution file](src/CartanCubicRigidity/Solution.lean) proves the same statements by applying the [library](src/CubicRigidity) declarations in the last column below, and the [definitions file](src/CartanCubicRigidity/Definitions.lean) is the library's copy of the statement file's definitions, with the same names and text. The [coverage table](docs/PAPER-COVERAGE.tsv) gives the declarations and scope for each numbered statement of the paper, including the one quoted theorem outside the formalization.

| Paper | Compared declaration | Library declaration |
| --- | --- | --- |
| Theorem A | `Challenge.CartanRigidity.theorem_A` | `CubicRigidity.theorem_A` |
| Theorem B | `Challenge.CartanRigidity.theorem_B` | `CubicRigidity.theorem_B` |
| Theorem 4.2 | `Challenge.CartanRigidity.tolerant_hurwitz` | `CubicRigidity.tolerant_hurwitz` |

## Conventions

The statements are written in coordinates. Write $`E_n=\mathbb R^n`$ with the Euclidean norm. A cubic is an array $`T=(T_{ijk})`$ indexed by ordered triples in $`\{1,\dots,n\}^3`$, with the Euclidean norm $`\|T\|^2=\sum_{i,j,k}T_{ijk}^2`$, which is the Frobenius norm. Distances between arrays are taken in this norm. The array is symmetric when it is invariant under all permutations of its three indices. The vector square is $`T(x,x)_k=\sum_{i,j}T_{ijk}x_ix_j`$ and the cubic form is $`f_T(x)=\langle T(x,x),x\rangle`$.

Put $`N=n(n+2)/2`$ and $`r_T=\|T\|^2/N`$, the averaging bound. The peak is $`\mathrm{peak}(T)=\sup_{|x|=1}\|T(x,x)\|^2`$ and the deviation is

```math
\delta(T)=\sup_{|x|=1}\Bigl|\frac{\|T(x,x)\|^2}{r_T}-1\Bigr| ,
```

used only for $`T\ne0`$. The paper writes $`V_T(x)=\|T(x,x)\|^2/8`$, so the peak energy is $`\mathrm{peak}(T)/8`$ and its lower bound is $`r_T/8`$. We call $`5,8,14,26`$ the Cartan dimensions (`allowed` in Lean).

Cartan's cubics, in the normalization used here, are the cubics $`\sqrt6\,\mathrm{Re}\,\mathrm{tr}(X^3)`$ defined below on four spaces of matrices. The first three spaces consist of the traceless $`3\times3`$ matrices that are symmetric over $`\mathbb R`$, Hermitian over $`\mathbb C`$ and Hermitian over the real quaternions $`\mathbb H`$, of real dimensions 5, 8 and 14 respectively. The fourth is the space of traceless $`3\times3`$ octonionic Hermitian matrices, of real dimension 26. Octonions are pairs of real quaternions with the Cayley–Dickson product $`(a,b)(c,d)=(ac-\bar d b,\ da+b\bar c)`$ and conjugation $`(a,b)^*=(\bar a,-b)`$. An octonionic Hermitian matrix is stored as its three real diagonal entries and its upper entries in positions 12, 13 and 23. Its Jordan product is $`X\circ Y=\frac12(XY+YX)`$, formed with the row-by-column product of octonionic matrices, and its trace is the sum of the diagonal entries.

The Cartan orbit $`\mathcal O_n`$ is empty unless $`n`$ is a Cartan dimension. For a Cartan dimension $`n`$ it consists of the symmetric $`T`$ for which some real linear isomorphism $`I`$ of $`E_n`$ onto the matrix space of dimension $`n`$ satisfies

```math
\langle x,y\rangle=\mathrm{Re}\,\mathrm{tr}(I(x)\,I(y)),\qquad f_T(x)=\sqrt6\,\mathrm{Re}\,\mathrm{tr}\bigl(I(x)^3\bigr)\quad\text{for all }x,y,
```

where for the octonions the products are Jordan products and the cube is $`(X\circ X)\circ X`$. The cone $`\mathcal C_n`$ consists of $`0`$ and all real multiples of elements of $`\mathcal O_n`$, so $`\mathcal C_n=\{0\}`$ when $`n`$ is not a Cartan dimension. In the Lean statements a cubic $`T`$ is called ternary when $`n=3`$ and there are $`c\ne0`$ and a unit vector $`e`$ with $`f_T(x)=c\,(4\langle e,x\rangle^3-3\langle e,x\rangle|x|^2)`$ for all $`x`$. These are the multiples of $`s^3-3s|y|^2`$ in rotated coordinates.

For the flow, write $`M_{ij}=\sum_{a,b}T_{iab}T_{jab}`$ and $`\Delta_{ijk}=\sum_{a,b,c}T_{iab}T_{jac}T_{kbc}`$. The one-loop potential is $`A(T)=-\frac14\|T\|^2+A_4(T)`$ with

```math
A_4(T)=\tfrac38\sum_{i,j}M_{ij}^2+\tfrac12\sum_{i,j,k}T_{ijk}\Delta_{ijk},\qquad A_*=-\frac{N}{4(n+10)},\qquad k=\sqrt{\frac2{n+10}} .
```

For $`T\ne0`$ the shape is $`\hat T=\sqrt N\,T/\|T\|`$ and the quartic excess is $`X(T)=\frac43\bigl(A_4(\hat T)-N(n+10)/16\bigr)`$. The energy $`V_T`$ is a function of the field. The quartic term $`A_4`$ is a function of the coupling. The excess $`X`$ measures how far $`A_4(\hat T)`$ lies above its lower bound, in the units of the paper.

Section 2.4 rescales the one-loop equation of [Liendo and Rong, (2.1)](https://doi.org/10.1007/JHEP12(2021)033) by $`g=4\pi\sqrt{\varepsilon}\,T`$ and $`s=\varepsilon\log(\mu_0/\mu)`$ for positive $`\varepsilon,\mu_0,\mu`$. Lean takes the resulting component equation as the definition of the flow. On symmetric arrays this is $`\dot T=-\nabla A(T)`$ in the Frobenius metric,

```math
\dot T_{ijk}=\tfrac12T_{ijk}-\tfrac12\sum_a\bigl(T_{ija}M_{ak}+T_{ika}M_{aj}+T_{jka}M_{ai}\bigr)-2\Delta_{ijk},
```

where a solution from $`T`$ is a map $`u\colon\mathbb R\to\mathbb R^{n\times n\times n}`$ with $`u(0)=T`$ that has this derivative within $`[0,\infty)`$ at every $`s\ge0`$, one-sided at $`s=0`$. The paper writes $`\kappa`$ for the coupling and $`\kappa(s)`$ for the solution.

The tolerant Hurwitz theorem concerns products that multiply squared lengths up to a relative error $`\varepsilon`$. Here a product is a bilinear map $`\mu\colon\mathbb R^d\times\mathbb R^d\to\mathbb R^d`$ and its squared Frobenius norm is $`\|\mu\|_F^2=\sum_{i,j}\|\mu(e_i,e_j)\|^2`$ in the standard basis. For $`0\le j<d`$ put

```math
t_j=\frac{\varepsilon}{1-j\varepsilon},\qquad r_j=1-\sqrt{1-t_j},\qquad b_j=\frac{t_j}{\sqrt{1-t_j}} .
```

## Theorem A · `theorem_A`

Let $`n\ge3`$. For every symmetric $`T\ne0`$ on $`\mathbb R^n`$ the following hold.

1. $`r_T\le\mathrm{peak}(T)`$, with equality if and only if $`T\in\mathcal C_n`$.
2. $`\frac1{100}\,\mathrm{dist}(T,\mathcal C_n)/\|T\|\le\delta(T)`$.
3. If $`n`$ is not a Cartan dimension, then $`\delta(T)\ge1/14`$, with equality if and only if $`T`$ is ternary.

If $`n`$ is not a Cartan dimension, some symmetric $`T_0\ne0`$ satisfies $`\delta(T_0)\le\delta(S)`$ for every symmetric $`S\ne0`$, and $`\delta(T_0)=1/14`$ when $`n=3`$, while $`\delta(T_0)>1/14`$ when $`n\ge4`$.

Together the last clause and clause 3 give the printed identity $`\inf_n\min_{T\ne0}\delta(T)=1/14`$ over the dimensions $`n\ge3`$ outside $`\{5,8,14,26\}`$, attained only by the ternary cubic.

## Theorem B · `theorem_B`

Let $`n\ge3`$ and let $`T`$ be symmetric, possibly zero.

1. $`A(T)\ge A_*`$, with equality if and only if $`T=kC`$ for some $`C\in\mathcal O_n`$.
2. If $`n`$ is not a Cartan dimension, then $`A(T)-A_*>1/(66(n+10)^2)`$.

If moreover $`T\ne0`$, the following hold.

3. $`X(T)\ge0`$, and $`X(T)>1/196`$ if $`n`$ is not a Cartan dimension.
4. A solution from $`T`$ exists, and any two solutions from $`T`$ agree on $`[0,\infty)`$.
5. Every solution $`u`$ from $`T`$ satisfies, for every $`s\ge0`$, that $`u(s)`$ is symmetric and nonzero with $`X(u(s))\ge0`$, and $`s\mapsto X(u(s))`$ is nonincreasing on $`[0,\infty)`$.
6. If $`X(T)\le1/196`$, then $`n`$ is a Cartan dimension, and every solution $`u`$ from $`T`$ converges to $`kC`$ for some $`C\in\mathcal O_n`$. Moreover $`\mathrm{dist}(\hat T,\mathcal O_n)\le\frac12\sqrt{X(T)}`$, and the total variation of $`s\mapsto\widehat{u(s)}`$ on $`[0,\infty)`$, the length of the shape curve, is at most $`\frac23\sqrt{X(T)}`$.

## Theorem 4.2 · `tolerant_hurwitz`

Let $`d\ge1`$, let $`\mu`$ be a product on $`\mathbb R^d`$ and let $`\varepsilon`$ be real with

```math
\bigl|\|\mu(x,y)\|^2-\|x\|^2\|y\|^2\bigr|\le\varepsilon\|x\|^2\|y\|^2\quad\text{for all }x,y .
```

1. If $`\varepsilon\le31/169`$, then $`d\in\{1,2,4,8\}`$.
2. If $`\varepsilon<1/d`$ or $`\varepsilon\le1/16`$, then $`d\in\{1,2,4,8\}`$, $`\varepsilon<1/d`$, and there is a product $`\nu`$ with $`\|\nu(x,y)\|=\|x\|\|y\|`$ for all $`x,y`$ such that

```math
\frac{\|\mu-\nu\|_F^2}{d^2}\le\frac1d\sum_{j=0}^{d-1}\bigl(r_j^2+(d-1-j)b_j^2\bigr),\qquad \|(\mu-\nu)(x,y)\|\le r_{d-1}+\sum_{j=0}^{d-2}\sqrt{r_j^2+b_j^2}\quad\text{for unit }x,y .
```

   If moreover $`\varepsilon\le1/16`$, the same $`\nu`$ satisfies $`\|\mu-\nu\|_F/d\le4\varepsilon`$ and $`\|(\mu-\nu)(x,y)\|\le16\varepsilon`$ for unit $`x,y`$. A product such as $`\nu`$ that multiplies lengths exactly is called an exact product, and the paper writes $`\mu_0`$ for it.

## Scope of the formalization

Theorem A fixes the constant of the distance estimate at $`c=1/100`$, where the introduction of the paper states an absolute constant and Corollary 5.10 gives this value. The gap identity is stated through the clauses that imply it, as above. Peak and deviation are suprema. They are attained, but the statement does not say so.

Theorem B includes existence and uniqueness on the forward half-line for each nonzero symmetric initial coupling. The solution stays symmetric and nonzero. Lean expresses the differential equation on the ambient space of arrays, with a one-sided derivative at the initial time. The length of the shape curve is its total variation, an extended real number.

The paper gives the dimension restriction of Theorem 4.2 for $`\varepsilon<1`$ by the theorem of Bott and Milnor and also derives it from Adams's theorem. Lean proves it for $`\varepsilon\le31/169`$ or $`\varepsilon<1/d`$. The first range follows from the argument with up to five directions in the formalization appendix. In the second, Lemma 4.1 replaces $`\mu`$ by an exact product nearby, a step called rounding, and Hurwitz's theorem applies to that product. The distance bounds apply when $`\varepsilon<1/d`$ or $`\varepsilon\le1/16`$. In the latter case the dimension restriction gives $`d\le8`$, hence $`d\varepsilon<1`$. The separate library theorem `CubicRigidity.tolerant_isotopy` identifies the exact product up to three linear isometries with multiplication in $`\mathbb R`$, $`\mathbb C`$, $`\mathbb H`$ or $`\mathbb O`$.

Four quoted results used by the Lean development are proved or imported in the forms listed below. Library names omit the prefix `CubicRigidity`.

- The harmonic case of the classification of Cartan and Tkachev (Theorem 2.3) is `eikonal_traceFree_classification`. It assumes $`n\ge3`$, a zero trace vector $`h(T)`$, defined in the sketch of proof below, and $`\|T(x,x)\|^2=\|x\|^4`$, which are harmonicity and $`\|\nabla f\|^2=9\|x\|^4`$ for $`f=f_T`$, since $`\nabla f=3T(x,x)`$ and $`\Delta f=6\langle h(T),x\rangle`$. The Lean statement starts with the form $`T`$. The passage from a polynomial to its symmetric trilinear form has no separate declaration. The harmonic argument applies `ThirteenPlanes.Peirce.harmonicRoundCubic_identification` from the cartan-cubic-planes dependency. For nonzero trace vector the same package supplies `ThirteenPlanes.ClosedBlocks.tkachevNonharmonic`, which gives the Chebyshev form $`s^3-3s|y|^2`$ in orthogonal coordinates.
- Hurwitz's theorem (Theorem 2.5) is `hurwitz_unital`, with the three-space form `hurwitz_isotopy`. Both rest on `CompositionAlgebra.hurwitz_classification`, which reaches this package through the albert-sequential-measurements dependency of cartan-cubic-planes.
- The degree-four case of Blekherman's theorem (Theorem 3.8) is proved from the Radau identity as `apply_le_mul_sphereAverage_of_nonneg`.
- Banach's theorem (Theorem 5.3) is proved as `abs_apply_le_diagSup` and `iSup_norm_squareMap_eq_diagSup`.

The Lean proofs use neither Adams's theorem (Theorem 2.4) nor the theorem of Bott and Milnor. Both are outside this formalization. The derivation of the one-loop equation from the physical model is outside the formalization. The open questions of Section 7 are not formal statements. For nonzero symmetric $`T`$ in four fields, `four_fields_excess` gives the Section 7 bounds $`\eta=\mathrm{peak}(T)/r_T-1>1/126`$ and $`\mathrm{peak}(T)/\|T\|^2>127/1512`$. The latter ratio takes the value $`1/10`$ for $`s^3-3s|y|^2`$.

Definitions 2.1 and 2.2 are `deviation`, `orbit` and `cone`, and `Bridge.orbit_iff` and `Bridge.cone_iff` identify the orbit and cone with those of the statement file. The library also proves the following numbered results. In them a pencil is a linear family $`P(v)`$ of symmetric matrices, exact when $`P(v)^2=\|v\|^2I`$ for all $`v`$. The [coverage table](docs/PAPER-COVERAGE.tsv) records where a Lean statement is wider or narrower than the printed one. Its labels compare the statements only, while the paper's margin notes also mark proofs that take a different route.

- Section 3: the sphere mean of $`\|T(x,x)\|^2`$ (Lemma 3.1, `sphereAverage_norm_squareMap_sq_eq_trVector`), the vector square of the Cartan cubics (Lemma 3.2, `norm_squareMap_of_mem_orbit`), the bound and its equality case (Proposition 3.3, `reference_le_peak`, `peak_eq_reference_iff`, `norm_sq_div_le_iSup_energy`, `iSup_energy_eq_iff`), the maximum of $`f_T^2`$ and, for $`T`$ with zero trace vector, its sphere mean (Remark 3.4, `peak_eq_iSup_cubicForm_sq`, `sphereAverage_cubicForm_sq_of_traceFree`), constant energy (Remark 3.5, `deviation_eq_of_norm_squareMap_sq_const`), the Chebyshev form (Example 3.6, `deviation_axialCubic`, `deviation_axialCubic_values`), the three-field case (Proposition 3.7, `one_div_fourteen_le_deviation`, `isTernary_of_deviation_eq`) and the bound from the peak alone (Corollary 3.9, `deviation_le_mul_excess`, `onesided_stab`, `stab_theorem` for attainment).
- Section 4: the rounding of a symmetric pencil (Lemma 4.1, `exists_round_pencil`).
- Section 5: the splitting at a maximizer and the trace bound (Lemmas 5.1 and 5.2, `splitRule`), the pencil (Lemma 5.4, `pencilRule`), the nearly length-multiplying product (Lemma 5.5, `hidden_product`), the gap (Theorem 5.6, `gap_theorem`), the normal form of an exact pencil (Lemma 5.7, `exactCubicRule`, `ExactCubic.normalFormCubic_mem_orbit`), the splitting at a Cartan cubic (Remark 5.8, `veronese_splitting`), the distance bound with constant 13 for $`\delta\le1/100`$ (Theorem 5.9, `stab_theorem`), the rigidity corollary (Corollary 5.10, `rigidity_corollary`), the optimal constant in $`[1/100,1/14]`$ (Remark 5.11, `rigidityConstant_optimal_mem_Icc`, `ternary_example`), five closed planes, defined below (Corollary 5.12, `finrank_eq_twentySix_of_five_closedPlanes`) and two fields (Remark 5.13, `Binary.binary_stab`, `Binary.binary_rigidity`).
- Section 6: constant energy along the flow (Proposition 6.1, `round_flow`), the energy rate of the Chebyshev form (Remark 6.2, `energyLogDeriv_axialCubic`), the sum of squares (Lemma 6.3, `squares_chain`), the gap of the potential (Proposition 6.4, `gap_proposition`), rounding in Frobenius norm (Lemma 6.5, `coeffround`, `exists_cliffordFamily_of_defect_lt`), the first distance bound, later improved (Lemma 6.6, `coarse`, `gap_proposition`), the normal Hessian (Lemma 6.7, `inner_hessianOperator_normal`), the gradient inequality (Lemma 6.8, `lojasiewicz`), shape and size (Lemma 6.9, `Solves.shapeTrajectory`, `existsUnique_solves`, `Solves.ne_zero`), convergence from $`X\le1/196`$ (Theorem 6.10, `basin`), the flow at the Chebyshev form (Example 6.11, `X_axialCubic`, `axial_rates_eq_iff`), the diagonal cubic (Remark 6.12, `Solves.shape_eq_of_diagonalCubic`, `smul_diagonalCubic_not_mem_cone`) and the rates (Corollary 6.13, `rates`).

In Corollary 5.12, zero deviation and five mutually orthogonal closed two-planes force $`n=26`$. Here a plane is closed when it contains $`T(x,x)`$ for every $`x`$ in the plane. The corollary makes no assertion about extending the five planes. In Corollary 6.13, for a nonzero symmetric initial coupling in dimension $`n\ge3`$ with $`0<X(T)\le1/196`$, the quantity $`e^{2\lambda s}X(u(s))`$ tends to a positive constant for some $`\lambda\in\{1,(3n+14)/(n+10)\}`$.

## Sketch of proof

### Theorem A

The fourth moments of a uniform unit vector give $`\mathbb E\|T(x,x)\|^2=(2\|T\|^2+\|h(T)\|^2)/(n(n+2))`$, with $`h(T)_i=\sum_aT_{iaa}`$ the trace vector (`sphereAverage_norm_squareMap_sq_eq_trVector`). Hence $`\mathrm{peak}(T)\ge r_T`$, and equality forces $`h(T)=0`$ and $`\|T(x,x)\|^2=r_T\|x\|^4`$. For $`T\ne0`$ and $`n\ge3`$ the classification of Cartan and Tkachev then places $`T/\sqrt{r_T}`$ on the Cartan orbit (`peak_eq_reference_iff`). In three fields the printed proof of Proposition 3.7 takes the Frobenius bound from Agrachev, Kozhasov and Uschmajew, Theorem 1.2, and uses the ranks of the slices, the matrices obtained by fixing one index, for the equality case. Lean proves the bound from the slice ranks as well (`norm_sq_le_seven_mul_diagSup_sq`), hence $`\delta\ge1/14`$ with the ternary equality case (`one_div_fourteen_le_deviation`, `isTernary_of_deviation_eq`).

Suppose $`n\ge4`$, $`T\ne0`$ and $`\delta(T)\le1/14`$. First replace $`T`$ by $`T/\sqrt{r_T}`$, retaining the name $`T`$ for this tensor of squared norm $`N`$. This leaves the deviation unchanged. Let $`e`$ be a unit maximizer of $`f_T`$. Banach's theorem gives $`T(e,e)=f_T(e)\,e`$ (`squareMap_eq_of_isMaxOn`). The slice $`T(e,\cdot)`$ splits $`e^\perp`$ into spaces $`U`$ and $`V`$ near its eigenvalues $`1/2`$ and $`-1`$. The dimensions satisfy $`\dim U=2m`$ and $`\dim V=m+1`$ (`splitRule`, `pencilRule`, `hidden_product`). For $`v\in V`$ define the symmetric operator $`P(v)`$ on $`U`$ by $`\langle P(v)u,w\rangle=2T(u,w,v)/\sqrt3`$. A minimization over pairs of unit vectors shows that for nonzero inputs the ratios $`\|P(v)u\|^2/(\|v\|^2\|u\|^2)`$ lie in the interval $`[0.69B,B]`$ with $`B=1.205`$ (`SharpPencil.le_norm_sq_of_min`).

The five-direction argument `pencil_dim` shows that $`m\in\{1,2,4,8\}`$. When a direction remains, the next step replaces one member of the pencil by its sign, an involution, and keeps the part of the remaining members that anticommutes with it, which gives successive lower bounds on the ratio of the lower to the upper squared-length bound, from $`0.69`$ through $`0.65,0.60,0.53,0.42,0.21`$ (`exists_repair`). For $`m\ge3`$ four steps give involutions $`J_1,\dots,J_4`$. The products $`J_2J_3`$ and $`J_2J_4`$ act on the $`+1`$ eigenspace of $`J_1`$ as two anticommuting complex structures, so that $`m=4`$ or $`m\ge8`$. For $`m\ge5`$ a fifth step and the involution $`J_1J_2J_3J_4`$ give $`2(m-4)\le m`$. Thus $`n=3m+2`$ is a Cartan dimension (`allowed_of_deviation_le`), and the gap for $`n\ge4`$ is the contrapositive (`one_div_fourteen_lt_deviation`). Continuity of $`\delta`$ and compactness of the unit sphere of cubics give a minimizer in each dimension (`exists_deviation_minimizer`).

The projection in `hidden_product` also produces a bilinear product on spaces of dimension $`m`$. Its relative squared-length error bound $`5\delta/(1-5\delta)`$ reaches $`5/9`$ at the endpoint. This exceeds $`31/169`$, which is why the Lean dimension argument works directly with the pencil.

For $`\delta\le1/100`$ the pencil is rounded to an exact pencil (`exists_round_pencil`). An exact pencil defines a cubic on the Cartan orbit through the normal form of the paper (module `CubicRigidity.Rigidity.ExactCubic`), and formula (5.10) of the paper for $`\|T-C\|^2`$ (`ExactCubic.costcubic`) bounds it by $`169N\delta^2`$ (`exists_orbit_sq_dist_le`). Restoring the original scale gives $`\|T-\sqrt{r_T}\,C\|\le13\delta\|T\|`$ (`stab_theorem`). For $`\delta>1/100`$ the inequality in Theorem A with $`c=1/100`$ follows from $`0\in\mathcal C_n`$ (`rigidity_corollary`). The modules under `CubicRigidity.Bridge` identify the arrays of the statement file with the symmetric trilinear forms of the cartan-cubic-planes dependency and the orbit of the statement file with the pullbacks of its four model cubics.

### Theorem B

For $`T\ne0`$, separating the scale from the shape gives (`aFunction_sub_floorA_eq`)

```math
A(T)-A_*=\frac{N(n+10)}{16}(r_T-k^2)^2+\frac34 r_T^2 X(T).
```

The sum of squares for $`X`$ gives $`0\le\delta(T)\le\sqrt{X(T)}`$ (`squares_chain`). Thus equality $`A(T)=A_*`$ requires $`r_T=k^2`$ and zero deviation. Theorem A identifies the normalized cubic, and the Cartan models give equality. At zero, $`A(0)=0>A_*`$. Minimizing the displayed identity over the norm bounds $`A-A_*`$ below by an increasing function of $`X`$ (`gapValue_X_le`). For $`n\ge4`$, the estimate $`\delta\le\sqrt X`$ and Theorem A exclude $`X\le1/196`$ outside the four dimensions. In dimension three the same hypothesis would force $`\delta=\sqrt X=1/14`$, which the equality case of the sum of squares rules out (`allowed_of_X_le`). This gives $`X>1/196`$ off the four dimensions (`one_div_196_lt_X`) and the bound $`1/(66(n+10)^2)`$ on $`A-A_*`$ (`one_div_lt_aFunction_sub_floorA`).

Outside a ball the flow points inward, which gives global forward existence, and uniqueness follows from local Lipschitz continuity (`exists_solves`, `existsUnique_solves`). The shape equations show that $`X`$ is nonincreasing along the flow (module `CubicRigidity.Flow.Shape`). On the set $`\sqrt X\le1/14`$ the rounding in Frobenius norm of Lemma 6.5 and the exact normal form bound the distance to the orbit by $`4\sqrt X`$ (`coarse_of`). The normal Hessian at the orbit then improves this to $`\sqrt X/2`$ and gives $`\|\nabla_SX\|\ge3\sqrt X`$ on the sphere (`lojasiewicz_of_coarse`). From this gradient inequality, a general length estimate for curves whose speed is bounded by two thirds of the rate at which $`\sqrt X`$ decreases gives the length bound $`\frac23\sqrt X`$ and convergence of the shape, and the ratio $`\|u(s)\|/\sqrt N`$ converges to $`k`$ (`Solves.basin`).

### Theorem 4.2

The slices $`L_x=\mu(x,\cdot)`$ are doubled to the symmetric operators $`\begin{pmatrix}0&L_x^*\\L_x&0\end{pmatrix}`$ on $`\mathbb R^{2d}`$, which anticommute with $`\mathrm{diag}(I,-I)`$. Rounding them with Lemma 4.1 and taking the lower-left block gives the exact product with both distance bounds (`exists_exact_product_near`), and `costBound_le` and `opBound_le` evaluate the constants for $`\varepsilon\le1/16`$. Adjoining $`\mathrm{diag}(I,-I)`$ to the doubled pencil gives a symmetric pencil with $`d+1`$ coefficients and squared norms on unit pairs in $`[1-\varepsilon,1+\varepsilon]`$. Since $`(1-\varepsilon)/(1+\varepsilon)\ge69/100`$ for $`0\le\varepsilon<1`$ exactly when $`\varepsilon\le31/169`$, the five-direction argument `pencil_dim` gives the dimension restriction (`tolerant_dim_of`, `tolerant_hurwitz`). When $`\varepsilon<1/d`$ the exact product obtained by rounding gives this restriction directly by Hurwitz’s theorem (`tolerant_round_of`).

## Mathematical sources and code attribution

Cartan found the four cubics in his study of isoparametric hypersurfaces in spheres ([Math. Z. 45 (1939)](https://doi.org/10.1007/BF01580289), Part I, § I, nos. 1–6, pp. 336–341). Tkachev classified the cubic solutions of the eikonal equation ([Proc. Amer. Math. Soc. 138 (2010)](https://doi.org/10.1090/S0002-9939-10-10385-2), Theorem 1.1) and wrote them through cubic Jordan algebras ([J. Algebra 419 (2014)](https://doi.org/10.1016/j.jalgebra.2014.06.039), [arXiv:1211.7223v2](https://arxiv.org/abs/1211.7223v2), Theorem 1). In Tkachev's Theorem 1(α), the substitution $`X=\sqrt3\,\Theta`$ converts $`\mathrm{tr}(X^{\circ 2})/3`$ to $`\mathrm{tr}(\Theta^{\circ 2})`$ and $`\sqrt2\det X`$ to $`\sqrt6\,\mathrm{tr}(\Theta^{\circ 3})`$.

Tkachev posed the lower bound for harmonic cubics as a problem of Chebyshev type and proved it with its equality case ([arXiv:2610.13532v1](https://arxiv.org/abs/2610.13532v1), (1.2)–(1.3), Theorem 4.1 and (6.7)). In Remark 6.4 he noted that without harmonicity and with the Frobenius norm the question becomes the best rank-one approximation ratio problem of Agrachev, Kozhasov and Uschmajew ([SIAM J. Matrix Anal. Appl. 41 (2020)](https://arxiv.org/abs/1904.00488v2), Theorem 1.2), who found the ternary extremal. Banach's theorem is in [Studia Math. 7 (1938)](https://doi.org/10.4064/sm-7-1-36-44), §3, Hilfssatz 2, pp. 40–41. Blekherman's bound for nonnegative forms is in [Discrete Comput. Geom. 32 (2004)](https://doi.org/10.1007/s00454-004-1090-x), Theorem 6.3.

Hurwitz's 1898 theorem on the composition of quadratic forms and its unital form in Baez's [The octonions](https://arxiv.org/abs/math/0105155) (Theorem 1) are cited in the paper at Theorem 2.5. The division-algebra dimension theorem is [Bott and Milnor, Corollary 1, p. 87](https://doi.org/10.1090/S0002-9904-1958-10166-4). Adams's theorem is Theorem 1.1 of J. F. Adams, Vector fields on spheres, Ann. of Math. 75 (1962). Li, Nakatsukasa, Soma and Uschmajew ([arXiv:1707.02569v2](https://arxiv.org/abs/1707.02569v2)), Slofstra ([arXiv:1007.2248v2](https://arxiv.org/abs/1007.2248v2)) and Gowers and Hatami ([arXiv:1510.04085v2](https://arxiv.org/abs/1510.04085v2)) treat related orthogonal tensors and approximate representations. For the real-superfield continuation and the one-loop beta function see Liendo and Rong ([J. High Energy Phys. 2021(12) 033](https://doi.org/10.1007/JHEP12(2021)033), (1.1)–(1.2) and (2.1)). For exact linear families of orthogonal matrices see J. Radon, Lineare Scharen orthogonaler Matrizen ([Abh. Math. Sem. Univ. Hamburg 1 (1922), 1–14](https://doi.org/10.1007/BF02940576)). The Lean comments on Remark 5.8 cite Tkachev ([arXiv:1901.02765v3](https://arxiv.org/abs/1901.02765v3), proof of Proposition 3.5) for the splitting at an idempotent, and Fox and Tkachev ([arXiv:2611.41364v1](https://arxiv.org/abs/2611.41364v1), Theorems A and B) for the maximum sets and their tangent spaces.

Two Lake dependencies are earlier AI-generated work of the author. [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes/tree/1757cc7c89275ab7add4f8bbde4ca7171422bbc4) v1.0.2 ([PALOMAR-2026-11-27-000073](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000073&version=1), version 1, registered at v1.0.0, `38a79db212924d3f85f38d86277330d833f8c83f`, whose Lean sources, Lake files and toolchain are identical to v1.0.2) supplies the symmetric cubics with their Frobenius metric, the four model cubics, the harmonic and nonharmonic cases of the classification of cubics of constant energy, the one-loop potential and its gradient, the ambient Hessian formula used here to compute the normal Hessian at the Cartan orbit and the closed planes of the quaternionic model. [quaternionic-mub-bound](https://github.com/macgregor-sudo/quaternionic-mub-bound/tree/12f6e508223a02fe465e4fb7f0c8e454daf720f3) v1.0.0 ([PALOMAR-2026-12-10-000057](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000057&version=1), version 1) supplies `QuaternionicMUB.DimensionThree.maximum_four`, used only for Corollary 5.12.

Through cartan-cubic-planes the build also fetches [albert-sequential-measurements](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/10e5ca8ce341a1cb3a812569d3081005a40007c8) v2.0.0 ([PALOMAR-2026-11-27-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=1), version 1), earlier AI-generated work of the author. [Version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=2) of that entry registers the later v3.0.1, which is not used here. Version 2.0.0 supplies `CompositionAlgebra.hurwitz_classification`, adapted from [composition-algebras](https://github.com/ehrlich-b/composition-algebras/tree/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee) by Bryan Ehrlich (Apache-2.0, [PALOMAR-2026-08-29-000018](https://palomar-registry.org/entry?id=PALOMAR-2026-08-29-000018&version=1)). The notices of both dependencies credit their own sources.

The statement file and the library's copy of its definitions reproduce the complex and octonionic model definitions of cartan-cubic-planes v1.0.2, `src/CartanCubicPlanes/Challenge.lean`, whose Cayley–Dickson product, conjugation and Hermitian upper-entry coordinates come from the statement file of albert-sequential-measurements at `10e5ca8ce341a1cb3a812569d3081005a40007c8`, `src/Challenge.lean`. The library adapts the interval extension and polarization proofs from cartan-cubic-planes. The instance stating that real scalars commute with quaternion conjugation follows `ThirteenPlanes/Quaternionic/Definitions.lean` of cartan-cubic-planes. [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) gives revisions and licences.

The other registered packages by the same author, also AI-generated, are cited for context. Each is at version 1 of its registry entry. This repository takes no code directly from them.

- [albert-frame-triple-invariants](https://github.com/macgregor-sudo/albert-frame-triple-invariants/tree/dd06ef5d423a0e4a5d814d2c221e999b98887ee1) ([PALOMAR-2026-09-13-000001](https://palomar-registry.org/entry?id=PALOMAR-2026-09-13-000001&version=1)) on frames in the split Albert algebra.
- [compact-albert-recognition](https://github.com/macgregor-sudo/compact-albert-recognition/tree/40d3b344180d9ddb78aaa2876873377c1e631515) ([PALOMAR-2026-10-16-000013](https://palomar-registry.org/entry?id=PALOMAR-2026-10-16-000013&version=1)) on frames in the compact Albert algebra.
- [tight-39-code](https://github.com/macgregor-sudo/tight-39-code/tree/46f01c135aacea9003435e7f1dc99b4a69568e83) ([PALOMAR-2026-10-29-000034](https://palomar-registry.org/entry?id=PALOMAR-2026-10-29-000034&version=1)) on tight codes in the Cayley plane.
- [finite-quantum-memory](https://github.com/macgregor-sudo/finite-quantum-memory/tree/cfa30b0baf15776a75eb6007e1189391b1891b56) ([PALOMAR-2026-12-11-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000005&version=1)) on cones of squares in Jordan algebras.
- [projective-face-lattices](https://github.com/macgregor-sudo/projective-face-lattices/tree/d78acdbe78c750816e90d13c31c9cdddbb366f3d) ([PALOMAR-2026-12-18-000165](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000165&version=1)) on convex bodies whose faces form a projective space.
- [entangled-quantum-loops](https://github.com/macgregor-sudo/entangled-quantum-loops/tree/81731d98337fcb01dcb1898badad871b6e1f6fcd) ([PALOMAR-2026-12-23-000118](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000118&version=1)) on entangled quantum loops and the Cayley plane.

## Lean verification and licence

The project uses Lean 4.36.0 with Mathlib and the other dependencies pinned in [lake-manifest.json](lake-manifest.json). With the checked-in toolchain, run `lake exe cache get`, `lake build` and `lake build CartanCubicRigidity.Solution` in a checkout. The full build of version 1.0.0, which has the same Lean code, was tested locally with a 16 GiB memory limit. [comparator.json](comparator.json) selects the three declarations named above and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`, and the three compared declarations depend on these axioms only. The statement file contains intentional proof placeholders and the solution file contains the proved counterparts. To check the axioms, import `CartanCubicRigidity.Solution` and run `#print axioms` on each of the three declarations. As a negative control, the same query in a file importing `CartanCubicRigidity.Challenge` reports `sorryAx`, which the comparison rejects in a proof.

Robert R. MacGregor directed the work. The paper's text and mathematics were prepared with Claude (Fable 5.2, Opus 5.5), GPT (Astra 6.3, Sol 6.2) and Gemini 4 (Carbon, Neon), as its AI Statement says. Except for attributed material, the text, proofs and Lean code of this repository were generated by Anthropic Claude and OpenAI models. None of this content has been understood without AI interpretation. [ORCID 0009-0003-1734-8054](https://orcid.org/0009-0003-1734-8054)

The software is licensed under [Apache-2.0](LICENSE).
