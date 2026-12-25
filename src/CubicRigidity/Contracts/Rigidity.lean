module

public import CubicRigidity.Core.Deviation
public import CubicRigidity.Core.Cartan
public import CubicRigidity.Core.Frame
public import CubicRigidity.Tools.SignStep
public import ThirteenPlanes.HessianSpectrum.SquaresInvariance

/-!
# The statements of the rigidity section

Closed propositions (`def … : Prop`) for the rigidity section of the paper (§5: Lemma 5.1,
Lemma 5.2, (5.3), Lemma 5.4, Lemma 5.5, Theorem 5.6, Lemma 5.7, (5.10), Theorem 5.9,
Corollary 5.10), together with the three statements of the earlier sections that the rigidity
proofs consume (Proposition 3.3, Proposition 3.7, and the five-direction dimension step
that replaces the theorem of Bott and Milnor, or Adams's theorem, in Lemma 5.5). This file contains
definitions only: no theorem is stated here.
Each statement is proved in its own module, either outright or as an implication from other
statements, and `CubicRigidity.Main.Assembly` applies the implications in dependency order.

## Layout

The standing hypotheses of §5.1 are `Standing T δ`: `n ≥ 4`, `‖T‖² = N`, `δ(T) ≤ δ ≤ 1/14`.
Every printed bound of the section is increasing in `δ`, so the statements allow any `δ` between
`δ(T)` and `1/14` (the paper takes `δ = δ(T)`).

At a unit maximizer `e` of `f_T`, with a frame `F : Frame T e` (`e⊥ = U ⊕ V`, both invariant
under `A = T(e,·)`), the section produces in turn:

* `SplitSpec T e F δ` (Lemma 5.1, Lemma 5.2), produced by `SplitRule`;
* `BlockBounds T F δ` (5.3), produced by `BlocksRule`;
* `PencilBounds T F δ` (Lemma 5.4, (5.5)), produced by `PencilRule`;
* `SharpPencilSpec T e F` (the sharper pencil bounds of the formal proof), produced by `SharpPencilRule`;
* `ProductSpec T F δ` (Lemma 5.5), produced by `ProductRule` (whose proof uses
  `PencilDimRule`).

Each of these statements takes all earlier specifications as hypotheses, for every frame
satisfying them, so that each is proved independently. `SpineRule` states the whole chain.
Then `ExactCubicRule` (Lemma 5.7, (5.10)), `GapRule` (Theorem 5.6), `StabRule` (Theorem 5.9),
`RigidityRule` (Corollary 5.10), `TernaryRule` (Proposition 3.7) and `FloorRule` (Proposition 3.3).

All statements quantify over finite-dimensional real inner product spaces in universe `0`.

## References

* Tkachev (2010), on the cubic eikonal equation, Proposition 2.1 and §3 (3.1)–(3.8): the exact
  splitting at an idempotent that Lemma 5.1 perturbs (as cited in the paper, §5.1).
* Banach (1938), §3, Hilfssatz 2: the trilinear norm of a symmetric form equals its largest
  absolute value on equal unit arguments, used in (5.3) with constant one.
* Cartan (1939) and Tkachev (2010, Theorem 1.1): the classification behind Proposition 3.3 and the
  orbit membership in Lemma 5.7.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-! ### Standing hypotheses and the trace vector -/

/-- **Standing hypotheses of §5** (paper, start of §5.1). The space has dimension `n ≥ 4`, the
cubic is normalized by `‖T‖² = N = n(n+2)/2` (so `r_T = 1`), and `δ` is an upper bound for the
deviation with `δ ≤ 1/14`. The paper takes `δ = δ(T)`; every bound below is increasing in `δ`,
so any `δ ∈ [δ(T), 1/14]` is allowed. -/
def Standing {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : SymmetricCubic E) (δ : ℝ) : Prop :=
  4 ≤ finrank ℝ E ∧ ‖T‖ ^ 2 = N (finrank ℝ E) ∧ deviation T ≤ δ ∧ δ ≤ 1 / 14

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Splitting at a maximum (Lemma 5.1, Lemma 5.2) -/

/-- **Splitting at a maximizer** (paper, Lemma 5.1 and Lemma 5.2). With
`a = f_T(e)`, `A = T(e,·)` and the frame `e⊥ = U ⊕ V`:

* `T(e,e) = a e`, `a > 0`, `|a − 1| ≤ 0.51 δ`;
* `A` preserves `e⊥`;
* (5.1), on vectors: `‖2A²y + aAy − y‖ ≤ 3δ‖y‖` and `|T(Ay,y,y)| ≤ δ‖y‖³` for `y ⊥ e`
  (the printed unit-vector form, made homogeneous);
* the eigenvalues of `A` on `U` lie within `1.26δ` of `1/2` and on `V` within `1.26δ` of `−1`,
  stated as operator bounds `‖(A − ½)u‖ ≤ 1.26δ‖u‖`, `‖(A + 1)v‖ ≤ 1.26δ‖v‖` (equivalent for
  the symmetric restrictions);
* Lemma 5.2: `‖h(T)‖ ≤ √(n(n+2)δ) < n/3`, and `p = dim U > 0`.

Reading chosen: `U`, `V` are any `A`-invariant orthogonal splitting of `e⊥` with these
spectral bounds; since `1.26δ ≤ 0.09`, they are then the spectral spaces of the paper. -/
def SplitSpec (T : SymmetricCubic E) (e : E) (F : Frame T e) (δ : ℝ) : Prop :=
  T.squareMap e = cubicForm T e • e ∧
  0 < cubicForm T e ∧
  |cubicForm T e - 1| ≤ 51 / 100 * δ ∧
  (∀ y : E, ⟪e, y⟫ = 0 → ⟪e, T.L e y⟫ = 0) ∧
  (∀ y : E, ⟪e, y⟫ = 0 →
    ‖(2 : ℝ) • T.L e (T.L e y) + cubicForm T e • T.L e y - y‖ ≤ 3 * δ * ‖y‖) ∧
  (∀ y : E, ⟪e, y⟫ = 0 → |T.apply (T.L e y) y y| ≤ δ * ‖y‖ ^ 3) ∧
  (∀ u : F.U, ‖(F.AU - (1 / 2 : ℝ) • 1) u‖ ≤ 126 / 100 * δ * ‖u‖) ∧
  (∀ v : F.V, ‖(F.AV + 1) v‖ ≤ 126 / 100 * δ * ‖v‖) ∧
  ‖T.trVector‖ ≤ Real.sqrt (finrank ℝ E * (finrank ℝ E + 2) * δ) ∧
  ‖T.trVector‖ < finrank ℝ E / 3 ∧
  0 < finrank ℝ F.U

/-- **Statement of Lemma 5.1 and Lemma 5.2.** Under the standing hypotheses a unit maximizer of
`f_T` exists, and at **every** unit maximizer `e` there is a frame satisfying `SplitSpec`. -/
def SplitRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : SymmetricCubic E) (δ : ℝ), Standing T δ →
    (∃ e : E, UnitMax T e) ∧
    ∀ e : E, UnitMax T e → ∃ F : Frame T e, SplitSpec T e F δ

/-! ### Block bounds (5.3) -/

/-- **Block bounds** (paper, equation (5.3)): `‖T_UUU‖_× ≤ 2.5δ`, `‖T_UVV‖_× ≤ 2.5δ`,
`‖T_VVV‖_× ≤ 1.1δ`, where `‖·‖_×` is the supremum of `|T(x,y,z)|` over unit arguments in the
named blocks (Core's `BlockBound`, homogeneous form). The remaining block `UUV` is the pencil. -/
def BlockBounds (T : SymmetricCubic E) {e : E} (F : Frame T e) (δ : ℝ) : Prop :=
  BlockBound T F.U F.U F.U (5 / 2 * δ) ∧
  BlockBound T F.U F.V F.V (5 / 2 * δ) ∧
  BlockBound T F.V F.V F.V (11 / 10 * δ)

/-- **Statement of (5.3).** For every unit maximizer and every frame satisfying `SplitSpec`,
the block bounds hold (by Banach's theorem with constant one on the symmetrization of
`T(A·,·,·)`, Banach 1938 §3 Hilfssatz 2). -/
def BlocksRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : SymmetricCubic E) (δ : ℝ) (e : E) (F : Frame T e),
    Standing T δ → UnitMax T e → SplitSpec T e F δ → BlockBounds T F δ

/-! ### The pencil (Lemma 5.4) -/

/-- **Pencil bounds** (paper, Lemma 5.4, (5.5)), for the pencil
`P = F.pencil` (`⟪P(v)u, w⟫ = 2T(u,w,v)/√3`, (5.4)):

* `q = dim V ≥ 2`;
* `‖P(v)² − I‖ ≤ 5δ` for unit `v`, stated on vectors: `|‖P(v)u‖² − ‖v‖²‖u‖²| ≤ 5δ‖v‖²‖u‖²`
  (equivalent for the symmetric `P(v)`);
* `Σᵢ ⟪P(vᵢ)u, u⟫² > 2/3` for every orthonormal basis `(vᵢ)` of `V` and unit `u ∈ U`. -/
def PencilBounds (T : SymmetricCubic E) {e : E} (F : Frame T e) (δ : ℝ) : Prop :=
  2 ≤ finrank ℝ F.V ∧
  (∀ (v : F.V) (u : F.U),
    |‖F.pencil v u‖ ^ 2 - ‖v‖ ^ 2 * ‖u‖ ^ 2| ≤ 5 * δ * ‖v‖ ^ 2 * ‖u‖ ^ 2) ∧
  (∀ (ι : Type) [Fintype ι] (b : OrthonormalBasis ι ℝ F.V) (u : F.U), ‖u‖ = 1 →
    2 / 3 < ∑ i, ⟪F.pencil (b i) u, u⟫ ^ 2)

/-- **Statement of Lemma 5.4.** For every unit maximizer and every frame satisfying `SplitSpec`
and `BlockBounds`, the pencil bounds hold. -/
def PencilRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : SymmetricCubic E) (δ : ℝ) (e : E) (F : Frame T e),
    Standing T δ → UnitMax T e → SplitSpec T e F δ → BlockBounds T F δ → PencilBounds T F δ

/-! ### Sharp pencil bounds for the dimension argument -/

/-- **Sharp pencil bounds at a maximizer** (see the dimension argument in the
formalization appendix). With `a = f_T(e)` and `P = F.pencil`:

* `⟪Ax, x⟫ ≤ 0.502 a ‖x‖²` for `x ∈ U` (average `f_T(10e ± x)` and use maximality);
* for unit `x ∈ U` and every orthonormal basis `(vᵢ)` of `V`,
  `0.835 < Σᵢ ⟪P(vᵢ)x, x⟫² < 1.205` (the squared norm of `v ↦ ⟪P(v)x, x⟫`);
* `Bounds P 0.69 1.205` (SignStep): `0.69·1.205 ‖v‖²‖x‖² ≤ ‖P(v)x‖² ≤ 1.205 ‖v‖²‖x‖²`, by the
  compact-minimum argument. `0.69 · 1.205 = 0.83145 ≤ 0.835`. -/
def SharpPencilSpec (T : SymmetricCubic E) (e : E) (F : Frame T e) : Prop :=
  (∀ x : E, x ∈ F.U → ⟪T.L e x, x⟫ ≤ 502 / 1000 * cubicForm T e * ‖x‖ ^ 2) ∧
  (∀ (ι : Type) [Fintype ι] (b : OrthonormalBasis ι ℝ F.V) (x : F.U), ‖x‖ = 1 →
    835 / 1000 < ∑ i, ⟪F.pencil (b i) x, x⟫ ^ 2 ∧
      ∑ i, ⟪F.pencil (b i) x, x⟫ ^ 2 < 1205 / 1000) ∧
  Bounds F.pencil (69 / 100) (1205 / 1000)

/-- **Statement of the sharp pencil bounds.** For every unit maximizer and every frame satisfying
the split, block and pencil specifications, `SharpPencilSpec` holds. -/
def SharpPencilRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : SymmetricCubic E) (δ : ℝ) (e : E) (F : Frame T e),
    Standing T δ → UnitMax T e → SplitSpec T e F δ → BlockBounds T F δ →
    PencilBounds T F δ → SharpPencilSpec T e F

/-! ### The dimension step replacing the theorem of Bott and Milnor, or Adams's theorem -/

/-- **Dimension step for a nearly exact symmetric pencil** (the elementary five-direction
argument for Lemma 5.5 in the formalization appendix). For real inner
product spaces `U`, `V` with `dim U = 2m`, `dim V = m + 1`, `m > 0`, and a linear pencil `P` of
symmetric operators on `U` with `0.69 B ‖v‖²‖u‖² ≤ ‖P(v)u‖² ≤ B ‖v‖²‖u‖²` (`B > 0`), one has
`m ∈ {1, 2, 4, 8}`. -/
def PencilDimRule : Prop :=
  ∀ (U V : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (m : ℕ) (B : ℝ) (P : V →ₗ[ℝ] Module.End ℝ U),
    0 < m → 0 < B → finrank ℝ U = 2 * m → finrank ℝ V = m + 1 →
    (∀ v, (P v).IsSymmetric) → Bounds P (69 / 100) B →
    m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8

/-! ### The product of Lemma 5.5 -/

/-- **The product of Lemma 5.5.** With `P = F.pencil` there is `m > 0`
such that `p = dim U = 2m`, `q = dim V = m + 1`, `n = 3m + 2`, `m ∈ {1,2,4,8}` and
`n ∈ {5,8,14,26}`; and for every unit `v₀ ∈ V`, with `J = sign P(v₀)` (SignStep's `signOp`),
`U₊ = posSpace J`, `U₋ = negSpace J`, `Z = v₀⊥ ∩ V` and `π₋` the orthogonal projection of `U`
onto `U₋`:

* `dim U₊ = dim U₋ = dim Z = m` (three carriers of equal rank for the exact product);
* the projected product `(z, x) ↦ π₋ P(z) x` on `Z × U₊` satisfies (5.7),
  `(1 − 5δ/(1 − 5δ)) ‖z‖²‖x‖² ≤ ‖π₋P(z)x‖² ≤ (1 + 5δ) ‖z‖²‖x‖²`,
  and hence has relative squared-length error at most `5δ/(1 − 5δ)`:
  `|‖π₋P(z)x‖² − ‖z‖²‖x‖²| ≤ 5δ/(1 − 5δ) ‖z‖²‖x‖²`.

Here `L_z x = π₋ P(z) x` is the printed "lower-left block of `P(z)`", and the bounds are stated
on all of `Z × U₊` in homogeneous form. -/
def ProductSpec (T : SymmetricCubic E) {e : E} (F : Frame T e) (δ : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    finrank ℝ F.U = 2 * m ∧ finrank ℝ F.V = m + 1 ∧ finrank ℝ E = 3 * m + 2 ∧
    (m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8) ∧ allowed (finrank ℝ E) ∧
    ∀ v₀ : F.V, ‖v₀‖ = 1 →
      finrank ℝ (posSpace (signOp (F.pencil v₀))) = m ∧
      finrank ℝ (negSpace (signOp (F.pencil v₀))) = m ∧
      finrank ℝ (ℝ ∙ v₀)ᗮ = m ∧
      ∀ z : F.V, ⟪v₀, z⟫ = 0 → ∀ x : F.U, x ∈ posSpace (signOp (F.pencil v₀)) →
        ((1 - 5 * δ / (1 - 5 * δ)) * ‖z‖ ^ 2 * ‖x‖ ^ 2 ≤
            ‖(negSpace (signOp (F.pencil v₀))).starProjection (F.pencil z x)‖ ^ 2 ∧
          ‖(negSpace (signOp (F.pencil v₀))).starProjection (F.pencil z x)‖ ^ 2 ≤
            (1 + 5 * δ) * ‖z‖ ^ 2 * ‖x‖ ^ 2) ∧
        |‖(negSpace (signOp (F.pencil v₀))).starProjection (F.pencil z x)‖ ^ 2 -
            ‖z‖ ^ 2 * ‖x‖ ^ 2| ≤ 5 * δ / (1 - 5 * δ) * ‖z‖ ^ 2 * ‖x‖ ^ 2

/-- **Statement of Lemma 5.5.** For every unit maximizer and every frame satisfying the split,
block, pencil and sharp pencil specifications, `ProductSpec` holds. Its proof uses
`PencilDimRule` (as `productRule_of (h : PencilDimRule) : ProductRule`) for the clause
`m ∈ {1,2,4,8}`, applied to `F.pencil` with `B = 1.205` once the ranks are proved. -/
def ProductRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : SymmetricCubic E) (δ : ℝ) (e : E) (F : Frame T e),
    Standing T δ → UnitMax T e → SplitSpec T e F δ → BlockBounds T F δ →
    PencilBounds T F δ → SharpPencilSpec T e F → ProductSpec T F δ

/-- **The whole splitting chain** (Lemma 5.1 through Lemma 5.5), as used by Theorem 5.6,
Theorem 5.9, Remark 5.8 and the flow section. Under the standing hypotheses a unit maximizer
exists, and at every unit maximizer there is one frame carrying all five specifications. It is
proved from `SplitRule`, `BlocksRule`, `PencilRule`, `SharpPencilRule` and
`ProductRule`. -/
def SpineRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : SymmetricCubic E) (δ : ℝ), Standing T δ →
    (∃ e : E, UnitMax T e) ∧
    ∀ e : E, UnitMax T e → ∃ F : Frame T e,
      SplitSpec T e F δ ∧ BlockBounds T F δ ∧ PencilBounds T F δ ∧
      SharpPencilSpec T e F ∧ ProductSpec T F δ

/-! ### The normal form and its distance from `T` (Lemma 5.7, (5.10)) -/

/-- An **exact pencil**: a linear pencil of symmetric operators on `U` with `Q(v)² = ‖v‖² I`
(paper, Lemma 5.7). -/
def ExactPencil {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Q : V →ₗ[ℝ] Module.End ℝ U) : Prop :=
  (∀ v, (Q v).IsSymmetric) ∧ ∀ v, Q v * Q v = (‖v‖ ^ 2 : ℝ) • (1 : Module.End ℝ U)

/-- The **normal-form cubic polynomial** of an exact pencil on a frame (paper, equation (5.9)):
writing `x = s e + u + v` with `s = ⟪e, x⟫`, `u ∈ U`, `v ∈ V`,
`f_C(x) = s³ + 3s(‖u‖²/2 − ‖v‖²) + (3√3/2) ⟪Q(v)u, u⟫`. -/
def normalFormPoly {T : SymmetricCubic E} {e : E} (F : Frame T e)
    (Q : F.V →ₗ[ℝ] Module.End ℝ F.U) (x : E) : ℝ :=
  ⟪e, x⟫ ^ 3 +
    3 * ⟪e, x⟫ * (‖F.U.orthogonalProjectionOnto x‖ ^ 2 / 2 -
      ‖F.V.orthogonalProjectionOnto x‖ ^ 2) +
    3 * Real.sqrt 3 / 2 *
      ⟪Q (F.V.orthogonalProjectionOnto x) (F.U.orthogonalProjectionOnto x),
        F.U.orthogonalProjectionOnto x⟫

/-- **Statement of Lemma 5.7 and (5.10).** Let `e` be a unit vector with a frame
`e⊥ = U ⊕ V` (for any cubic `T`), `dim U = 2m`, `dim V = m + 1`, `m > 0`, and `Q` an exact
pencil on `U` with coefficients in `V`. Then

* a cubic `C` with `f_C = normalFormPoly F Q` exists (it is unique by polarization), and every
  such `C` lies in `orbit E` (Lemma 5.7);
* (5.10): if moreover `T(e,e) = a e` with `a = f_T(e)`, then for all orthonormal bases
  `(uᵢ)` of `U` and `(vⱼ)` of `V`,
  `‖T − C‖² = (a − 1)² + 3‖A − A₀‖² + ‖S‖² + (9/4) Σⱼ ‖P(vⱼ) − Q(vⱼ)‖²`, where
  `A₀ = ½ I_U ⊕ (−I_V)`, `‖A − A₀‖² = Σᵢ‖(A − ½)uᵢ‖² + Σⱼ‖(A + 1)vⱼ‖²`,
  `‖S‖² = Σ T(uᵢ,uⱼ,uₖ)² + 3 Σ T(uᵢ,vⱼ,vₖ)² + Σ T(vᵢ,vⱼ,vₖ)²` (the `UUU, UVV, VVV` blocks with
  all placements), and `‖P(vⱼ) − Q(vⱼ)‖² = Σᵢ ‖(P(vⱼ) − Q(vⱼ))uᵢ‖²` (Frobenius norms).

The cubic is characterized by its cubic form, which determines it by polarization. -/
def ExactCubicRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : SymmetricCubic E) (e : E) (F : Frame T e) (m : ℕ)
    (Q : F.V →ₗ[ℝ] Module.End ℝ F.U),
    ‖e‖ = 1 → 0 < m → finrank ℝ F.U = 2 * m → finrank ℝ F.V = m + 1 → ExactPencil Q →
    (∃ C : SymmetricCubic E, ∀ x, cubicForm C x = normalFormPoly F Q x) ∧
    ∀ C : SymmetricCubic E, (∀ x, cubicForm C x = normalFormPoly F Q x) →
      C ∈ orbit E ∧
      (T.squareMap e = cubicForm T e • e →
        ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
          (bU : OrthonormalBasis ι ℝ F.U) (bV : OrthonormalBasis κ ℝ F.V),
          ‖T - C‖ ^ 2 =
            (cubicForm T e - 1) ^ 2 +
            3 * (∑ i, ‖(F.AU - (1 / 2 : ℝ) • 1) (bU i)‖ ^ 2 +
              ∑ j, ‖(F.AV + 1) (bV j)‖ ^ 2) +
            (∑ i, ∑ j, ∑ k, T.apply (bU i) (bU j) (bU k) ^ 2 +
              3 * ∑ i, ∑ j, ∑ k, T.apply (bU i) (bV j) (bV k) ^ 2 +
              ∑ i, ∑ j, ∑ k, T.apply (bV i) (bV j) (bV k) ^ 2) +
            9 / 4 * ∑ j, ∑ i, ‖(F.pencil (bV j) - Q (bV j)) (bU i)‖ ^ 2)

/-! ### The averaging bound and dimension three, as used by the rigidity proofs -/

/-- `T` is a **ternary cubic**: a nonzero multiple of an orthogonal transform of
`f_3 = s³ − 3s|y|²`, i.e. `f_T(x) = c(4⟪e,x⟫³ − 3⟪e,x⟫‖x‖²)` for a unit `e` and `c ≠ 0`
(`x = s e + y` with `y ⊥ e` gives `s³ − 3s‖y‖² = 4s³ − 3s‖x‖²`). -/
def IsTernary (T : SymmetricCubic E) : Prop :=
  ∃ (e : E) (c : ℝ), ‖e‖ = 1 ∧ c ≠ 0 ∧
    ∀ x : E, cubicForm T x = c * (4 * ⟪e, x⟫ ^ 3 - 3 * ⟪e, x⟫ * ‖x‖ ^ 2)

/-- **Statement of Proposition 3.7.** In dimension three every nonzero cubic has `δ(T) ≥ 1/14`, with
equality exactly for the ternary cubics. It also asserts that a nonzero
ternary cubic exists in dimension three (Example 3.6), which gives attainment in `GapRule`. -/
def TernaryRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    finrank ℝ E = 3 →
    (∀ T : SymmetricCubic E, T ≠ 0 →
      1 / 14 ≤ deviation T ∧ (deviation T = 1 / 14 ↔ IsTernary T)) ∧
    ∃ T : SymmetricCubic E, T ≠ 0 ∧ IsTernary T

/-- **Statement of Proposition 3.3** (peak form). For `n ≥ 3` and `T ≠ 0`, `r_T ≤ max ‖T(x,x)‖²` on the
unit sphere, with equality exactly when `T` lies in the Cartan cone. -/
def FloorRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    3 ≤ finrank ℝ E → ∀ T : SymmetricCubic E, T ≠ 0 →
      reference T ≤ peak T ∧ (reference T = peak T ↔ T ∈ cone E)

/-! ### The gap theorem, the distance bound (Theorem 5.9) and rigidity -/

/-- **Statement of Theorem 5.6** (5.8). In every dimension `n ≥ 3` outside `{5, 8, 14, 26}`:

* every nonzero cubic has `δ(T) ≥ 1/14`;
* equality holds exactly when `n = 3` and `T` is ternary;
* the minimum of `δ` over nonzero cubics is attained.

Together these give `inf_n min_T δ(T) = 1/14`, attained only by the ternary cubic (and the
minimum exceeds `1/14` for each such `n ≥ 4`). -/
def GapRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    3 ≤ finrank ℝ E → ¬ allowed (finrank ℝ E) →
    (∀ T : SymmetricCubic E, T ≠ 0 →
      1 / 14 ≤ deviation T ∧ (deviation T = 1 / 14 ↔ finrank ℝ E = 3 ∧ IsTernary T)) ∧
    ∃ T₀ : SymmetricCubic E, T₀ ≠ 0 ∧
      ∀ T : SymmetricCubic E, T ≠ 0 → deviation T₀ ≤ deviation T

/-- **Statement of Theorem 5.9.** For `n ≥ 3` and a nonzero cubic with `δ(T) ≤ 1/100`, the dimension
is one of `5, 8, 14, 26`, and some `C` in the Cartan orbit satisfies
`‖T − √r_T C‖ ≤ 13 δ(T) ‖T‖` (an actual approximant, which gives the printed minimum). -/
def StabRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    3 ≤ finrank ℝ E → ∀ T : SymmetricCubic E, T ≠ 0 → deviation T ≤ 1 / 100 →
      allowed (finrank ℝ E) ∧
      ∃ C ∈ orbit E, ‖T - Real.sqrt (reference T) • C‖ ≤ 13 * deviation T * ‖T‖

/-- **Statement of Corollary 5.10.** For `n ≥ 3` and every nonzero cubic,
`δ(T) ≥ (1/100) dist(T, 𝒞_n)/‖T‖`, the distance to the Cartan cone in the Frobenius norm. -/
def RigidityRule : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    3 ≤ finrank ℝ E → ∀ T : SymmetricCubic E, T ≠ 0 →
      1 / 100 * Metric.infDist T (cone E) / ‖T‖ ≤ deviation T

end

end CubicRigidity
