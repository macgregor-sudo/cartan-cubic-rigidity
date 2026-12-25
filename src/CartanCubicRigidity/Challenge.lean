module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Cartan's cubics: the sharp lower bound, its rigidity, and the one-loop flow

Statements for real symmetric trilinear forms `T` on `ℝⁿ`, in coordinates. `sq T x` is the vector
`T(x,x)`, `reference T = ‖T‖² / (n(n+2)/2)` is the averaging lower bound for the peak of
`‖T(x,x)‖²` on the unit sphere, and `deviation T` is the largest relative departure of
`‖T(x,x)‖²` from that bound. The orbit consists of the cubics `√6 · Re tr X³` on traceless
Hermitian 3×3 matrices over `ℝ, ℂ, ℍ, 𝕆`, in every orthonormal basis.

* `theorem_A`: the bound, its equality case, a distance estimate, and the sharp gap `1/14`
  outside the four dimensions `5, 8, 14, 26`.
* `theorem_B`: the one-loop potential, its minimum, and convergence of its gradient flow from
  the sublevel `X ≤ 1/196`.
* `tolerant_hurwitz`: a bilinear product multiplying lengths up to a relative error.

## Source credits

Earlier AI-generated work of the author: [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes),
Apache-2.0, commit `1757cc7c89275ab7add4f8bbde4ca7171422bbc4`. The block from `ComplexMatrix3`
through `AlbertCartanForm` reproduces lines 80–144 of `src/CartanCubicPlanes/Challenge.lean`
in the namespace `Challenge.CartanRigidity`. The instance `realQuaternionStarModule` from
`src/ThirteenPlanes/Quaternionic/Definitions.lean` is local here and spells out `Quaternion ℝ`.
The octonion block follows `Octonion`, `octMul`, `octConj`, `Albert` and `albertMatrix` in
`src/Challenge.lean` of [albert-sequential-measurements](https://github.com/macgregor-sudo/albert-sequential-measurements),
earlier AI-generated work of the author, commit `10e5ca8ce341a1cb3a812569d3081005a40007c8`, Apache-2.0.

Thanks to the author and contributors of these formalizations.
“If I have seen further it is by standing on the sholders of Giants.” — Isaac Newton, letter to
Robert Hooke, 1676.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
open Metric Set Filter Topology

namespace Challenge.CartanRigidity

/-- Real field space with Euclidean norm. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Ordered coefficients, with the Frobenius norm including every permutation. -/
abbrev Tensor (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n × Fin n)

variable {n : ℕ}

/-- The adjacent transpositions generate every permutation of the three indices. -/
def Sym (T : Tensor n) : Prop :=
  ∀ i j k, T (i,j,k) = T (j,i,k) ∧ T (i,j,k) = T (i,k,j)

/-- The vector square `T(x,x)`, obtained by raising the last index. -/
def sq (T : Tensor n) (x : E n) : E n :=
  WithLp.toLp 2 fun k => ∑ i, ∑ j, T (i,j,k) * x i * x j

/-- The cubic form `T(x,x,x)`. -/
def cubic (T : Tensor n) (x : E n) : ℝ := ⟪sq T x, x⟫_ℝ

/-- The squared norm of a normalized Cartan tensor in its dimension. -/
def N (n : ℕ) : ℝ := n * ((n : ℝ) + 2) / 2

/-- The averaging lower bound on the peak of `‖T(x,x)‖²`. -/
def reference (T : Tensor n) := ‖T‖ ^ 2 / N n

/-- Peak of `‖T(x,x)‖²` over the unit sphere. -/
def peak (T : Tensor n) := ⨆ x : sphere (0 : E n) 1, ‖sq T x‖ ^ 2

/-- Uniform relative deviation from the averaging bound. Used only at nonzero tensors. -/
def deviation (T : Tensor n) :=
  ⨆ x : sphere (0 : E n) 1, |‖sq T x‖ ^ 2 / reference T - 1|

/-- The four Cartan dimensions. -/
def allowed (n : ℕ) : Prop := n = 5 ∨ n = 8 ∨ n = 14 ∨ n = 26

/-- Real traceless symmetric matrices. -/
def RealModel : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)) :=
  ((Matrix.traceLinearMap (Fin 3) ℝ ℝ).comp (selfAdjoint.submodule ℝ _).subtype).ker

/-- Real scalars commute with quaternion conjugation. As in the quaternionic definitions of
cartan-cubic-planes. -/
local instance realQuaternionStarModule : StarModule ℝ (Quaternion ℝ) where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

/-- Quaternionic traceless Hermitian matrices. -/
def QuatModel : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) (Quaternion ℝ))) :=
  ((Matrix.traceLinearMap (Fin 3) ℝ (Quaternion ℝ)).comp (selfAdjoint.submodule ℝ _).subtype).ker


/-- Complex matrices of size three. -/
abbrev ComplexMatrix3 := Matrix (Fin 3) (Fin 3) ℂ
/-- The real subspace of Hermitian matrices of size three over the complexes. -/
abbrev ComplexHermitian3 := selfAdjoint.submodule ℝ ComplexMatrix3
/-- The kernel of the matrix trace on the real space of complex Hermitian matrices. -/
def TracelessComplexHermitian3 : Submodule ℝ ComplexHermitian3 :=
  ((Matrix.traceLinearMap (Fin 3) ℝ ℂ).comp ComplexHermitian3.subtype).ker
/-- The matrix underlying a traceless complex Hermitian element. -/
def complexMatrix (x : TracelessComplexHermitian3) : ComplexMatrix3 := x.val.val

/-- Octonions as pairs of real quaternions. The Cayley–Dickson convention and
Hermitian upper-entry coordinates follow the Apache-2.0 Challenge accompanying
“On sequential ideal measurements in the exceptional Jordan algebra”. -/
abbrev Octonion := Quaternion ℝ × Quaternion ℝ
/-- The Cayley–Dickson product \((a,b)(c,d)=(ac-\bar d b, da+b\bar c)\). -/
def octMul (x y : Octonion) : Octonion :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)
/-- Octonion conjugation, which conjugates the first quaternion and negates the second. -/
def octConj (x : Octonion) : Octonion := (star x.1, -x.2)
/-- The real scalar embedded in the first quaternion of an octonion. -/
def octScalar (r : ℝ) : Octonion := ((r : Quaternion ℝ), 0)

/-- Real diagonal and upper entries in positions 01, 02, and 12 of an octonionic Hermitian matrix. -/
abbrev Hermitian3 := (Fin 3 → ℝ) × (Fin 3 → Octonion)
/-- The Hermitian matrix reconstructed from its real diagonal and upper entries. -/
def hermitianMatrix (x : Hermitian3) : Matrix (Fin 3) (Fin 3) Octonion :=
  ![![octScalar (x.1 0), x.2 0, x.2 1],
    ![octConj (x.2 0), octScalar (x.1 1), x.2 2],
    ![octConj (x.2 1), octConj (x.2 2), octScalar (x.1 2)]]
/-- The binary row-by-column matrix product with the indicated order of octonion factors. -/
def octMatrixMul (x y : Matrix (Fin 3) (Fin 3) Octonion) : Matrix (Fin 3) (Fin 3) Octonion :=
  fun i j => ∑ k, octMul (x i k) (y k j)
/-- The Hermitian Jordan product, given by half the sum of the two matrix products in opposite orders. -/
def jordanMul (x y : Hermitian3) : Hermitian3 :=
  let A := hermitianMatrix x
  let B := hermitianMatrix y
  let M := (1 / 2 : ℝ) • (octMatrixMul A B + octMatrixMul B A)
  (fun i => (M i i).1.re, ![M 0 1, M 0 2, M 1 2])
/-- The identity matrix in Hermitian coordinates. -/
def hermitianOne : Hermitian3 := (fun _ => 1, fun _ => 0)
/-- The sum of the three real diagonal entries. -/
def jordanTrace (x : Hermitian3) : ℝ := ∑ i, x.1 i
/-- The Jordan trace as a real linear map. -/
def jordanTraceLinear : Hermitian3 →ₗ[ℝ] ℝ where
  toFun := jordanTrace
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' r x := by simp [jordanTrace, Finset.mul_sum]
/-- The real trace-zero subspace of the octonionic Hermitian Jordan algebra. -/
def TracelessHermitian3 : Submodule ℝ Hermitian3 := jordanTraceLinear.ker

section CartanForms
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A complex Hermitian trace cube, transported by an isometry for the trace metric. -/
def ComplexCartanForm (W : V → ℝ) (scale : ℝ) : Prop :=
  ∃ I : V ≃ₗ[ℝ] TracelessComplexHermitian3,
    (∀ x y, ⟪x, y⟫_ℝ = (Matrix.trace (complexMatrix (I x) * complexMatrix (I y))).re) ∧
    ∀ x, W x = scale * (Matrix.trace (complexMatrix (I x) ^ 3)).re

/-- An octonionic Hermitian trace cube, transported by an isometry for the trace metric. -/
def AlbertCartanForm (W : V → ℝ) (scale : ℝ) : Prop :=
  ∃ I : V ≃ₗ[ℝ] TracelessHermitian3,
    (∀ x y, ⟪x, y⟫_ℝ = jordanTrace (jordanMul (I x) (I y))) ∧
    ∀ x, W x = scale * jordanTrace (jordanMul (jordanMul (I x) (I x)) (I x))

end CartanForms

/-- Unit-scale Cartan orbit, with the real trace pairing in all four cases. -/
def orbit (n : ℕ) : Set (Tensor n) := {T | Sym T ∧
  ((n = 5 ∧ ∃ I : E n ≃ₗ[ℝ] RealModel,
     (∀ x y, ⟪x, y⟫_ℝ = Matrix.trace ((I x).val.val * (I y).val.val)) ∧
     ∀ x, cubic T x = Real.sqrt 6 * Matrix.trace ((I x).val.val ^ 3)) ∨
   (n = 8 ∧ ComplexCartanForm (cubic T) (Real.sqrt 6)) ∨
   (n = 14 ∧ ∃ I : E n ≃ₗ[ℝ] QuatModel,
     (∀ x y, ⟪x, y⟫_ℝ = (Matrix.trace ((I x).val.val * (I y).val.val)).re) ∧
     ∀ x, cubic T x = Real.sqrt 6 * (Matrix.trace ((I x).val.val ^ 3)).re) ∨
   (n = 26 ∧ AlbertCartanForm (cubic T) (Real.sqrt 6)))}

/-- The cone, including its vertex even in dimensions with empty orbit. -/
def cone (n : ℕ) : Set (Tensor n) :=
  {T | T = 0 ∨ ∃ (c : ℝ) (C : Tensor n), C ∈ orbit n ∧ T = c • C}

/-- The nonzero ternary Chebyshev orbit at arbitrary scale. -/
def ternary (T : Tensor n) : Prop :=
  n = 3 ∧ ∃ (c : ℝ) (e : E n), c ≠ 0 ∧ ‖e‖ = 1 ∧
    ∀ x, cubic T x = c * (4 * ⟪e,x⟫_ℝ ^ 3 - 3 * ⟪e,x⟫_ℝ * ‖x‖ ^ 2)

/-- A. Peak, equality, uniform distance, sharp dimension gap and its attainment.
The minimizer quantifies over symmetric tensors of every nonzero strength. -/
theorem theorem_A (n : ℕ) (hn : 3 ≤ n) :
    (∀ T : Tensor n, Sym T → T ≠ 0 →
      reference T ≤ peak T ∧ (peak T = reference T ↔ T ∈ cone n) ∧
      (1/100 : ℝ) * infDist T (cone n) / ‖T‖ ≤ deviation T ∧
      (¬ allowed n → 1/14 ≤ deviation T ∧ (deviation T = 1/14 ↔ ternary T))) ∧
    (¬ allowed n → ∃ T : Tensor n, Sym T ∧ T ≠ 0 ∧
      (∀ S : Tensor n, Sym S → S ≠ 0 → deviation T ≤ deviation S) ∧
      (n = 3 → deviation T = 1/14) ∧ (4 ≤ n → 1/14 < deviation T)) := by sorry

/-- Gram matrix of the slices. -/
def gram (T : Tensor n) (i j : Fin n) : ℝ :=
  ∑ a, ∑ b, T (i,a,b) * T (j,a,b)

/-- Three contracted vertices with free indices i,j,k. -/
def triangle (T : Tensor n) (i j k : Fin n) : ℝ :=
  ∑ a, ∑ b, ∑ c, T (i,a,b) * T (j,a,c) * T (k,b,c)

/-- The quartic part of the potential in rescaled units. -/
def A4 (T : Tensor n) : ℝ :=
  3/8 * (∑ i, ∑ j, gram T i j ^ 2) +
  1/2 * (∑ i, ∑ j, ∑ k, T (i,j,k) * triangle T i j k)

/-- One-loop potential of the coupling. -/
def A (T : Tensor n) := -(‖T‖ ^ 2)/4 + A4 T
/-- The lower bound over every strength. -/
def floorA (n : ℕ) : ℝ := -N n / (4 * ((n : ℝ) + 10))
/-- Equilibrium scale for the unit Cartan cubic. -/
def scale (n : ℕ) : ℝ := Real.sqrt (2 / ((n : ℝ) + 10))
/-- Shape on the sphere of squared radius N. -/
def shape (T : Tensor n) : Tensor n := (Real.sqrt (N n) / ‖T‖) • T
/-- Quartic excess of the shape, for a nonzero coupling. -/
def X (T : Tensor n) : ℝ :=
  4/3 * (A4 (shape T) - N n * ((n : ℝ) + 10) / 16)

/-- The rescaled negative gradient on symmetric arrays. -/
def field (T : Tensor n) : Tensor n := WithLp.toLp 2 fun (i,j,k) =>
  T (i,j,k) / 2 - (∑ a, (T (i,j,a) * gram T a k +
    T (i,k,a) * gram T a j + T (j,k,a) * gram T a i)) / 2 - 2 * triangle T i j k

/-- The derivative is taken on one fixed half-line, including its initial endpoint. -/
def solves (T : Tensor n) (u : ℝ → Tensor n) : Prop :=
  u 0 = T ∧ ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (field (u s)) (Ici 0) s

/-- B. Global lower bound, gaps in dimensions other than 5, 8, 14 and 26, existence and uniqueness,
monotonicity and convergence. The distance concerns the starting shape. The length concerns the whole shape trajectory. -/
theorem theorem_B (n : ℕ) (hn : 3 ≤ n) (T : Tensor n) (hT : Sym T) :
    floorA n ≤ A T ∧ (A T = floorA n ↔ ∃ C ∈ orbit n, T = scale n • C) ∧
    (¬ allowed n → 1 / (66 * ((n : ℝ) + 10)^2) < A T - floorA n) ∧
    (T ≠ 0 →
      0 ≤ X T ∧ (¬ allowed n → 1/196 < X T) ∧
      (∃ u, solves T u) ∧
      (∀ u v, solves T u → solves T v → EqOn u v (Ici 0)) ∧
      ∀ u, solves T u →
        (∀ s ∈ Ici (0 : ℝ), Sym (u s) ∧ u s ≠ 0 ∧ 0 ≤ X (u s)) ∧
        AntitoneOn (X ∘ u) (Ici 0) ∧
        (X T ≤ 1/196 → allowed n ∧
          (∃ C ∈ orbit n, Tendsto u atTop (𝓝 (scale n • C))) ∧
          infDist (shape T) (orbit n) ≤ Real.sqrt (X T) / 2 ∧
          eVariationOn (shape ∘ u) (Ici 0) ≤ ENNReal.ofReal (2/3 * Real.sqrt (X T)))) := by sorry

/-- The underlying bilinear product. -/
abbrev ProductMap (d : ℕ) := E d →ₗ[ℝ] E d →ₗ[ℝ] E d
/-- Squared Frobenius norm of a bilinear map. -/
def cost {d : ℕ} (μ : ProductMap d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖μ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2
/-- The bound `t_j` on the relative error after `j` steps of the rounding, `j` counted from zero.
Each step replaces one matrix by its sign. -/
def t (ε : ℝ) (j : ℕ) := ε / (1 - (j : ℝ) * ε)
/-- The bound `r_j` on the change, in operator norm, of the matrix replaced in the next step. -/
def r (ε : ℝ) (j : ℕ) := 1 - Real.sqrt (1 - t ε j)
/-- The bound `b_j` on the operator norm of the diagonal block dropped from a remaining matrix. -/
def b (ε : ℝ) (j : ℕ) := t ε j / Real.sqrt (1 - t ε j)

/-- Tolerant Hurwitz theorem. A relative error at most `31/169` already forces the dimension.
One exact product realizes both distance bounds, including their small-error specializations. -/
theorem tolerant_hurwitz (d : ℕ) (hd : 1 ≤ d) (μ : ProductMap d) (ε : ℝ)
    (h : ∀ x y, |‖μ x y‖ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖y‖ ^ 2) :
    (ε ≤ 31/169 → d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧
    (ε < 1 / (d : ℝ) ∨ ε ≤ 1/16 →
      (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧ ε < 1 / (d : ℝ) ∧
      ∃ ν : ProductMap d, (∀ x y, ‖ν x y‖ = ‖x‖ * ‖y‖) ∧
        cost (μ - ν) / (d : ℝ)^2 ≤
          (∑ j ∈ Finset.range d, (r ε j ^ 2 + ((d-1-j : ℕ) : ℝ) * b ε j ^ 2)) / d ∧
        (∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖(μ - ν) x y‖ ≤ r ε (d-1) +
          ∑ j ∈ Finset.range (d-1), Real.sqrt (r ε j ^ 2 + b ε j ^ 2)) ∧
        (ε ≤ 1/16 → Real.sqrt (cost (μ - ν)) / d ≤ 4*ε ∧
          ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖(μ - ν) x y‖ ≤ 16*ε)) := by sorry

end Challenge.CartanRigidity
