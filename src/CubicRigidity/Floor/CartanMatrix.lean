module

public import ThirteenPlanes.FourPlanes
public import ThirteenPlanes.Peirce.SlotNativeModel
public import ThirteenPlanes.Peirce.SlotQuaternionModel
public import ThirteenPlanes.RealDerivations.TraceBridge
public import ThirteenPlanes.Quaternionic.NativeTraceModel
public import ThirteenPlanes.NativeFramesCarrier

/-!
# The vector square of Cartan's cubics as a matrix

Paper, Lemma 3.2, first formula: for the Cartan cubic `C = √6 · Re tr X³` on the
traceless Hermitian `3 × 3` matrices over `ℝ, ℂ, ℍ, 𝕆` with the trace metric, the vector square
is `C(x,x) = √6 (Θ² − (‖Θ‖²/3) I)`, `Θ` the matrix of `x` (in the octonionic case `Θ²` is the
Jordan square `Θ ∘ Θ`).

## Main results

One statement for each of the four model cubics of the package cartan-cubic-planes, read through
the matrix of the model element:

* `CubicRigidity.realCartanCubic_squareMap_matrix` (real symmetric matrices, `realTraceMatrix`);
* `CubicRigidity.complexCartanCubic_squareMap_matrix` (complex Hermitian, `toMatrix`);
* `CubicRigidity.quaternionCartanCubic_squareMap_matrix` (quaternionic Hermitian, `traceMat`);
* `CubicRigidity.nativeCartanCubic_squareMap_albert` (the octonionic case in the Albert algebra,
  with the Jordan square).

## Method

Each model cubic is `√6` times the trace-free part of the Jordan product; the trace of `Θ²` is
`‖Θ‖²` for the trace metric.

## References

* É. Cartan, Sur des familles remarquables d'hypersurfaces isoparamétriques dans les espaces
  sphériques, Math. Z. 45 (1939), Part I §I.
-/

open scoped RealInnerProductSpace Matrix

@[expose] public section

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.Peirce

/-- **Lemma 3.2, complex model.** For `x` a traceless Hermitian `3 × 3` complex matrix
`Θ`, `C(x,x) = √6 (Θ² − (‖Θ‖²/3) I)`. -/
theorem complexCartanCubic_squareMap_matrix (x : TracelessHermitian3) :
    TracelessHermitian3.toMatrix (complexCartanCubic.squareMap x) =
      Real.sqrt 6 • (TracelessHermitian3.toMatrix x * TracelessHermitian3.toMatrix x -
        ((‖x‖ ^ 2 / 3 : ℝ) : ℂ) • (1 : ComplexMatrix3)) := by
  set X := TracelessHermitian3.toMatrix x
  -- The trace of `Θ²` is the real number `‖Θ‖²`.
  have htr : Matrix.trace (X * X) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    have hre : (Matrix.trace (X * X)).re = ‖x‖ ^ 2 :=
      (TracelessHermitian3.norm_sq_eq_tracePairing x).symm
    have hH : (X * X).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, x.isHermitian.eq]
    have hconj := hermitian_trace_conj hH
    apply Complex.ext
    · rw [hre, Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      have := congrArg Complex.im hconj
      rw [Complex.star_def, Complex.conj_im] at this
      linarith
  rw [complexCartanCubic, SymmetricCubic.squareMap_smul, map_smul, matrixEqualCubic_squareMap,
    TracelessHermitian3.toMatrix_square, tracelessSquare, traceFreePart, htr]
  congr 2
  push_cast
  rfl

/-- **Lemma 3.2, real model.** For `x` a traceless real symmetric `3 × 3` matrix `Θ`,
`C(x,x) = √6 (Θ² − (‖Θ‖²/3) I)`. -/
theorem realCartanCubic_squareMap_matrix (x : RealTracelessSymmetric3) :
    realTraceMatrix (realCartanCubic.squareMap x) =
      Real.sqrt 6 • (realTraceMatrix x * realTraceMatrix x -
        (‖x‖ ^ 2 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  open RealDerivations in
  have hsq : realCartanCubic.squareMap x =
      Real.sqrt 6 • readTraceZero (jordan (traceMatrix x) (traceMatrix x)) :=
    realCartan_product x x
  have hlin : ∀ y : RealTracelessSymmetric3, realTraceMatrix y = (traceMatrix y).val :=
    fun _ => rfl
  have hJ : (RealDerivations.jordan (RealDerivations.traceMatrix x)
      (RealDerivations.traceMatrix x)).val = realTraceMatrix x * realTraceMatrix x := by
    change (1 / 2 : ℝ) • (realTraceMatrix x * realTraceMatrix x +
      realTraceMatrix x * realTraceMatrix x) = _
    rw [← two_smul ℝ (realTraceMatrix x * realTraceMatrix x), smul_smul]
    norm_num
  have hnorm : Matrix.trace (realTraceMatrix x * realTraceMatrix x) = ‖x‖ ^ 2 := by
    rw [← realTraceMatrix_inner, real_inner_self_eq_norm_sq]
  rw [hsq, show realTraceMatrix (Real.sqrt 6 • _) =
      RealDerivations.realTraceLinear (Real.sqrt 6 • _) from rfl, map_smul]
  congr 1
  change (RealDerivations.traceMatrix (RealDerivations.readTraceZero _)).val = _
  rw [RealDerivations.traceMatrix_readTraceZero, RealDerivations.centerLinear_apply]
  change (RealDerivations.jordan _ _).val -
      (Matrix.trace (RealDerivations.jordan _ _).val / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = _
  rw [hJ, hnorm]

/-- **Lemma 3.2, quaternionic model.** For `x` a traceless Hermitian `3 × 3` quaternion
matrix `Θ`, `C(x,x) = √6 (Θ² − (‖Θ‖²/3) I)`. -/
theorem quaternionCartanCubic_squareMap_matrix (x : QuaternionicMUB.TracelessHilbert) :
    QuaternionicMUB.traceMat (quaternionCartanCubic.squareMap x) =
      Real.sqrt 6 • (QuaternionicMUB.traceMat x * QuaternionicMUB.traceMat x -
        (‖x‖ ^ 2 / 3) • (1 : QuaternionicMUB.QMat)) := by
  open QuaternionicMUB in
  have hx : ‖x‖ ^ 2 = rtrace (traceMat x * traceMat x) := by
    rw [← real_inner_self_eq_norm_sq, tracelessHilbert_inner]
    change traceForm (traceMat x) (traceMat x) = _
    rw [traceForm_eq_rtrace_mul]
  rw [quaternionCartanCubic, SymmetricCubic.squareMap_smul, map_smul, SymmetricCubic.squareMap,
    QuaternionicMUB.quaternionTraceCubic_L_matrix, QuaternionicMUB.jordan_self,
    QuaternionicMUB.centerMatrix, hx]

/-- **Lemma 3.2, octonionic model.** For `x` a traceless element `Θ` of the Albert
algebra, `C(x,x) = √6 (Θ ∘ Θ − (‖Θ‖²/3) 1)` with the Jordan product `∘`. -/
theorem nativeCartanCubic_squareMap_albert (x : NativeTraceless) :
    ((nativeCartanCubic.squareMap x : NativeTraceless) : Glennie.Albert) =
      Real.sqrt 6 • (Glennie.jordan x x - (‖x‖ ^ 2 / 3) • (1 : Glennie.Albert)) := by
  have hx : Glennie.trace (Glennie.jordan x x) = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  rw [nativeCartanCubic, SymmetricCubic.squareMap_smul, Submodule.coe_smul,
    nativeEqualCubic_square, nativeCenter_coe, Glennie.traceless, hx]

end

end CubicRigidity
