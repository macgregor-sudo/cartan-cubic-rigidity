module

public import CubicRigidity.Core.Deviation
public import ThirteenPlanes.AllCubicSquares
public import ThirteenPlanes.EikonalRigidityStatements

/-!
# The one-loop potential, the shape and the quartic excess

In rescaled couplings `κ` the one-loop potential is (paper, equation (2.3))
`A(κ) = −¼‖κ‖²_F + A₄(κ)`, `A₄(κ) = (3/8) tr M_κ² + ½ 𝒫(κ)`,
with `M_κ` the double contraction and `𝒫` the tetrahedron contraction; this is
`ThirteenPlanes.aFunction`. Its floor over all cubics is
`A* = −n(n+2)/(8(n+10))` (`ThirteenPlanes.floorValue`), reached at scale `k`, `k² = 2/(n+10)`.

* `A4 κ = (3/8) tr M_κ² + ½ 𝒫(κ)`, with `aFunction κ = −¼‖κ‖² + A4 κ` (`aFunction_eq`);
* `kSq n = k² = 2/(n+10)` and `floorA n = −N/(4(n+10))`, equal to `floorValue n`;
* `shape κ = √N · κ/‖κ‖`, the projection to the sphere `‖κ‖² = N`;
* `X κ = (4/3)(A₄(shape κ) − N(n+10)/16)`, the quartic excess of the shape (paper, equation (2.4));
* `Solves κ₀ u`: `u` solves the flow `u' = rescaledField u` on `[0, ∞)` from `κ₀`, where
  `rescaledField κ = ½κ − ½(κ M_κ + two placements) − 2·triangle` is the field of
  cartan-cubic-planes (the negative gradient of `A` for the Frobenius metric).
  In these files the field is this right-hand side of the flow equation.

Main results: `A₄(cκ) = c⁴ A₄(κ)`; `‖shape κ‖² = N` for `κ ≠ 0`; `shape` and `X` are invariant
under positive scaling; `shape κ = κ` and the explicit value of `X κ` on the sphere `‖κ‖² = N`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The quartic part `A₄(κ) = (3/8) tr M_κ² + ½ 𝒫(κ)` of the one-loop potential in rescaled
units (paper, equation (2.3)). -/
def A4 (κ : SymmetricCubic V) : ℝ := 3 / 8 * κ.doubleTraceSq + 1 / 2 * κ.tetrahedron

/-- The square `k² = 2/(n+10)` of the equilibrium scale of the Cartan cubic (paper, equation (2.3)). -/
def kSq (n : ℕ) : ℝ := 2 / ((n : ℝ) + 10)

/-- The lower bound `A* = −N/(4(n+10)) = −n(n+2)/(8(n+10))` of the one-loop potential, called its
floor in these files (paper, equation (2.3)). -/
def floorA (n : ℕ) : ℝ := -N n / (4 * ((n : ℝ) + 10))

/-- The shape `√N · κ/‖κ‖` of a coupling, on the sphere of squared radius `N` (paper,
equation (2.4)). Equal to `0` at `κ = 0`. -/
def shape (κ : SymmetricCubic V) : SymmetricCubic V :=
  (Real.sqrt (N (Module.finrank ℝ V)) / ‖κ‖) • κ

/-- The quartic excess `X(κ) = (4/3)(A₄(shape κ) − N(n+10)/16)` of the shape (paper,
equation (2.4)). Meaningful for `κ ≠ 0`. -/
def X (κ : SymmetricCubic V) : ℝ :=
  4 / 3 * (A4 (shape κ) -
    N (Module.finrank ℝ V) * ((Module.finrank ℝ V : ℝ) + 10) / 16)

/-- `u` solves the one-loop flow `u' = rescaledField u` from `κ₀` on the fixed half-line
`[0, ∞)`, derivatives taken within the half-line (one-sided at the initial time). -/
def Solves (κ₀ : SymmetricCubic V) (u : ℝ → SymmetricCubic V) : Prop :=
  u 0 = κ₀ ∧ ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (rescaledField (u s)) (Ici 0) s

/-! ### The potential -/

/-- The A-function of cartan-cubic-planes is `−¼‖κ‖²_F + A₄(κ)`. -/
theorem aFunction_eq (κ : SymmetricCubic V) : aFunction κ = -(1 / 4) * ‖κ‖ ^ 2 + A4 κ := by
  rw [aFunction, A4, ← real_inner_self_eq_norm_sq, inner_eq_tensorPairing]
  ring

/-- The two expressions of the floor agree: `−N/(4(n+10)) = floorValue n`. -/
theorem floorA_eq_floorValue (n : ℕ) : floorA n = floorValue n := by
  have h : (n : ℝ) + 10 ≠ 0 := by positivity
  rw [floorA, floorValue, floorStrength, N]
  field_simp
  ring

theorem kSq_pos (n : ℕ) : 0 < kSq n := by
  unfold kSq; positivity

omit [FiniteDimensional ℝ V] in
/-- Coefficients scale linearly with the cubic. -/
theorem coefficient_smul {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (c : ℝ)
    (κ : SymmetricCubic V) : (c • κ).coefficient e = fun i j k => c * κ.coefficient e i j k := by
  funext i j k
  simp [coefficient]

theorem doubleTraceSq_smul (c : ℝ) (κ : SymmetricCubic V) :
    (c • κ).doubleTraceSq = c ^ 4 * κ.doubleTraceSq := by
  let e := stdOrthonormalBasis ℝ V
  rw [doubleTraceSq_eq e, doubleTraceSq_eq e, coefficient_smul, Coords.quadSum, Coords.quadSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Coords.quadTerm]
  ring

theorem tetrahedron_smul (c : ℝ) (κ : SymmetricCubic V) :
    (c • κ).tetrahedron = c ^ 4 * κ.tetrahedron := by
  let e := stdOrthonormalBasis ℝ V
  rw [tetrahedron_eq e, tetrahedron_eq e, coefficient_smul, Coords.tetSum, Coords.tetSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Coords.tetTerm]
  ring

/-- `A₄` is homogeneous of degree four: `A₄(cκ) = c⁴ A₄(κ)`. -/
theorem A4_smul (c : ℝ) (κ : SymmetricCubic V) : A4 (c • κ) = c ^ 4 * A4 κ := by
  rw [A4, A4, doubleTraceSq_smul, tetrahedron_smul]
  ring

/-! ### The shape -/

/-- The shape lies on the sphere `‖κ‖² = N` for `κ ≠ 0`. -/
theorem norm_shape_sq {κ : SymmetricCubic V} (hκ : κ ≠ 0) :
    ‖shape κ‖ ^ 2 = N (Module.finrank ℝ V) := by
  have hk : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  rw [shape, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hk.ne',
    Real.sq_sqrt (N_nonneg _)]

theorem shape_zero : shape (0 : SymmetricCubic V) = 0 := by
  rw [shape, smul_zero]

/-- The shape is invariant under positive scaling. -/
theorem shape_smul {c : ℝ} (hc : 0 < c) (κ : SymmetricCubic V) : shape (c • κ) = shape κ := by
  by_cases hκ : κ = 0
  · rw [hκ, smul_zero]
  have hk : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  rw [shape, shape, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  field_simp

/-- The quartic excess is invariant under positive scaling. -/
theorem X_smul {c : ℝ} (hc : 0 < c) (κ : SymmetricCubic V) : X (c • κ) = X κ := by
  rw [X, X, shape_smul hc]

/-- On the sphere `‖κ‖² = N` the shape is the coupling itself. -/
theorem shape_eq_self {κ : SymmetricCubic V} (hκ : ‖κ‖ ^ 2 = N (Module.finrank ℝ V)) :
    shape κ = κ := by
  by_cases h0 : κ = 0
  · rw [h0, shape_zero]
  have hk : 0 < ‖κ‖ := norm_pos_iff.mpr h0
  rw [shape, ← hκ, Real.sqrt_sq hk.le, div_self hk.ne', one_smul]

/-- On the sphere `‖κ‖² = N`, `X κ = (4/3)(A₄(κ) − N(n+10)/16)`. -/
theorem X_of_norm_sq_eq {κ : SymmetricCubic V} (hκ : ‖κ‖ ^ 2 = N (Module.finrank ℝ V)) :
    X κ = 4 / 3 * (A4 κ - N (Module.finrank ℝ V) * ((Module.finrank ℝ V : ℝ) + 10) / 16) := by
  rw [X, shape_eq_self hκ]

end

end CubicRigidity
