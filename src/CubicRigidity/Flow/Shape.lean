module

public import CubicRigidity.Flow.Shape.Homogeneity
public import CubicRigidity.Flow.Shape.Equations
public import CubicRigidity.Flow.Shape.Time

/-!
# Separating shape from size (paper, Lemma 6.9)

Let `κ` be a nonzero solution of the one-loop flow `κ̇ = −∇A(κ)`. Write `κ = ρ κ̂` with `ρ > 0`
and `‖κ̂‖² = N`, put `dτ/ds = ρ²`, `τ(0) = 0`. Then (6.6)
`κ̂' = −(3/4)∇_S X`, `X' = −(3/4)‖∇_S X‖²`, `(ρ²)' = 1 − (k⁻² + 6X/N)ρ²`;
`ρ²` is bounded above and away from zero; both times run to infinity; the trajectory exists
for all `s ≥ 0`.

This module collects:

* `CubicRigidity.Flow.Shape.Homogeneity`: `strengthSq κ = ρ² = ‖κ‖²/N`,
  `κ = √(ρ²) • shape κ`, homogeneity of `∇A₄` and `∇_S X`;
* `CubicRigidity.Flow.Shape.Equations`: the three equations in the time `s` (each with the factor
  `ρ²`), `X ≥ 0` and antitone, the explicit bounds
  `min(ρ₀², 1/(k⁻² + 6X(κ₀)/N)) ≤ ρ² ≤ max(ρ₀², k²)`;
* `CubicRigidity.Flow.Shape.Time`: the time `τ` (`flowTime`), its inverse, and (6.6) in `τ`.

Global existence and uniqueness are in `CubicRigidity.Flow.Existence`.

At the end, `Solves.shapeTrajectory` packages exactly what the convergence theorem (Theorem 6.10)
uses about the flow, as a `ShapeTrajectory` record.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set Filter

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- What a convergence argument uses about the trajectory `u` from `κ₀`, stated for the shape
curve `Y s = shape (u s)` and `ρ²(s) = strengthSq (u s)`, the strength divided by `N`, in the infrared
time `s ≥ 0` (paper, Lemma 6.9 in the time `s`). -/
structure ShapeTrajectory (κ₀ : SymmetricCubic V) (u : ℝ → SymmetricCubic V) : Prop where
  /-- `u = ρ • Y` with `ρ = √(ρ²)`. -/
  eq_smul_shape : ∀ s, 0 ≤ s → u s = Real.sqrt (strengthSq (u s)) • shape (u s)
  /-- The shape lies on the sphere `‖Y‖² = N`. -/
  norm_shape_sq : ∀ s, 0 ≤ s → ‖shape (u s)‖ ^ 2 = N (Module.finrank ℝ V)
  /-- The shape equation `Ẏ = ρ² · (−(3/4)∇_S X(Y))`. -/
  hasDerivWithinAt_shape : ∀ s, 0 ≤ s →
    HasDerivWithinAt (fun t => shape (u t))
      (strengthSq (u s) • (-(3 / 4 : ℝ) • sphereGradX (shape (u s)))) (Ici 0) s
  /-- The excess equation `d/ds X(Y) = −(3/4) ρ² ‖∇_S X(Y)‖²`. -/
  hasDerivWithinAt_X_shape : ∀ s, 0 ≤ s →
    HasDerivWithinAt (fun t => X (shape (u t)))
      (-(3 / 4) * strengthSq (u s) * ‖sphereGradX (shape (u s))‖ ^ 2) (Ici 0) s
  /-- The lower bound for `ρ²` is positive. -/
  strengthLower_pos : 0 < strengthLower κ₀
  /-- `ρ²` is bounded below: `min(ρ₀², 1/(k⁻² + 6X(κ₀)/N)) ≤ ρ²(s)`. -/
  strengthLower_le : ∀ s, 0 ≤ s → strengthLower κ₀ ≤ strengthSq (u s)
  /-- `ρ²` is bounded above: `ρ²(s) ≤ max(ρ₀², k²)`. -/
  strengthSq_le : ∀ s, 0 ≤ s → strengthSq (u s) ≤ max (strengthSq κ₀) (kSq (Module.finrank ℝ V))
  /-- `X(Y) ≥ 0`. -/
  X_shape_nonneg : ∀ s, 0 ≤ s → 0 ≤ X (shape (u s))
  /-- `X(Y)` is nonincreasing. -/
  antitoneOn_X_shape : AntitoneOn (fun t => X (shape (u t))) (Ici 0)
  /-- At the start, `Y(0) = shape κ₀`, so `X(Y(0)) = X(κ₀)`. -/
  shape_zero : shape (u 0) = shape κ₀

namespace Solves

variable {κ₀ : SymmetricCubic V} {u : ℝ → SymmetricCubic V}

/-- **Lemma 6.9, collected for Theorem 6.10.** Along the solution from `κ₀ ≠ 0`, the shape
`Y = shape u` stays on the sphere `‖Y‖² = N`, has derivative `ρ² · (−(3/4)∇_S X(Y))`, `X(Y)` has
derivative `−(3/4)ρ²‖∇_S X(Y)‖²` and is nonnegative and nonincreasing, and `ρ²` stays between
the explicit positive bounds `strengthLower κ₀` and `max(ρ₀², k²)`. -/
theorem shapeTrajectory (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) : ShapeTrajectory κ₀ u where
  eq_smul_shape s hs := eq_sqrt_strengthSq_smul_shape (hu.ne_zero hκ₀ hs)
  norm_shape_sq s hs := norm_shape_sq (hu.ne_zero hκ₀ hs)
  hasDerivWithinAt_shape s hs := hu.hasDerivWithinAt_shape hκ₀ hs
  hasDerivWithinAt_X_shape s hs :=
    (hu.hasDerivWithinAt_X hκ₀ hs).congr (fun t ht => X_shape (hu.ne_zero hκ₀ ht))
      (X_shape (hu.ne_zero hκ₀ hs))
  strengthLower_pos := CubicRigidity.strengthLower_pos hκ₀
  strengthLower_le s hs := hu.le_strengthSq hκ₀ hs
  strengthSq_le s hs := hu.strengthSq_le hκ₀ hs
  X_shape_nonneg s hs := by
    rw [X_shape (hu.ne_zero hκ₀ hs)]; exact hu.X_nonneg hκ₀ hs
  antitoneOn_X_shape := by
    intro a ha b hb hab
    simp only [X_shape (hu.ne_zero hκ₀ ha), X_shape (hu.ne_zero hκ₀ hb)]
    exact hu.antitoneOn_X hκ₀ ha hb hab
  shape_zero := by rw [hu.apply_zero]

end Solves

end

end CubicRigidity
