module

public import CubicRigidity.Flow.Squares.Residual
public import CubicRigidity.Flow.Squares.Gradient
public import CubicRigidity.Flow.Squares.Expansion
public import CubicRigidity.Flow.Squares.Floor

/-!
# A sum of squares for every coupling (paper, Lemma 6.3, and the identity (6.4) of Proposition 6.4)

This module collects:

* `CubicRigidity.Flow.Squares.Residual`: the residual `E(Y)` in a Euclidean direct sum, the sum of
  squares `‖E(Y)‖² = (4/3)A₄(Y) − ((n+10)/6)‖Y‖² + n(n+2)(n+10)/24 = (4/(3k⁴))(A(kY) − A*)`,
  the floor `A* ≤ A`, `‖E(T)‖² = X(T)` on `‖T‖² = N`, `X ≥ 0`, (6.3) `δ ≤ √X` with its
  equality case, (6.4) and the quartic lower bound on `A₄`;
* `CubicRigidity.Flow.Squares.Gradient`: `∇A₄`, Euler's identity, the radial identity, the bound
  by which the one-loop field points inward outside a ball, and the sphere gradient `∇_S X`;
* `CubicRigidity.Flow.Squares.Expansion`: `E(C + Y) = E(C) + D_C Y + Q(Y)`,
  `‖Q(Y)‖ ≤ √(7/6)‖Y‖²` and `⟪∇_S X(T), w⟫ = 2⟪E(T), D_T w⟫`;
* `CubicRigidity.Flow.Squares.Floor`: the zero set of `E` and the equality case
  `A(κ) = A* ↔ κ ∈ k • 𝒪` for `n ≥ 3`.
-/

@[expose] public section
