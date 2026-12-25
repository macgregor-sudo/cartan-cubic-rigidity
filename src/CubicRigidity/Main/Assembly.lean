module

public import CubicRigidity.Rigidity.Gap
public import CubicRigidity.Floor.Ternary
public import CubicRigidity.Rigidity.ExactCubic
public import CubicRigidity.Rigidity.Stab

/-!
# The gap theorem, the distance bound and the rigidity corollary

Theorem 5.6, Theorem 5.9 and Corollary 5.10, in the forms `GapRule`, `StabRule` and
`RigidityRule` of `CubicRigidity.Contracts.Rigidity`. Each was proved as an implication from other
statements; here the implications are applied in dependency order.
-/

@[expose] public section

namespace CubicRigidity

/-- **The gap theorem** (Theorem 5.6): outside the dimensions `5, 8, 14, 26` every nonzero cubic in
dimension `n ≥ 3` has deviation at least `1/14`, with equality exactly for the ternary cubic in
dimension three, and the minimum is attained. -/
theorem gapRule : GapRule := gapRule_of ternaryRule

/-- **The distance bound** (Theorem 5.9): a nonzero cubic in dimension `n ≥ 3` with deviation
`δ ≤ 1/100` lives in one of the dimensions `5, 8, 14, 26` and lies within `13 δ ‖T‖` of a
multiple of a Cartan cubic. -/
theorem stabRule : StabRule := stabRule_of exactCubicRule ternaryRule

/-- **The rigidity corollary** (Corollary 5.10): the deviation bounds the relative distance to the
cone over the Cartan orbit, with constant `1/100`. -/
theorem rigidityRule : RigidityRule := rigidityRule_of stabRule

end CubicRigidity
