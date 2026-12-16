module

public import CubicRigidity.Hurwitz.Tolerant
public import CubicRigidity.Tools.FiveDirections

/-!
# The tolerant Hurwitz theorem in the formalized range

For a bilinear product on `ℝ^d` with `d ≥ 1` and relative squared-length error at most `ε`,
`CubicRigidity.tolerant_hurwitz` gives `d ∈ {1, 2, 4, 8}` if `ε ≤ 31/169` or `ε < 1/d`.
The first range uses `pencil_dim`. In the second, rounding supplies an exact product.
For `ε < 1/d` or `ε ≤ 1/16` the same exact product satisfies both distance estimates.
The full dimension bound for `ε < 1` in Theorem 4.2 uses Bott and Milnor or Adams.
-/

@[expose] public section

open Module Challenge.CartanRigidity

namespace CubicRigidity

/-- The dimension bound in the form used by the tolerant Hurwitz theorem. -/
theorem pencilDimStatement : PencilDimStatement := by
  intro U V _ _ _ _ _ _ m P B hm hU hV hP hB hb
  exact pencil_dim m B P hm hB hU hV hP (fun v u => hb v u)

/-- **Tolerant Hurwitz theorem** (compared form of Theorem 4.2). -/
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
          ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖(μ - ν) x y‖ ≤ 16*ε)) :=
  tolerant_hurwitz_of pencilDimStatement d hd μ ε h

end CubicRigidity
