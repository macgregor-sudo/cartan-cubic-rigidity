module

public import CartanCubicRigidity.Definitions
public import CubicRigidity.Main.Tolerant
public import CubicRigidity.Main.TheoremA
public import CubicRigidity.Main.TheoremB.Closed

/-!
# Cartan's cubics: proofs of the compared statements

Proofs of the statements of `CartanCubicRigidity.Challenge`. The definitions used in the
statements are those of `CartanCubicRigidity.Definitions`, which carry the same names and the same
text as the definitions of the statement file. Each theorem below repeats the docstring and the
statement of the statement file exactly; only the proof differs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
open Metric Set Filter Topology

namespace Challenge.CartanRigidity

/-- A. Peak, equality, uniform distance, sharp dimension gap and its attainment.
The minimizer quantifies over symmetric tensors of every nonzero strength. -/
theorem theorem_A (n : ℕ) (hn : 3 ≤ n) :
    (∀ T : Tensor n, Sym T → T ≠ 0 →
      reference T ≤ peak T ∧ (peak T = reference T ↔ T ∈ cone n) ∧
      (1/100 : ℝ) * infDist T (cone n) / ‖T‖ ≤ deviation T ∧
      (¬ allowed n → 1/14 ≤ deviation T ∧ (deviation T = 1/14 ↔ ternary T))) ∧
    (¬ allowed n → ∃ T : Tensor n, Sym T ∧ T ≠ 0 ∧
      (∀ S : Tensor n, Sym S → S ≠ 0 → deviation T ≤ deviation S) ∧
      (n = 3 → deviation T = 1/14) ∧ (4 ≤ n → 1/14 < deviation T)) :=
  CubicRigidity.theorem_A n hn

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
          eVariationOn (shape ∘ u) (Ici 0) ≤ ENNReal.ofReal (2/3 * Real.sqrt (X T)))) :=
  CubicRigidity.theorem_B n hn T hT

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
          ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖(μ - ν) x y‖ ≤ 16*ε)) :=
  CubicRigidity.tolerant_hurwitz d hd μ ε h

end Challenge.CartanRigidity
