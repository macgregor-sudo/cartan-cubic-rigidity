module

public import CubicRigidity.Main.TheoremB.Gap
public import CubicRigidity.Flow.Coarse
public import CubicRigidity.Rigidity.ExactCubic

/-!
# Theorem B, unconditional

The coarse distance bound (Lemma 6.6) closes the last hypothesis of `theorem_B_of_coarse`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
open Metric Set Filter Topology

namespace Challenge.CartanRigidity

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-- **Theorem B**, in the coordinates of the statement file. -/
theorem _root_.CubicRigidity.theorem_B (n : ℕ) (hn : 3 ≤ n) (T : Tensor n) (hT : Sym T) :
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
  CubicRigidity.theorem_B_of_coarse
    (fun V _ _ _ _ T hT hu => CubicRigidity.coarse_of CubicRigidity.exactCubicRule hT hu) n hn T hT

end Challenge.CartanRigidity
