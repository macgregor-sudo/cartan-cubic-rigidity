module

public import CubicRigidity.Main.TheoremB
public import CubicRigidity.Flow.Gap
public import CubicRigidity.Floor.Ternary

/-!
# Theorem B from the coarse bound

`theorem_B_of_coarse` discharges the hypothesis `hgap` of `CubicRigidity.theorem_B_of` with
Proposition 6.4 (`allowed_of_X_le`, `one_div_lt_aFunction_sub_floorA`, which use Proposition 3.7 through
`ternaryRule`). The one remaining hypothesis is Lemma 6.6.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
open Metric Set Filter Topology

namespace Challenge.CartanRigidity

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-- **Theorem B from Lemma 6.6.** The compared statement of Theorem B, assuming only the coarse
distance bound Lemma 6.6: in dimension `≥ 3`, on the sphere `‖T‖² = N` with `√X(T) ≤ 1/14`,
`dist(T, 𝒪) ≤ 4√X(T)`. Proposition 6.4 is supplied by `CubicRigidity.Flow.Gap` with Proposition 3.7. -/
theorem _root_.CubicRigidity.theorem_B_of_coarse
    (hcoarse : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V], 3 ≤ Module.finrank ℝ V →
      ∀ T : SymmetricCubic V, ‖T‖ ^ 2 = CubicRigidity.N (Module.finrank ℝ V) →
        Real.sqrt (CubicRigidity.X T) ≤ 1 / 14 →
        infDist T (CubicRigidity.orbit V) ≤ 4 * Real.sqrt (CubicRigidity.X T))
    (n : ℕ) (hn : 3 ≤ n) (T : Tensor n) (hT : Sym T) :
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
  CubicRigidity.theorem_B_of
    (fun _ _ _ _ hV => ⟨fun _ hκ hX => CubicRigidity.allowed_of_X_le CubicRigidity.ternaryRule hV hκ hX,
      fun hna κ => CubicRigidity.one_div_lt_aFunction_sub_floorA CubicRigidity.ternaryRule hV hna κ⟩)
    hcoarse n hn T hT

end Challenge.CartanRigidity
