module

public import CubicRigidity.Bridge.Deviation
public import CubicRigidity.Rigidity.Gap
public import CubicRigidity.Floor.Ternary
public import CubicRigidity.Main.Assembly

/-!
# Theorem A in coordinates

Theorem A of the paper for nonzero real symmetric trilinear forms `T` on `ℝⁿ`, `n ≥ 3`, in the coordinate
form of the compared statement (`Challenge.CartanRigidity.theorem_A`):

* the averaging bound `‖T‖²/N ≤ sup_{‖x‖=1} ‖T(x,x)‖²` (Proposition 3.3), with equality exactly on
  the Cartan cone;
* the distance estimate `dist(T, cone)/(100‖T‖) ≤ δ(T)` (Corollary 5.10);
* outside the dimensions `5, 8, 14, 26`, the sharp gap `δ(T) ≥ 1/14` with equality exactly for
  the ternary Chebyshev cubic (Theorem 5.6), and a minimizer of `δ` over nonzero symmetric arrays,
  with minimum `1/14` in dimension three and above `1/14` in every other such dimension.

`theorem_A_of` derives the statement from the rigidity corollary `RigidityRule` together with the
proved statements `floorRule`, `gapRule` and `ternaryRule`; `theorem_A` closes it with `rigidityRule`.
Each clause is transported from the cubic `κ = toCubic n ⟨T, hT⟩` on `ℝⁿ` through the
dictionary of `CubicRigidity.Bridge.Cubic`, `CubicRigidity.Bridge.Cartan` and
`CubicRigidity.Bridge.Deviation`.

The statements are written inside `namespace Challenge.CartanRigidity`, so that the names of the
statement file (`reference`, `peak`, `deviation`, `cone`, `allowed`, `ternary`) resolve to its
definitions and the text is that of the compared statement; the declarations themselves are
`CubicRigidity.theorem_A_of` and `CubicRigidity.theorem_A`.

## References

* Cartan (1939) and Tkachev (2010, Theorem 1.1): the classification behind Proposition 3.3.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
open Metric Set Filter Topology

namespace Challenge.CartanRigidity

/-- **Theorem A from the rigidity corollary.** Peak, equality, uniform distance, sharp dimension
gap and its attainment, for real symmetric trilinear forms on `ℝⁿ`, `n ≥ 3`, assuming the
rigidity corollary (Corollary 5.10) in the form `RigidityRule`. The text after the hypothesis
`hr` is that of the compared statement. -/
theorem _root_.CubicRigidity.theorem_A_of (hr : CubicRigidity.RigidityRule)
    (n : ℕ) (hn : 3 ≤ n) :
    (∀ T : Tensor n, Sym T → T ≠ 0 →
      reference T ≤ peak T ∧ (peak T = reference T ↔ T ∈ cone n) ∧
      (1/100 : ℝ) * infDist T (cone n) / ‖T‖ ≤ deviation T ∧
      (¬ allowed n → 1/14 ≤ deviation T ∧ (deviation T = 1/14 ↔ ternary T))) ∧
    (¬ allowed n → ∃ T : Tensor n, Sym T ∧ T ≠ 0 ∧
      (∀ S : Tensor n, Sym S → S ≠ 0 → deviation T ≤ deviation S) ∧
      (n = 3 → deviation T = 1/14) ∧ (4 ≤ n → 1/14 < deviation T)) := by
  have hfin : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hn' : 3 ≤ Module.finrank ℝ (E n) := hfin.symm ▸ hn
  refine ⟨fun T hT hT0 => ?_, fun hna => ?_⟩
  · -- the clauses for one array, read from its cubic `κ`
    set κ := CubicRigidity.Bridge.toCubic n ⟨T, hT⟩ with hκ
    have hκ0 : κ ≠ 0 := fun h => hT0 ((CubicRigidity.Bridge.eq_zero_iff hT).mpr h)
    obtain ⟨hle, hiff⟩ := CubicRigidity.floorRule (E n) hn' κ hκ0
    have hrig := hr (E n) hn' κ hκ0
    rw [CubicRigidity.Bridge.reference_eq hT, CubicRigidity.Bridge.peak_eq hT,
      CubicRigidity.Bridge.deviation_eq hT, CubicRigidity.Bridge.cone_iff hT,
      CubicRigidity.Bridge.infDist_cone hT, CubicRigidity.Bridge.ternary_iff hT,
      ← CubicRigidity.Bridge.norm_toCubic hT]
    refine ⟨hle, eq_comm.trans hiff, hrig, fun hna => ?_⟩
    -- outside the Cartan dimensions: Theorem 5.6
    have hna' : ¬ CubicRigidity.allowed (Module.finrank ℝ (E n)) := by
      rw [hfin]; exact hna
    obtain ⟨hgap, _⟩ := CubicRigidity.gapRule (E n) hn' hna'
    obtain ⟨h14, hEq⟩ := hgap κ hκ0
    exact ⟨h14, hEq.trans (by rw [hfin])⟩
  · -- the minimizer: the coefficient array of a minimizing cubic
    have hna' : ¬ CubicRigidity.allowed (Module.finrank ℝ (E n)) := by
      rw [hfin]; exact hna
    obtain ⟨_, T₀, hT₀, hmin⟩ := CubicRigidity.gapRule (E n) hn' hna'
    obtain ⟨h4, h3⟩ := CubicRigidity.gap_minimizer_of CubicRigidity.ternaryRule hna' hT₀ hmin
    refine ⟨CubicRigidity.Bridge.embed n T₀, CubicRigidity.Bridge.sym_embed T₀,
      fun h => hT₀ ((CubicRigidity.Bridge.embed_eq_zero_iff T₀).mp h), fun S hS hS0 => ?_,
      fun h => ?_, fun h => ?_⟩
    · rw [CubicRigidity.Bridge.deviation_embed, CubicRigidity.Bridge.deviation_eq hS]
      exact hmin _ fun h => hS0 ((CubicRigidity.Bridge.eq_zero_iff hS).mpr h)
    · rw [CubicRigidity.Bridge.deviation_embed]
      exact h3 (hfin.trans h)
    · rw [CubicRigidity.Bridge.deviation_embed]
      exact h4 (hfin.symm ▸ h)

/-- **Theorem A** (Theorem A), unconditional. Peak, equality, uniform distance, sharp dimension gap
and its attainment. The minimizer quantifies over symmetric tensors of every nonzero strength.
The statement is that of the compared statement. -/
theorem _root_.CubicRigidity.theorem_A (n : ℕ) (hn : 3 ≤ n) :
    (∀ T : Tensor n, Sym T → T ≠ 0 →
      reference T ≤ peak T ∧ (peak T = reference T ↔ T ∈ cone n) ∧
      (1/100 : ℝ) * infDist T (cone n) / ‖T‖ ≤ deviation T ∧
      (¬ allowed n → 1/14 ≤ deviation T ∧ (deviation T = 1/14 ↔ ternary T))) ∧
    (¬ allowed n → ∃ T : Tensor n, Sym T ∧ T ≠ 0 ∧
      (∀ S : Tensor n, Sym S → S ≠ 0 → deviation T ≤ deviation S) ∧
      (n = 3 → deviation T = 1/14) ∧ (4 ≤ n → 1/14 < deviation T)) :=
  CubicRigidity.theorem_A_of CubicRigidity.rigidityRule n hn

end Challenge.CartanRigidity
