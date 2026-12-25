module

public import CubicRigidity.Floor.Axial
public import CubicRigidity.Floor.Mean

/-!
# Constant energy on the sphere and the axial family

If, for a nonzero cubic, the squared length `8V_T(x) = ‖T(x,x)‖²` is constant on the unit sphere,
Lemma 3.1 (the mean over the sphere) fixes that constant, and the deviation is
`δ(T) = ‖h(T)‖²/(2‖T‖²)` (paper, Remark 3.5, (3.2)). Applied to the axial cubic
`f_n = s³ − 3s‖y‖²`, with `‖f_n‖² = 3n − 2` and `h = −(n − 2)e`, this gives
`δ(f_n) = (n − 2)²/(2(3n − 2))` (paper, Example 3.6).

## Main results

* `CubicRigidity.deviation_eq_of_norm_squareMap_sq_const` (Remark 3.5).
* `CubicRigidity.deviation_axialCubic` (Example 3.6), the four listed values
  `deviation_axialCubic_values`, and `energy_div_reference_axialCubic` (`8V_T/r_T = 15/14` at
  `n = 3`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Constant energy on the sphere** (paper, Remark 3.5, (3.2)). If a nonzero cubic has
`‖T(x,x)‖² = c` for every unit `x`, then `δ(T) = ‖h(T)‖²/(2‖T‖²)`, `h(T)` the trace vector. -/
theorem deviation_eq_of_norm_squareMap_sq_const {T : SymmetricCubic E} (hT : T ≠ 0) {c : ℝ}
    (hc : ∀ x : E, ‖x‖ = 1 → ‖T.squareMap x‖ ^ 2 = c) :
    deviation T = ‖T.trVector‖ ^ 2 / (2 * ‖T‖ ^ 2) := by
  have hn : 0 < finrank ℝ E := finrank_pos_of_ne_zero hT
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hnR : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  have hTn : 0 < ‖T‖ := norm_pos_iff.mpr hT
  -- Lemma 3.1 (the mean over the sphere) identifies the constant.
  have hmean : c = (2 * ‖T‖ ^ 2 + ‖T.trVector‖ ^ 2) /
      ((finrank ℝ E : ℝ) * (finrank ℝ E + 2)) := by
    rw [← sphereAverage_norm_squareMap_sq_eq_trVector T,
      sphereAverage_congr_sphere (g := fun _ => c) hc, sphereAverage_const]
  -- Every unit vector realizes the same relative deviation.
  have hval : ∀ x : E, ‖x‖ = 1 →
      |‖T.squareMap x‖ ^ 2 / reference T - 1| = ‖T.trVector‖ ^ 2 / (2 * ‖T‖ ^ 2) := by
    intro x hx
    rw [hc x hx, hmean, reference, N]
    have h1 : (2 * ‖T‖ ^ 2 + ‖T.trVector‖ ^ 2) / ((finrank ℝ E : ℝ) * (finrank ℝ E + 2)) /
        (‖T‖ ^ 2 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) / 2)) - 1 =
        ‖T.trVector‖ ^ 2 / (2 * ‖T‖ ^ 2) := by
      field_simp
      ring
    rw [h1, abs_of_nonneg (by positivity)]
  obtain ⟨x, hx⟩ := exists_norm_eq E (zero_le_one' ℝ)
  refine le_antisymm (sphereSup_le (by positivity) fun y hy => (hval y hy).le) ?_
  rw [← hval x hx]
  exact abs_div_reference_sub_one_le_deviation T hx

/-- **The deviation of the axial cubic** (paper, Example 3.6): for a unit `e` in
dimension `n`, `δ(f_n) = (n − 2)²/(2(3n − 2))`. -/
theorem deviation_axialCubic {e : E} (he : ‖e‖ = 1) :
    deviation (axialCubic e) =
      ((finrank ℝ E : ℝ) - 2) ^ 2 / (2 * (3 * (finrank ℝ E : ℝ) - 2)) := by
  have hne : axialCubic e ≠ 0 := by
    intro h0
    have h1 := cubicForm_axialCubic e e
    rw [h0, real_inner_self_eq_norm_sq, he] at h1
    simp [cubicForm] at h1
    norm_num at h1
  rw [deviation_eq_of_norm_squareMap_sq_const hne (c := 1)
      (fun x hx => by rw [norm_squareMap_axialCubic he, hx]; norm_num),
    trVector_axialCubic he, norm_sq_axialCubic he, norm_smul, mul_pow, he, Real.norm_eq_abs,
    sq_abs]
  ring

/-- The four values listed in Example 3.6: `δ(f_n) = 0, 1/14, 1/5, 9/26` for
`n = 2, 3, 4, 5`. -/
theorem deviation_axialCubic_values {e : E} (he : ‖e‖ = 1) :
    (finrank ℝ E = 2 → deviation (axialCubic e) = 0) ∧
    (finrank ℝ E = 3 → deviation (axialCubic e) = 1 / 14) ∧
    (finrank ℝ E = 4 → deviation (axialCubic e) = 1 / 5) ∧
    (finrank ℝ E = 5 → deviation (axialCubic e) = 9 / 26) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    rw [deviation_axialCubic he, h] <;> norm_num

/-- At `n = 3` the axial cubic has `8V_T(x)/r_T = 15/14` at every unit vector (paper, Example 3.6). -/
theorem energy_div_reference_axialCubic {e : E} (he : ‖e‖ = 1) (h3 : finrank ℝ E = 3)
    {x : E} (hx : ‖x‖ = 1) : 8 * energy (axialCubic e) x / reference (axialCubic e) = 15 / 14 := by
  rw [energy, reference, norm_sq_axialCubic he, N, h3, norm_squareMap_axialCubic he, hx]
  norm_num

end

end CubicRigidity
