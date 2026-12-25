module

public import CubicRigidity.Floor.Ternary.Axis
public import CubicRigidity.Floor.Ternary.Equality

/-!
# The ternary bound (Proposition 3.7)

In dimension three every nonzero symmetric cubic has deviation `δ(T) ≥ 1/14`, with equality
exactly for the ternary cubics `c(4⟪e,x⟫³ − 3⟪e,x⟫‖x‖²)` (paper, Proposition 3.7).

With `M = sup_{‖u‖=1} |T(u,u,u)|`, Banach's theorem gives `‖T(x,y)‖ ≤ M‖x‖‖y‖`, two singular slices
give `‖T‖² ≤ 7M²` (`CubicRigidity.norm_sq_le_seven_mul_diagSup_sq`), and at a unit maximizer
`‖T(x,x)‖ ≥ M`, so `δ(T) ≥ 15M²/(2‖T‖²) − 1 ≥ 1/14`. At equality the third slice is an isometry
up to `M`, and `CubicRigidity.isTernary_of_isometric_slice` identifies the cubic. Conversely a
ternary cubic is a nonzero multiple of the axial cubic, whose deviation is `1/14` at `n = 3`
(Example 3.6).

## Main results

* `CubicRigidity.deviation_ge_of_finrank_eq_three`: `δ(T) ≥ 15M²/(2‖T‖²) − 1`.
* `CubicRigidity.one_div_fourteen_le_deviation`: `δ(T) ≥ 1/14`.
* `CubicRigidity.isTernary_of_deviation_eq`, `CubicRigidity.deviation_eq_of_isTernary`.
* `CubicRigidity.ternaryRule : TernaryRule`.

## References

* Agrachev, Kozhasov and Uschmajew (2020), Theorem 1.2: the ternary best rank-one approximation
  theorem, the matching peak bound.
* Banach (1938), §3, Hilfssatz 2.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In dimension three, `δ(T) ≥ 15M²/(2‖T‖²) − 1` with `M = diagSup T` (paper, proof of
Proposition 3.7): at a unit vector with `T(x,x,x) = M`, `‖T(x,x)‖ ≥ M`. -/
theorem deviation_ge_of_finrank_eq_three (h3 : finrank ℝ E = 3) {T : SymmetricCubic E}
    (hT : T ≠ 0) : 15 * diagSup T ^ 2 / (2 * ‖T‖ ^ 2) - 1 ≤ deviation T := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x, hx, hxM⟩ := exists_unit_apply_eq_diagSup T
  have hM : diagSup T ≤ ‖T.squareMap x‖ := by
    have h := real_inner_le_norm (T.squareMap x) x
    rw [hx, mul_one] at h
    exact hxM ▸ h
  have hM2 : diagSup T ^ 2 ≤ ‖T.squareMap x‖ ^ 2 :=
    pow_le_pow_left₀ (diagSup_nonneg T) hM 2
  have hTn : 0 < ‖T‖ ^ 2 := by positivity
  have href : reference T = 2 * ‖T‖ ^ 2 / 15 := by
    rw [reference, N, h3]; norm_num; ring
  have hdev := abs_div_reference_sub_one_le_deviation T hx
  rw [href] at hdev
  have h1 : 15 * diagSup T ^ 2 / (2 * ‖T‖ ^ 2) ≤ ‖T.squareMap x‖ ^ 2 / (2 * ‖T‖ ^ 2 / 15) := by
    rw [div_div_eq_mul_div, mul_comm _ (15 : ℝ)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith [le_abs_self (‖T.squareMap x‖ ^ 2 / (2 * ‖T‖ ^ 2 / 15) - 1)]

/-- **The ternary bound** (paper, Proposition 3.7, inequality): in dimension three every
nonzero cubic has `δ(T) ≥ 1/14`. -/
theorem one_div_fourteen_le_deviation (h3 : finrank ℝ E = 3) {T : SymmetricCubic E}
    (hT : T ≠ 0) : 1 / 14 ≤ deviation T := by
  have h := deviation_ge_of_finrank_eq_three h3 hT
  have h7 := norm_sq_le_seven_mul_diagSup_sq T h3
  have hTn : 0 < ‖T‖ ^ 2 := by positivity
  have : 15 / 14 ≤ 15 * diagSup T ^ 2 / (2 * ‖T‖ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- **Equality case of the ternary bound, first half** (paper, Proposition 3.7): in
dimension three a nonzero cubic with `δ(T) = 1/14` is ternary. -/
theorem isTernary_of_deviation_eq (h3 : finrank ℝ E = 3) {T : SymmetricCubic E} (hT : T ≠ 0)
    (h : deviation T = 1 / 14) : IsTernary T := by
  set M := diagSup T with hM
  have hge := deviation_ge_of_finrank_eq_three h3 hT
  have hTn : 0 < ‖T‖ ^ 2 := by positivity
  -- Equality forces `‖T‖² ≥ 7M²`.
  have h7 : 7 * M ^ 2 ≤ ‖T‖ ^ 2 := by
    rw [h] at hge
    have : 15 * M ^ 2 / (2 * ‖T‖ ^ 2) ≤ 15 / 14 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  obtain ⟨c, hc⟩ := exists_frame_norm_sq_le T h3
  have hc2 : ‖c 2‖ = 1 := c.orthonormal.1 2
  have hop : ∀ v, ‖T.L (c 2) v‖ ≤ M * ‖v‖ := fun v => by
    simpa [hc2] using norm_L_le_diagSup T (c 2) v
  have hle : ∀ j, ‖T.L (c 2) (c j)‖ ^ 2 ≤ M ^ 2 := fun j => by
    have := pow_le_pow_left₀ (norm_nonneg _) (hop (c j)) 2
    rwa [c.orthonormal.1 j, mul_one] at this
  -- So the third slice has `‖J cⱼ‖ = M` on the basis, hence is an isometry up to `M`.
  have heq : ∀ j, ‖T.L (c 2) (c j)‖ ^ 2 = M ^ 2 := by
    rw [Fin.sum_univ_three] at hc
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hle 2
    intro j
    fin_cases j <;> simp <;> linarith
  have hiso := norm_sq_apply_eq_of_norm_basis_eq c (T.L (c 2)) hop heq
  exact isTernary_of_isometric_slice h3 hT hc2 hiso fun v => norm_squareMap_le_diagSup T v

/-- **Equality case of the ternary bound, second half** (paper, Example 3.6): in
dimension three every ternary cubic has `δ(T) = 1/14`. -/
theorem deviation_eq_of_isTernary (h3 : finrank ℝ E = 3) {T : SymmetricCubic E}
    (hT : IsTernary T) : deviation T = 1 / 14 := by
  obtain ⟨e, c, he, hc, hf⟩ := hT
  have hTc : T = c • axialCubic e := by
    apply eq_of_forall_cubicForm_eq
    intro x
    rw [hf x]
    simp only [cubicForm, apply_smul]
    rw [← cubicForm, cubicForm_axialCubic]
  rw [hTc, deviation_smul hc, deviation_axialCubic he, h3]
  norm_num

/-- **Proposition 3.7**, as the statement `TernaryRule`: in dimension three every nonzero cubic has
`δ(T) ≥ 1/14`, with equality exactly for the ternary cubics, and a nonzero ternary cubic (the
axial cubic of Example 3.6) exists. -/
theorem ternaryRule : TernaryRule := by
  intro E _ _ _ h3
  refine ⟨fun T hT => ⟨one_div_fourteen_le_deviation h3 hT,
    ⟨isTernary_of_deviation_eq h3 hT, deviation_eq_of_isTernary h3⟩⟩, ?_⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one' ℝ)
  refine ⟨axialCubic e, ?_, e, 1, he, one_ne_zero, fun x => by
    rw [cubicForm_axialCubic, one_mul]⟩
  intro h0
  have h1 := cubicForm_axialCubic e e
  rw [h0, real_inner_self_eq_norm_sq, he] at h1
  simp [cubicForm] at h1
  norm_num at h1

end

end CubicRigidity
