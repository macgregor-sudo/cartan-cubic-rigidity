module

public import CubicRigidity.Rigidity.Spine

/-!
# The printed tail of Lemma 5.5

Paper, Lemma 5.5: the product `(z, x) ↦ L_z x` on `Z × U₊` has relative squared-length
error at most `5δ/(1 − 5δ) ≤ 5/9`. `ProductSpec` carries the first bound; since `δ ≤ 1/14` under
the standing hypotheses, the second follows. This file attaches it to the product statement.

## Main results

* `five_mul_div_one_sub_le_five_ninths`: `5δ/(1 − 5δ) ≤ 5/9` for `δ ≤ 1/14`.
* `hidden_product`: Lemma 5.5 as printed, at every unit maximizer, with the bound `5/9`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-- The numerical tail of Lemma 5.5: for `δ ≤ 1/14`, `5δ/(1 − 5δ) ≤ 5/9`, with equality at
`δ = 1/14`. -/
theorem five_mul_div_one_sub_le_five_ninths {δ : ℝ} (hδ : δ ≤ 1 / 14) :
    5 * δ / (1 - 5 * δ) ≤ 5 / 9 := by
  have hpos : 0 < 1 - 5 * δ := by linarith
  rw [div_le_iff₀ hpos]
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 5.5**, as printed. Under the standing hypotheses (`n ≥ 4`, `‖T‖² = N`,
`δ(T) ≤ δ ≤ 1/14`), at every unit maximizer `e` of `f_T` there is a frame `e⊥ = U ⊕ V`
carrying `ProductSpec` (`dim U₊ = dim U₋ = dim Z = m = p/2`, `q = m + 1`, `m ∈ {1, 2, 4, 8}`,
`n = 3m + 2 ∈ {5, 8, 14, 26}`, (5.7) and the error bound `5δ/(1 − 5δ)`), and the product
`(z, x) ↦ L_z x = π₋ P(z) x` on `Z × U₊` has relative squared-length error at most `5/9`. -/
theorem hidden_product {T : SymmetricCubic E} {δ : ℝ} (hS : Standing T δ) {e : E}
    (he : UnitMax T e) :
    ∃ F : Frame T e, ProductSpec T F δ ∧
      ∀ v₀ : F.V, ‖v₀‖ = 1 →
        ∀ z : F.V, ⟪v₀, z⟫ = 0 → ∀ x : F.U, x ∈ posSpace (signOp (F.pencil v₀)) →
          |‖(negSpace (signOp (F.pencil v₀))).starProjection (F.pencil z x)‖ ^ 2 -
              ‖z‖ ^ 2 * ‖x‖ ^ 2| ≤ 5 / 9 * ‖z‖ ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨F, -, -, -, -, hprod⟩ := (spineRule E T δ hS).2 e he
  refine ⟨F, hprod, fun v₀ hv₀ z hz x hx => ?_⟩
  obtain ⟨m, -, -, -, -, -, -, hall⟩ := hprod
  obtain ⟨-, -, -, hbound⟩ := hall v₀ hv₀
  obtain ⟨-, herr⟩ := hbound z hz x hx
  refine herr.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (five_mul_div_one_sub_le_five_ninths hS.2.2.2)
    (by positivity)

end

end CubicRigidity
