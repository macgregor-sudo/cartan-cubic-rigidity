module

public import CubicRigidity.Core.Deviation
public import CubicRigidity.Tools.SignStep

/-!
# Binary cubics in an orthonormal basis

A real symmetric cubic `T` on a two-dimensional real inner product space is determined by its
four coefficients `a = T(e₀,e₀,e₀)`, `b = T(e₀,e₀,e₁)`, `c = T(e₀,e₁,e₁)`, `d = T(e₁,e₁,e₁)` in an
orthonormal basis `(e₀, e₁)`. This file records the formulas used in the binary remark
(paper, Remark 5.13):

* `T(x,x) = (a p² + 2b pq + c q²) e₀ + (b p² + 2c pq + d q²) e₁` for `x = p e₀ + q e₁`;
* `‖T‖² = a² + 3b² + 3c² + d²` (the Frobenius norm);
* two cubics with the same four coefficients are equal.

## Main results

* `CubicRigidity.Binary.norm_squareMap_sq_coords`
* `CubicRigidity.Binary.norm_sq_coords`
* `CubicRigidity.Binary.eq_of_coords`
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

namespace Binary

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (e : OrthonormalBasis (Fin 2) ℝ E)

/-- The coefficient `a = T(e₀,e₀,e₀)`. -/
def ca (T : SymmetricCubic E) : ℝ := T.apply (e 0) (e 0) (e 0)
/-- The coefficient `b = T(e₀,e₀,e₁)`. -/
def cb (T : SymmetricCubic E) : ℝ := T.apply (e 0) (e 0) (e 1)
/-- The coefficient `c = T(e₀,e₁,e₁)`. -/
def cc (T : SymmetricCubic E) : ℝ := T.apply (e 0) (e 1) (e 1)
/-- The coefficient `d = T(e₁,e₁,e₁)`. -/
def cd (T : SymmetricCubic E) : ℝ := T.apply (e 1) (e 1) (e 1)

/-- Every basis placement of a binary cubic is one of the four coefficients. -/
theorem apply_basis_perm (T : SymmetricCubic E) :
    T.apply (e 0) (e 1) (e 0) = cb e T ∧ T.apply (e 1) (e 0) (e 0) = cb e T ∧
      T.apply (e 1) (e 0) (e 1) = cc e T ∧ T.apply (e 1) (e 1) (e 0) = cc e T := by
  refine ⟨T.apply_swap₂₃ _ _ _, (T.apply_swap₁₂ _ _ _).trans (T.apply_swap₂₃ _ _ _),
    T.apply_swap₁₂ _ _ _, (T.apply_swap₂₃ _ _ _).trans (T.apply_swap₁₂ _ _ _)⟩

/-- Coordinates of a vector: `x = ⟪e₀,x⟫ e₀ + ⟪e₁,x⟫ e₁`. -/
theorem eq_coords (x : E) : x = ⟪e 0, x⟫ • e 0 + ⟪e 1, x⟫ • e 1 := by
  conv_lhs => rw [← e.sum_repr' x]
  rw [Fin.sum_univ_two]

/-- Parseval in two dimensions. -/
theorem norm_sq_coords_vec (x : E) : ‖x‖ ^ 2 = ⟪e 0, x⟫ ^ 2 + ⟪e 1, x⟫ ^ 2 := by
  rw [norm_sq_eq_sum_inner_sq e x, Fin.sum_univ_two]

/-- Squared norm of a coordinate vector. -/
theorem norm_smul_add_smul_sq (p q : ℝ) : ‖p • e 0 + q • e 1‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [norm_sq_coords_vec e]
  have h00 : ⟪e 0, e 0⟫ = 1 := by simp
  have h11 : ⟪e 1, e 1⟫ = 1 := by simp
  have h01 : ⟪e 0, e 1⟫ = 0 := e.orthonormal.2 (by decide)
  have h10 : ⟪e 1, e 0⟫ = 0 := e.orthonormal.2 (by decide)
  simp only [inner_add_right, real_inner_smul_right, h00, h11, h01, h10]
  ring

/-- The first coordinate of `T(x,x)`. -/
theorem inner_squareMap_zero (T : SymmetricCubic E) (p q : ℝ) :
    ⟪T.squareMap (p • e 0 + q • e 1), e 0⟫ =
      ca e T * p ^ 2 + 2 * cb e T * p * q + cc e T * q ^ 2 := by
  obtain ⟨h1, h2, -, h4⟩ := apply_basis_perm e T
  change T.apply _ _ _ = _
  simp only [apply_add₁, apply_add₂, apply_smul₁, apply_smul₂, h1, h2, h4]
  simp only [ca, cb, cc]
  ring

/-- The second coordinate of `T(x,x)`. -/
theorem inner_squareMap_one (T : SymmetricCubic E) (p q : ℝ) :
    ⟪T.squareMap (p • e 0 + q • e 1), e 1⟫ =
      cb e T * p ^ 2 + 2 * cc e T * p * q + cd e T * q ^ 2 := by
  obtain ⟨-, -, h3, -⟩ := apply_basis_perm e T
  change T.apply _ _ _ = _
  simp only [apply_add₁, apply_add₂, apply_smul₁, apply_smul₂, h3]
  simp only [cb, cc, cd]
  ring

/-- **The squared length of the vector square in coordinates**, in dimension two:
`‖T(x,x)‖² = (a p² + 2b pq + c q²)² + (b p² + 2c pq + d q²)²` for `x = p e₀ + q e₁`. -/
theorem norm_squareMap_sq_coords (T : SymmetricCubic E) (p q : ℝ) :
    ‖T.squareMap (p • e 0 + q • e 1)‖ ^ 2 =
      (ca e T * p ^ 2 + 2 * cb e T * p * q + cc e T * q ^ 2) ^ 2 +
        (cb e T * p ^ 2 + 2 * cc e T * p * q + cd e T * q ^ 2) ^ 2 := by
  rw [norm_sq_coords_vec e, real_inner_comm, inner_squareMap_zero, real_inner_comm,
    inner_squareMap_one]

variable [FiniteDimensional ℝ E]

/-- **The Frobenius norm of a binary cubic**: `‖T‖² = a² + 3b² + 3c² + d²`. -/
theorem norm_sq_coords (T : SymmetricCubic E) :
    ‖T‖ ^ 2 = ca e T ^ 2 + 3 * cb e T ^ 2 + 3 * cc e T ^ 2 + cd e T ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := apply_basis_perm e T
  rw [← real_inner_self_eq_norm_sq, inner_eq_tensorPairing, tensorPairing_eq_sum e]
  simp only [Fin.sum_univ_two, coefficient, h1, h2, h3, h4]
  simp only [ca, cb, cc, cd]
  ring

/-- **A binary cubic is determined by its four coefficients.** -/
theorem eq_of_coords {T S : SymmetricCubic E} (ha : ca e T = ca e S) (hb : cb e T = cb e S)
    (hc : cc e T = cc e S) (hd : cd e T = cd e S) : T = S := by
  have h := norm_sq_coords e (T - S)
  have hsub : ∀ x y z : E, (T - S).apply x y z = T.apply x y z - S.apply x y z := by
    intro x y z
    rw [sub_eq_add_neg, apply_add, ← neg_one_smul ℝ S, apply_smul]
    ring
  simp only [ca, cb, cc, cd, hsub] at h ha hb hc hd
  rw [ha, hb, hc, hd] at h
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, pow_eq_zero_iff, norm_eq_zero] at h
  exact sub_eq_zero.mp h

end

end Binary

end CubicRigidity
