module

public import CubicRigidity.Flow.Squares

/-!
# The chain `δ ≤ ‖F − R‖ ≤ √X` of Lemma 6.3

Paper, Lemma 6.3, display (6.3): on the sphere `‖T‖² = N`,
`δ(T) ≤ ‖F(T) − R‖_F ≤ √X(T)`, where the first and last quantities agree only at zero. Here
`F(T)` is the symmetric coefficient array of the quartic `‖T(x,x)‖²` and `R` that of `‖x‖⁴`,
both in an orthonormal basis `e`; the middle quantity is `responseDefect e T`. The two outer
bounds and the equality case are in `CubicRigidity.Flow.Squares.Residual`; this file names the
middle quantity and proves both inequalities through it.

## Main results

* `responseDefect`: `‖F(T) − R‖_F`.
* `deviation_le_responseDefect`, `responseDefect_le_sqrt_X`, `squares_chain` (6.3).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.Quartic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)

/-- The Frobenius norm `‖F(T) − R‖_F` of the difference between the coefficient array of the
quartic `‖T(x,x)‖²` and that of `‖x‖⁴`, in the orthonormal basis `e` (paper, Lemma 6.3). -/
def responseDefect (T : SymmetricCubic V) : ℝ :=
  Real.sqrt (qinner (fun a b c d => responseArray e T a b c d - referenceArray a b c d)
    (fun a b c d => responseArray e T a b c d - referenceArray a b c d))

/-- First inequality of (6.3): on the sphere `‖T‖² = N`, `δ(T) ≤ ‖F(T) − R‖_F`. At a unit
`x`, `‖T(x,x)‖² − 1` is `F(T) − R` tested on `x^{⊗4}`, bounded by Cauchy–Schwarz. -/
theorem deviation_le_responseDefect {T : SymmetricCubic V}
    (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) : deviation T ≤ responseDefect e T := by
  unfold deviation
  refine sphereSup_le (f := fun x : V => |‖T.squareMap x‖ ^ 2 / reference T - 1|)
      (Real.sqrt_nonneg _) fun x hx => ?_
  have hn : 0 < Module.finrank ℝ V := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with h | h
    · rw [eq_zero_of_finrank_eq_zero h x, norm_zero] at hx; norm_num at hx
    · exact h
  rw [reference_eq_one hT hn, div_one]
  have hcs := form4_sq_le (fun a b c d => responseArray e T a b c d - referenceArray a b c d)
    (fun i => ⟪e i, x⟫)
  rw [form4_response_sub_reference, vinner_coords, hx] at hcs
  apply Real.abs_le_sqrt
  norm_num at hcs
  linarith

/-- Second inequality of (6.3): on the sphere `‖T‖² = N`, `‖F(T) − R‖_F ≤ √X(T)`, since
`‖F − R‖²` is one of three nonnegative summands of `‖E(T)‖² = X(T)`. -/
theorem responseDefect_le_sqrt_X {T : SymmetricCubic V}
    (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) : responseDefect e T ≤ Real.sqrt (X T) := by
  have hq := norm_residual_sq_ge_qinner e T
  rw [norm_residual_sq_eq_X e hT] at hq
  exact Real.sqrt_le_sqrt hq

/-- **Equation (6.3)** (paper, Lemma 6.3). On the sphere `‖T‖² = N`, in every orthonormal
basis, `δ(T) ≤ ‖F(T) − R‖_F ≤ √X(T)`, and the first and last quantities agree only at zero:
`δ(T) = √X(T)` exactly when `X(T) = 0`. -/
theorem squares_chain {T : SymmetricCubic V} (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) :
    deviation T ≤ responseDefect e T ∧ responseDefect e T ≤ Real.sqrt (X T) ∧
      (deviation T = Real.sqrt (X T) ↔ X T = 0) := by
  refine ⟨deviation_le_responseDefect e hT, responseDefect_le_sqrt_X e hT,
    ⟨X_eq_zero_of_deviation_eq_sqrt_X hT, fun h0 => ?_⟩⟩
  have hle := (deviation_le_responseDefect e hT).trans (responseDefect_le_sqrt_X e hT)
  rw [h0, Real.sqrt_zero] at hle ⊢
  exact le_antisymm hle (deviation_nonneg T)

end

end CubicRigidity
