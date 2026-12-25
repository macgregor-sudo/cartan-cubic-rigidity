module

public import CubicRigidity.Flow.Existence

/-!
# Size and shape of a coupling, and homogeneity of the sphere gradient

A nonzero coupling is written `κ = ρ · κ̂` with size `ρ > 0` and shape `κ̂ = shape κ` on the
sphere `‖κ̂‖² = N` (paper, Lemma 6.9). Here `strengthSq κ = ρ² = ‖κ‖²/N`, the strength divided by `N`.

## Main results

* `eq_sqrt_strengthSq_smul_shape`: `κ = √(ρ²) • shape κ` for `κ ≠ 0`.
* `gradA4_smul`, `sphereGradX_smul`: `∇A₄` and `∇_S X` are homogeneous of degree three.
* `neg_smul_sphereGradX`: `−(3/4)∇_S X(κ)` is the projection of the one-loop field orthogonal
  to `κ`.
* `norm_sphereGradX_sq`: `‖∇_S X(κ)‖² = (16/9)(‖∇A₄(κ)‖² − 16 A₄(κ)²/‖κ‖²)`.
* `X_shape`: `X(shape κ) = X κ`.
* `sphereGradX_shape`: `∇_S X(shape κ) = (√N/‖κ‖)³ ∇_S X(κ)`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The strength divided by `N`, `ρ² = ‖κ‖²/N`, of a coupling `κ = ρ · shape κ` (paper, Lemma 6.9). -/
def strengthSq (κ : SymmetricCubic V) : ℝ := ‖κ‖ ^ 2 / N (Module.finrank ℝ V)

/-- A nonzero cubic lives in positive dimension, so `N > 0`. -/
theorem N_pos_of_ne_zero {κ : SymmetricCubic V} (hκ : κ ≠ 0) : 0 < N (Module.finrank ℝ V) :=
  N_pos (finrank_pos_of_ne_zero hκ)

theorem strengthSq_pos {κ : SymmetricCubic V} (hκ : κ ≠ 0) : 0 < strengthSq κ :=
  div_pos (pow_pos (norm_pos_iff.mpr hκ) 2) (N_pos_of_ne_zero hκ)

/-- **Size times shape** (paper, Lemma 6.9): `κ = ρ • κ̂` with `ρ = √(‖κ‖²/N)` and
`κ̂ = shape κ`, `‖κ̂‖² = N`. -/
theorem eq_sqrt_strengthSq_smul_shape {κ : SymmetricCubic V} (hκ : κ ≠ 0) :
    κ = Real.sqrt (strengthSq κ) • shape κ := by
  have ha : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hN := N_pos_of_ne_zero hκ
  rw [shape, smul_smul, strengthSq, Real.sqrt_div' _ hN.le, Real.sqrt_sq ha.le]
  have hb : 0 < Real.sqrt (N (Module.finrank ℝ V)) := Real.sqrt_pos.mpr hN
  rw [div_mul_div_comm, mul_comm, div_self (by positivity), one_smul]

/-- `∇A₄(0) = 0`. -/
theorem gradA4_zero : gradA4 (0 : SymmetricCubic V) = 0 := by
  simp [gradA4, rescaledField_zero]

/-- `∇A₄` is homogeneous of degree three: `∇A₄(cκ) = c³ ∇A₄(κ)`. -/
theorem gradA4_smul (c : ℝ) (κ : SymmetricCubic V) : gradA4 (c • κ) = c ^ 3 • gradA4 κ := by
  by_cases hc : c = 0
  · subst hc
    have h0 := rescaledField_zero (V := V)
    simp [gradA4, h0]
  -- Differentiate `w ↦ A₄(c w) = c⁴ A₄(w)` at `κ` in every direction `w`.
  have key : ∀ w : SymmetricCubic V, c * ⟪gradA4 (c • κ), w⟫ = c ^ 4 * ⟪gradA4 κ, w⟫ := by
    intro w
    have h1 := hasDerivAt_A4_line (c • κ) (c • w)
    have hfun : (fun t : ℝ => A4 (c • κ + t • (c • w))) = fun t => c ^ 4 * A4 (κ + t • w) := by
      funext t; rw [smul_comm t c w, ← smul_add, A4_smul]
    rw [hfun] at h1
    have := h1.unique ((hasDerivAt_A4_line κ w).const_mul (c ^ 4))
    rw [real_inner_smul_right] at this
    exact this
  have hv : c • gradA4 (c • κ) = c ^ 4 • gradA4 κ := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, key, sub_self]
  have : gradA4 (c • κ) = c⁻¹ • (c ^ 4 • gradA4 κ) := by
    rw [← hv, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [this, smul_smul]
  congr 1
  field_simp

/-- The sphere gradient is homogeneous of degree three: `∇_S X(cT) = c³ ∇_S X(T)`. -/
theorem sphereGradX_smul {c : ℝ} (hc : c ≠ 0) (T : SymmetricCubic V) :
    sphereGradX (c • T) = c ^ 3 • sphereGradX T := by
  by_cases hT : T = 0
  · subst hT
    simp [sphereGradX, gradA4_zero]
  have ha : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hT
  simp only [sphereGradX, gradA4_smul, inner_smul_left, inner_smul_right, norm_smul,
    Real.norm_eq_abs, smul_smul, smul_sub, conj_trivial]
  congr 2
  · ring
  · rw [mul_pow, sq_abs]
    field_simp

/-- `−(3/4)∇_S X(κ)` is the part of the one-loop field orthogonal to `κ`. -/
theorem neg_smul_sphereGradX {κ : SymmetricCubic V} (hκ : κ ≠ 0) :
    -(3 / 4 : ℝ) • sphereGradX κ =
      rescaledField κ - (⟪rescaledField κ, κ⟫ / ‖κ‖ ^ 2) • κ := by
  have ha : ‖κ‖ ≠ 0 := norm_ne_zero_iff.mpr hκ
  have hF : rescaledField κ = (1 / 2 : ℝ) • κ - gradA4 κ := by rw [gradA4]; abel
  rw [sphereGradX, smul_smul, hF, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  match_scalars
  · ring
  · field_simp
    ring

/-- `‖∇_S X(κ)‖² = (16/9)(‖∇A₄(κ)‖² − 16 A₄(κ)²/‖κ‖²)` for `κ ≠ 0`. -/
theorem norm_sphereGradX_sq {κ : SymmetricCubic V} (hκ : κ ≠ 0) :
    ‖sphereGradX κ‖ ^ 2 = 16 / 9 * (‖gradA4 κ‖ ^ 2 - 16 * A4 κ ^ 2 / ‖κ‖ ^ 2) := by
  have ha : ‖κ‖ ≠ 0 := norm_ne_zero_iff.mpr hκ
  rw [sphereGradX, norm_smul, mul_pow, norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_gradA4_self]
  norm_num
  field_simp
  simp only [sq_abs]
  ring

/-- `X` of the shape is `X` of the coupling. -/
theorem X_shape {κ : SymmetricCubic V} (hκ : κ ≠ 0) : X (shape κ) = X κ := by
  have ha : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hb : 0 < Real.sqrt (N (Module.finrank ℝ V)) := Real.sqrt_pos.mpr (N_pos_of_ne_zero hκ)
  rw [shape, X_smul (by positivity)]

/-- The sphere gradient at the shape: `∇_S X(shape κ) = (√N/‖κ‖)³ ∇_S X(κ)`. -/
theorem sphereGradX_shape {κ : SymmetricCubic V} (hκ : κ ≠ 0) :
    sphereGradX (shape κ) =
      (Real.sqrt (N (Module.finrank ℝ V)) / ‖κ‖) ^ 3 • sphereGradX κ := by
  have ha : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hb : 0 < Real.sqrt (N (Module.finrank ℝ V)) := Real.sqrt_pos.mpr (N_pos_of_ne_zero hκ)
  rw [shape, sphereGradX_smul (by positivity)]

end

end CubicRigidity
