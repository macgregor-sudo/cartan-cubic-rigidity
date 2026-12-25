module

public import CubicRigidity.Flow.Squares.Residual
public import ThirteenPlanes.PencilFlow.Hessian.Gradient

/-!
# The gradient of the quartic part, the radial identity and the sphere gradient of `X`

The one-loop field of cartan-cubic-planes is `rescaledField κ = −∇A(κ)` for the coefficient
metric (`ThirteenPlanes.PencilFlow.HessianBridge.aFunction_hasFDerivAt`). Since
`A(κ) = −¼‖κ‖² + A₄(κ)`, the gradient of the quartic part is `∇A₄(κ) = ½κ − rescaledField κ`.

## Main results

* `hasFDerivAt_A4`: `∇A₄(κ) = gradA4 κ = ½κ − rescaledField κ`.
* `inner_gradA4_self`: Euler's identity `⟪∇A₄(κ), κ⟫ = 4A₄(κ)` (paper, proof of Lemma 6.9).
* `inner_rescaledField_self`: the radial identity `⟪rescaledField κ, κ⟫ = ½‖κ‖² − 4A₄(κ)`.
* `inner_rescaledField_self_le`: the bound `⟪rescaledField κ, κ⟫ ≤ ½‖κ‖² − c‖κ‖⁴` with
  `c = (n+10)/(2n(n+2))`, from `X ≥ 0`; hence the one-loop field points inward outside a ball.
* `sphereGradX`: the intrinsic gradient `∇_S X` on the sphere `‖T‖² = N`, the tangent
  projection of `(4/3)∇A₄(T)`; `inner_sphereGradX_self` (it is tangent) and
  `hasDerivAt_X_line` (it is the derivative of `X` along tangent lines on the sphere).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The gradient `∇A₄(κ) = ½κ − rescaledField κ` of the quartic part of the potential. -/
def gradA4 (κ : SymmetricCubic V) : SymmetricCubic V := (1 / 2 : ℝ) • κ - rescaledField κ

/-- `A₄ = A + ¼‖·‖²` as functions. -/
theorem A4_eq_fun : (A4 : SymmetricCubic V → ℝ) = fun κ => aFunction κ + 1 / 4 * ‖κ‖ ^ 2 := by
  funext κ; rw [aFunction_eq]; ring

/-- The gradient of `A₄` for the coefficient metric is `gradA4`. -/
theorem hasFDerivAt_A4 (κ : SymmetricCubic V) :
    HasFDerivAt A4 (InnerProductSpace.toDual ℝ (SymmetricCubic V) (gradA4 κ)) κ := by
  rw [A4_eq_fun]
  have h := (PencilFlow.HessianBridge.aFunction_hasFDerivAt κ).add
    ((hasStrictFDerivAt_norm_sq κ).hasFDerivAt.const_mul (1 / 4 : ℝ))
  convert h using 1
  ext w
  simp [gradA4]
  ring

/-- The derivative of `A₄` along the line `t ↦ T + t w` at `t = 0` is `⟪∇A₄(T), w⟫`. -/
theorem hasDerivAt_A4_line (T w : SymmetricCubic V) :
    HasDerivAt (fun t : ℝ => A4 (T + t • w)) ⟪gradA4 T, w⟫ 0 := by
  have hl : HasDerivAt (fun t : ℝ => T + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add T
  have h := (hasFDerivAt_A4 (T + (0 : ℝ) • w)).comp_hasDerivAt (0 : ℝ) hl
  simp only [zero_smul, add_zero, InnerProductSpace.toDual_apply_apply] at h
  exact h

/-- **Euler's identity** for the quartic `A₄`: `⟪∇A₄(κ), κ⟫ = 4 A₄(κ)`. -/
theorem inner_gradA4_self (κ : SymmetricCubic V) : ⟪gradA4 κ, κ⟫ = 4 * A4 κ := by
  have h1 := hasDerivAt_A4_line κ κ
  have hfun : (fun t : ℝ => A4 (κ + t • κ)) = fun t => A4 κ * (1 + t) ^ 4 := by
    funext t
    rw [show κ + t • κ = (1 + t) • κ by rw [add_smul, one_smul], A4_smul]; ring
  rw [hfun] at h1
  have h2 : HasDerivAt (fun t : ℝ => A4 κ * (1 + t) ^ 4) (A4 κ * (4 * (1 + 0) ^ 3 * 1)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 4).const_mul (A4 κ)
  rw [h1.unique h2]; ring

/-- **The radial identity**: `⟪rescaledField κ, κ⟫ = ½‖κ‖² − 4 A₄(κ)`. -/
theorem inner_rescaledField_self (κ : SymmetricCubic V) :
    ⟪rescaledField κ, κ⟫ = 1 / 2 * ‖κ‖ ^ 2 - 4 * A4 κ := by
  have h := inner_gradA4_self κ
  rw [gradA4, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  linarith

/-- **Radial bound**: `⟪rescaledField κ, κ⟫ ≤ ½‖κ‖² − ((n+10)/(2n(n+2)))‖κ‖⁴` for every
cubic `κ`, from `A₄(κ) ≥ ((n+10)/(8n(n+2)))‖κ‖⁴`, itself a form of `X ≥ 0`.
Hence the one-loop field points inward outside a ball. -/
theorem inner_rescaledField_self_le (κ : SymmetricCubic V) :
    ⟪rescaledField κ, κ⟫ ≤ 1 / 2 * ‖κ‖ ^ 2 -
      ((Module.finrank ℝ V : ℝ) + 10) / (2 * (Module.finrank ℝ V : ℝ) *
        ((Module.finrank ℝ V : ℝ) + 2)) * ‖κ‖ ^ 4 := by
  rw [inner_rescaledField_self]
  have h := A4_ge κ
  have key : ∀ a b : ℝ, a / b = 4 * (a / (4 * b)) := fun a b => by
    rw [mul_div_assoc', mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have : ((Module.finrank ℝ V : ℝ) + 10) / (2 * (Module.finrank ℝ V : ℝ) *
      ((Module.finrank ℝ V : ℝ) + 2)) = 4 * (((Module.finrank ℝ V : ℝ) + 10) /
        (8 * (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) + 2))) := by
    rw [key ((Module.finrank ℝ V : ℝ) + 10)
      (2 * (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) + 2))]
    ring_nf
  rw [this]
  nlinarith

/-! ### The sphere gradient of `X` -/

/-- The intrinsic gradient `∇_S X(T)` of `X` on the sphere through `T`: the projection of
`(4/3)∇A₄(T)` orthogonal to `T` (paper, Lemma 6.8 and Lemma 6.9). -/
def sphereGradX (T : SymmetricCubic V) : SymmetricCubic V :=
  (4 / 3 : ℝ) • (gradA4 T - (⟪gradA4 T, T⟫ / ‖T‖ ^ 2) • T)

/-- The sphere gradient is tangent: `⟪∇_S X(T), T⟫ = 0`. -/
theorem inner_sphereGradX_self (T : SymmetricCubic V) : ⟪sphereGradX T, T⟫ = 0 := by
  by_cases hT : T = 0
  · rw [hT, inner_zero_right]
  have hk : 0 < ‖T‖ := norm_pos_iff.mpr hT
  rw [sphereGradX, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)]
  ring

/-- On tangent directions the sphere gradient pairs as `(4/3)∇A₄`. -/
theorem inner_sphereGradX_of_inner_eq_zero (T : SymmetricCubic V) {w : SymmetricCubic V}
    (hw : ⟪T, w⟫ = 0) : ⟪sphereGradX T, w⟫ = 4 / 3 * ⟪gradA4 T, w⟫ := by
  rw [sphereGradX, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hw]
  ring

/-- `sphereGradX` is the gradient of `X` along the sphere: on `‖T‖² = N`, `T ≠ 0`, for every
tangent direction `w ⊥ T` the derivative of `t ↦ X(T + t w)` at `0` is `⟪∇_S X(T), w⟫`. -/
theorem hasDerivAt_X_line {T : SymmetricCubic V} (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V))
    (hT0 : T ≠ 0) {w : SymmetricCubic V} (hw : ⟪T, w⟫ = 0) :
    HasDerivAt (fun t : ℝ => X (T + t • w)) ⟪sphereGradX T, w⟫ 0 := by
  set N' := N (Module.finrank ℝ V)
  have hN : 0 < N' := by rw [← hT]; exact pow_pos (norm_pos_iff.mpr hT0) 2
  -- Along the line the squared norm is `N + t²‖w‖²`.
  have hnorm : ∀ t : ℝ, ‖T + t • w‖ ^ 2 = N' + t ^ 2 * ‖w‖ ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm T w, hw, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hT]
    ring
  have hne : ∀ t : ℝ, T + t • w ≠ 0 := by
    intro t h
    have := hnorm t
    rw [h, norm_zero] at this
    nlinarith [sq_nonneg t, sq_nonneg ‖w‖]
  have hfun : (fun t : ℝ => X (T + t • w)) = fun t =>
      4 / 3 * ((N' / (N' + t ^ 2 * ‖w‖ ^ 2)) ^ 2 * A4 (T + t • w) -
        N' * ((Module.finrank ℝ V : ℝ) + 10) / 16) := by
    funext t; rw [X_eq_of_ne_zero (hne t), hnorm]
  rw [hfun]
  have hden : HasDerivAt (fun t : ℝ => N' + t ^ 2 * ‖w‖ ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w‖ ^ 2)).const_add N'
  have hq : HasDerivAt (fun t : ℝ => (N' / (N' + t ^ 2 * ‖w‖ ^ 2)) ^ 2) 0 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) N').div hden (by simp [hN.ne'])).pow 2
    convert h1 using 1
    simp
  have h := ((hq.mul (hasDerivAt_A4_line T w)).sub_const
    (N' * ((Module.finrank ℝ V : ℝ) + 10) / 16)).const_mul (4 / 3 : ℝ)
  convert h using 1
  rw [inner_sphereGradX_of_inner_eq_zero T hw]
  simp [div_self hN.ne']

end

end CubicRigidity
