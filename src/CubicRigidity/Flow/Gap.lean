module

public import CubicRigidity.Flow.Squares
public import CubicRigidity.Rigidity.Gap

/-!
# The gap of the one-loop potential (paper, Proposition 6.4)

Let `n ≥ 3`, `ν = ‖κ‖²`, `ν* = N k²` and `α_n = 1/(8ν*)`. The identity (6.4),
`A(κ) − A* = α_n (ν − ν*)² + 3X(κ)ν²/(n²(n+2)²)` for `κ ≠ 0`, is
`CubicRigidity.aFunction_sub_floorA_eq` (in `CubicRigidity.Flow.Squares.Residual`). This file
proves the rest of Proposition 6.4.

* `allowed_of_X_le`: if `X(κ) ≤ 1/196` for some `κ ≠ 0`, then `n ∈ {5, 8, 14, 26}`.
* `one_div_196_lt_X`: outside these dimensions `X(κ) > 1/196` for every `κ ≠ 0`.
* `gapValue_lt_aFunction_sub_floorA` and `one_div_lt_gapValue`: outside these dimensions, for
  every `κ`, including `κ = 0`, `A(κ) − A* > g_n(1/196) > 1/(66(n+10)²)`, where
  `g_n(X) = α_n σ ν*²/(α_n + σ)`, `σ = 3X/(n²(n+2)²)` (`gapValue`), is the minimum over the
  strength `ν` of the right side of (6.4).
* `X_le_of_aFunction_sub_floorA_le`: `A(κ) − A* ≤ g_n(1/196)` forces `X(κ) ≤ 1/196`, the form
  in which the gap enters Theorem 6.10.

The case `n = 3` uses Proposition 3.7, taken as the hypothesis `TernaryRule`.

## References

The dimension clause rests on Theorem 5.6 of the paper (here `allowed_of_deviation_le` and
Proposition 3.7) and on (6.3), `δ(T) ≤ √X(T)` with equality only at `X(T) = 0`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-- The minimum over the strength `ν` in (6.4) (paper, proof of Proposition 6.4): with `ν* = N k²`,
`α = 1/(8ν*)` and `σ = 3x/(n²(n+2)²)`, `g_n(x) = α σ ν*²/(α + σ)`. -/
def gapValue (n : ℕ) (x : ℝ) : ℝ :=
  1 / (8 * (N n * kSq n)) * (3 * x / ((n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2)) * (N n * kSq n) ^ 2 /
    (1 / (8 * (N n * kSq n)) + 3 * x / ((n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2))

/-- Completing the square: for `α, σ > 0` and every `ν`,
`α σ c²/(α + σ) ≤ α(ν − c)² + σν²`. -/
theorem div_le_quad_of_pos {α σ c ν : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ) :
    α * σ * c ^ 2 / (α + σ) ≤ α * (ν - c) ^ 2 + σ * ν ^ 2 := by
  have hs : 0 < α + σ := by linarith
  rw [div_le_iff₀ hs]
  nlinarith [sq_nonneg ((α + σ) * ν - α * c)]

/-- `g_n` is strictly increasing on `[0, ∞)`. -/
theorem gapValue_lt_gapValue {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    gapValue n x < gapValue n y := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < N n * kSq n := mul_pos (N_pos hn) (kSq_pos n)
  set c := N n * kSq n
  set α := 1 / (8 * c)
  have hα : 0 < α := by positivity
  set D := (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2
  have hD : 0 < D := by positivity
  have hsx : 0 ≤ 3 * x / D := div_nonneg (by linarith) hD.le
  have hsxy : 3 * x / D < 3 * y / D := by
    apply div_lt_div_of_pos_right _ hD; linarith
  unfold gapValue
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hc2 : 0 < c ^ 2 := by positivity
  have : α * (3 * x / D) * c ^ 2 * (α + 3 * y / D) - α * (3 * y / D) * c ^ 2 * (α + 3 * x / D)
      = α ^ 2 * c ^ 2 * (3 * x / D - 3 * y / D) := by ring
  nlinarith [mul_pos (mul_pos (pow_pos hα 2) hc2) (sub_pos.mpr hsxy)]

/-- For `κ ≠ 0`, `g_n(X(κ)) ≤ A(κ) − A*` ((6.4) minimized over the strength). -/
theorem gapValue_X_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {κ : SymmetricCubic V} (hκ : κ ≠ 0) :
    gapValue (finrank ℝ V) (X κ) ≤ aFunction κ - floorA (finrank ℝ V) := by
  have hn := finrank_pos_of_ne_zero hκ
  have hnr : (0 : ℝ) < finrank ℝ V := by exact_mod_cast hn
  rw [aFunction_sub_floorA_eq hκ]
  have hc : 0 < N (finrank ℝ V) * kSq (finrank ℝ V) := mul_pos (N_pos hn) (kSq_pos _)
  have hσ : 0 ≤ 3 * X κ / ((finrank ℝ V : ℝ) ^ 2 * ((finrank ℝ V : ℝ) + 2) ^ 2) := by
    have := X_nonneg hκ; positivity
  have h := div_le_quad_of_pos (c := N (finrank ℝ V) * kSq (finrank ℝ V)) (ν := ‖κ‖ ^ 2)
    (by positivity : (0 : ℝ) < 1 / (8 * (N (finrank ℝ V) * kSq (finrank ℝ V)))) hσ
  unfold gapValue
  convert h using 2

/-- Closed form: `g_n(1/196) = 3/((n+10)²(196 + 24/(n(n+2)(n+10))))` for `n ≥ 1`. -/
theorem gapValue_one_div_196 {n : ℕ} (hn : 0 < n) :
    gapValue n (1 / 196) =
      3 / (((n : ℝ) + 10) ^ 2 * (196 + 24 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 10)))) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold gapValue N kSq
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h10 : (n : ℝ) + 10 ≠ 0 := by positivity
  field_simp
  ring

/-- The numerical end of Proposition 6.4: `g_n(1/196) > 1/(66(n+10)²)` for `n ≥ 1`, since
`24/(n(n+2)(n+10)) < 2`. -/
theorem one_div_lt_gapValue {n : ℕ} (hn : 0 < n) :
    1 / (66 * ((n : ℝ) + 10) ^ 2) < gapValue n (1 / 196) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [gapValue_one_div_196 hn, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 10) := by positivity
  have h3 : (3 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) := by nlinarith
  have h33 : (33 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 10) := by nlinarith
  have hsmall : 24 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 10)) < 2 := by
    rw [div_lt_iff₀ hp]; nlinarith
  have h10 : 0 < ((n : ℝ) + 10) ^ 2 := by positivity
  nlinarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Proposition 6.4, dimension clause.** For `n ≥ 3` and `κ ≠ 0`, `X(κ) ≤ 1/196` forces
`n ∈ {5, 8, 14, 26}`. By (6.3) the shape `T` has `δ(T) ≤ √X(T) ≤ 1/14`; for
`n ≥ 4` the dimension clause of Theorem 5.6 applies, and for `n = 3` Proposition 3.7 gives
`δ(T) ≥ 1/14`, so `δ(T) = √X(T) = 1/14`, which the equality case of (6.3) excludes. -/
theorem allowed_of_X_le (ht : TernaryRule) (hn : 3 ≤ finrank ℝ E) {κ : SymmetricCubic E}
    (hκ : κ ≠ 0) (hX : X κ ≤ 1 / 196) : allowed (finrank ℝ E) := by
  set T := shape κ
  have hT : ‖T‖ ^ 2 = N (finrank ℝ E) := norm_shape_sq hκ
  have hT0 : T ≠ 0 := by
    intro h
    have hN := N_pos (n := finrank ℝ E) (by omega)
    rw [h, norm_zero] at hT; norm_num at hT; linarith
  have hXT : X T = X κ := by
    rw [X_of_norm_sq_eq hT]; rfl
  have hsq : Real.sqrt (X T) ≤ 1 / 14 := by
    rw [hXT, show (1 / 14 : ℝ) = Real.sqrt (1 / 196) by
      rw [show (1 / 196 : ℝ) = (1 / 14) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX
  have hdev : deviation T ≤ 1 / 14 := (deviation_le_sqrt_X hT).trans hsq
  rcases Nat.lt_or_ge (finrank ℝ E) 4 with h3 | h4
  · -- `n = 3`: Proposition 3.7 forces equality throughout, excluded by (6.3)
    have hn3 : finrank ℝ E = 3 := by omega
    have hlow := ((ht E hn3).1 T hT0).1
    have hδ : deviation T = 1 / 14 := le_antisymm hdev hlow
    have hδX : deviation T = Real.sqrt (X T) :=
      le_antisymm (deviation_le_sqrt_X hT) (hsq.trans hδ.ge)
    have hX0 := X_eq_zero_of_deviation_eq_sqrt_X hT hδX
    rw [hδX, hX0, Real.sqrt_zero] at hδ
    norm_num at hδ
  · exact allowed_of_deviation_le h4 hT0 hdev

/-- **Proposition 6.4, strict form.** Outside `{5, 8, 14, 26}`, `n ≥ 3`, every `κ ≠ 0` has
`X(κ) > 1/196`. -/
theorem one_div_196_lt_X (ht : TernaryRule) (hn : 3 ≤ finrank ℝ E)
    (hna : ¬ allowed (finrank ℝ E)) {κ : SymmetricCubic E} (hκ : κ ≠ 0) : 1 / 196 < X κ :=
  lt_of_not_ge fun h => hna (allowed_of_X_le ht hn hκ h)

/-- **Proposition 6.4, the potential gap.** Outside `{5, 8, 14, 26}`, `n ≥ 3`, for every `κ`, including
`κ = 0`, `A(κ) − A* > g_n(1/196)`. For `κ ≠ 0` minimize (6.4) over the strength and use
`X(κ) > 1/196` with the strict monotonicity of `g_n`; at `κ = 0` use `−A* = ν*/8`. -/
theorem gapValue_lt_aFunction_sub_floorA (ht : TernaryRule) (hn : 3 ≤ finrank ℝ E)
    (hna : ¬ allowed (finrank ℝ E)) (κ : SymmetricCubic E) :
    gapValue (finrank ℝ E) (1 / 196) < aFunction κ - floorA (finrank ℝ E) := by
  have hn0 : 0 < finrank ℝ E := by omega
  by_cases hκ : κ = 0
  · subst hκ
    have hA : aFunction (0 : SymmetricCubic E) = 0 := by
      rw [aFunction_eq]
      have := A4_smul 0 (0 : SymmetricCubic E)
      rw [zero_smul, zero_pow (by norm_num), zero_mul] at this
      rw [this, norm_zero]; norm_num
    rw [hA, gapValue_one_div_196 hn0]
    have hnr : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    unfold floorA N
    set n : ℝ := (finrank ℝ E : ℝ)
    have hp : 0 < n * (n + 2) * (n + 10) := by positivity
    have h196 : 3 / ((n + 10) ^ 2 * (196 + 24 / (n * (n + 2) * (n + 10)))) ≤
        3 / ((n + 10) ^ 2 * 196) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : 0 ≤ 24 / (n * (n + 2) * (n + 10)) := by positivity
      nlinarith [sq_nonneg (n + 10)]
    have hlt : 3 / ((n + 10) ^ 2 * 196) < 0 - -(n * (n + 2) / 2) / (4 * (n + 10)) := by
      rw [show (0 : ℝ) - -(n * (n + 2) / 2) / (4 * (n + 10)) = n * (n + 2) / (8 * (n + 10)) by
        field_simp; ring]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h15 : 15 ≤ n * (n + 2) := by nlinarith
      have h24 : 24 < n * (n + 2) * (n + 10) * 196 := by nlinarith
      have h10 : 0 < n + 10 := by positivity
      nlinarith [mul_lt_mul_of_pos_right h24 h10]
    linarith
  · calc gapValue (finrank ℝ E) (1 / 196)
        < gapValue (finrank ℝ E) (X κ) :=
          gapValue_lt_gapValue hn0 (by norm_num) (one_div_196_lt_X ht hn hna hκ)
      _ ≤ aFunction κ - floorA (finrank ℝ E) := gapValue_X_le hκ

/-- **Proposition 6.4, explicit gap.** Outside `{5, 8, 14, 26}`, `n ≥ 3`, for every `κ` (zero
included), `A(κ) − A* > 1/(66(n+10)²)`. -/
theorem one_div_lt_aFunction_sub_floorA (ht : TernaryRule) (hn : 3 ≤ finrank ℝ E)
    (hna : ¬ allowed (finrank ℝ E)) (κ : SymmetricCubic E) :
    1 / (66 * ((finrank ℝ E : ℝ) + 10) ^ 2) < aFunction κ - floorA (finrank ℝ E) :=
  (one_div_lt_gapValue (by omega)).trans (gapValue_lt_aFunction_sub_floorA ht hn hna κ)

/-- **The sublevel form used by Theorem 6.10** (paper, end of the proof of Proposition 6.4). For `κ ≠ 0`,
`A(κ) − A* ≤ g_n(1/196)` forces `X(κ) ≤ 1/196`. -/
theorem X_le_of_aFunction_sub_floorA_le {κ : SymmetricCubic E} (hκ : κ ≠ 0)
    (hA : aFunction κ - floorA (finrank ℝ E) ≤ gapValue (finrank ℝ E) (1 / 196)) :
    X κ ≤ 1 / 196 := by
  by_contra h
  push Not at h
  have := gapValue_lt_gapValue (finrank_pos_of_ne_zero hκ) (by norm_num) h
  linarith [gapValue_X_le hκ]

end

end CubicRigidity
