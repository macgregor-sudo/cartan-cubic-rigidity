module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The numerical chain of Lemma 6.6

Numerical estimates for Lemma 6.6. Some intermediate constants differ from those in §6.3. With `u = √X(T) ≤ 1/14`, `a = f_T(e)`, `ρ` the norm of the tangent
residual `(2λ² + aλ − 1)`, `D = ‖A − A₀‖`, `γ` the norm of the `UUVV` block of `G`, and `L, J, K`
the norms of the blocks `UUU, UVV, VVV`, the hypotheses are

* `|a − 1| ≤ 0.51u` (Lemma 5.1);
* the placement count `(a² − 1)² + (2/3)ρ² + 0.6724(L² + 3J²) + 3.3124K² + 6γ² ≤ u²`;
* the tangent factor bound `2.82 D ≤ ρ + |1 − a|(3.61 + D)`;
* the defect bound `(3/2) d ≤ 3γ + 3.84 D + LJ + 3.81 K + 2J²`.

The conclusion is `d ≤ 1/5` and that the cost of (5.10), with the rounding bound
`d²/(2(1 − 2d))` of Lemma 6.5 for the pencil term, is at most `16u²`.
-/

@[expose] public section

namespace CubicRigidity

/-- **The numerical chain of Lemma 6.6** (paper, proof of Lemma 6.6). -/
theorem coarse_numeric {u a ρ D γ L J K d : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 14)
    (ha : |a - 1| ≤ 51 / 100 * u) (hρ : 0 ≤ ρ) (hD0 : 0 ≤ D) (hγ : 0 ≤ γ) (hL : 0 ≤ L)
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hd0 : 0 ≤ d)
    (hsum : (a ^ 2 - 1) ^ 2 + 2 / 3 * ρ ^ 2 +
      (6724 / 10000 * (L ^ 2 + 3 * J ^ 2) + 33124 / 10000 * K ^ 2) + 6 * γ ^ 2 ≤ u ^ 2)
    (hD : 282 / 100 * D ≤ ρ + |1 - a| * (361 / 100 + D))
    (hd : 3 / 2 * d ≤ 3 * γ + 384 / 100 * D + L * J + 381 / 100 * K + 2 * J ^ 2) :
    d ≤ 1 / 5 ∧
      (a - 1) ^ 2 + 3 * D ^ 2 + (L ^ 2 + 3 * J ^ 2 + K ^ 2) +
        9 / 4 * (d ^ 2 / (2 * (1 - 2 * d))) ≤ 16 * u ^ 2 := by
  obtain ⟨b, hbdef⟩ : ∃ b, b = |a - 1| := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hbdef ▸ abs_nonneg _
  have hb1 : |1 - a| = b := hbdef ▸ abs_sub_comm 1 a
  rw [hb1] at hD
  rw [← hbdef] at ha
  have hb : b ≤ 51 / 1400 := by linarith only [ha, hu]
  have hab : (a - 1) ^ 2 = b ^ 2 := by rw [hbdef, sq_abs]
  have ha1 : 1 - b ≤ a := by linarith only [hbdef, neg_abs_le (a - 1)]
  -- `(a² − 1)² ≥ 1.96² b²`
  have hxi : (196 / 100) ^ 2 * b ^ 2 ≤ (a ^ 2 - 1) ^ 2 := by
    have h1 : (a ^ 2 - 1) ^ 2 = b ^ 2 * (a + 1) ^ 2 := by rw [← hab]; ring
    rw [h1]
    have h2 : 196 / 100 ≤ a + 1 := by linarith only [ha1, hb]
    have h3 : (196 / 100) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith only [h2]
    exact mul_comm ((196 / 100 : ℝ) ^ 2) (b ^ 2) ▸ mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
  obtain ⟨t0, ht0def⟩ : ∃ t, t = (a ^ 2 - 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨tE, htEdef⟩ : ∃ t, t = 6724 / 10000 * (L ^ 2 + 3 * J ^ 2) + 33124 / 10000 * K ^ 2 :=
    ⟨_, rfl⟩
  rw [← ht0def, ← htEdef] at hsum
  rw [← ht0def] at hxi
  have ht0 : 0 ≤ t0 := ht0def ▸ sq_nonneg _
  have htE : 0 ≤ tE := by rw [htEdef]; positivity
  -- the tangent factor
  have hbD : b * D ≤ 51 / 1400 * D := mul_le_mul_of_nonneg_right hb hD0
  have hDe : ρ + b * (361 / 100 + D) = ρ + 361 / 100 * b + b * D := by ring
  have hD1 : 278 / 100 * D ≤ ρ + 361 / 100 * b := by linarith only [hD, hbD, hDe, hD0]
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = 2 / 3 * ρ ^ 2 + t0 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  have hcs : (ρ + 361 / 100 * b) ^ 2 ≤ 4893 / 1000 * Y := by
    rw [hYdef]; nlinarith only [sq_nonneg (ρ - 15962 / 10000 * b), hxi]
  have hD2 : D ^ 2 ≤ 64 / 100 * Y := by
    have := mul_self_le_mul_self (by positivity) hD1
    nlinarith only [this, hcs, hY0]
  obtain ⟨y, hydef⟩ : ∃ y, y = Real.sqrt Y := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hydef ▸ Real.sqrt_nonneg _
  have hyY : y ^ 2 = Y := hydef ▸ Real.sq_sqrt hY0
  have hDy : D ≤ 8 / 10 * y := by
    nlinarith only [hD2, hyY, hy0, hD0, sq_nonneg (D - 8 / 10 * y), sq_nonneg (D + 8 / 10 * y)]
  -- the cubic blocks
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = Real.sqrt tE := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := hτdef ▸ Real.sqrt_nonneg _
  have hτE : τ ^ 2 = tE := hτdef ▸ Real.sq_sqrt htE
  have hsum' : 6 * γ ^ 2 + Y + τ ^ 2 ≤ u ^ 2 := by rw [hτE, hYdef]; linarith only [hsum]
  have hτu : τ ≤ u := by nlinarith only [hsum', sq_nonneg γ, hY0, hτ0, hu0]
  have hK2 : K ^ 2 ≤ 302 / 1000 * τ ^ 2 := by
    rw [hτE, htEdef]; nlinarith only [sq_nonneg L, sq_nonneg J, sq_nonneg K]
  have hKτ : K ≤ 55 / 100 * τ := by nlinarith only [hK2, hK, hτ0]
  have hLJ3 : L ^ 2 + 3 * J ^ 2 ≤ 14873 / 10000 * τ ^ 2 := by
    rw [hτE, htEdef]; nlinarith only [sq_nonneg L, sq_nonneg J, sq_nonneg K]
  have hLJ : L * J ≤ 43 / 100 * τ ^ 2 := by
    nlinarith only [sq_nonneg (L - 173 / 100 * J), hLJ3]
  have hJJ : 2 * J ^ 2 ≤ 9916 / 10000 * τ ^ 2 := by nlinarith only [sq_nonneg L, hLJ3]
  have hτ14 : τ ≤ 1 / 14 := hτu.trans hu
  have hττ : τ ^ 2 ≤ 1 / 14 * τ := by nlinarith only [hτ14, hτ0]
  have hrest : L * J + 2 * J ^ 2 ≤ 102 / 1000 * τ := by linarith only [hLJ, hJJ, hττ, hτ0]
  -- Cauchy–Schwarz
  have hdS : 3 / 2 * d ≤ 3 * γ + 3072 / 1000 * y + 2198 / 1000 * τ := by
    linarith only [hd, hDy, hKτ, hrest, hτ0]
  have hS2 : (3 * γ + 3072 / 1000 * y + 2198 / 1000 * τ) ^ 2 ≤ 158 / 10 * u ^ 2 := by
    nlinarith only [sq_nonneg (3 * y - 18432 / 1000 * γ), sq_nonneg (3 * τ - 13188 / 1000 * γ),
      sq_nonneg (3072 / 1000 * τ - 2198 / 1000 * y), sq_nonneg γ, sq_nonneg y, sq_nonneg τ,
      hsum', hyY]
  have hd2' : (3 / 2 * d) ^ 2 ≤ 158 / 10 * u ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hdS 2).trans hS2
  have hd2 : d ^ 2 ≤ 4 / 9 * (158 / 10 * u ^ 2) := by nlinarith only [hd2']
  have hd5 : d ≤ 1 / 5 := by
    nlinarith only [hd2, hu, hu0, hd0, sq_nonneg (d - 1 / 5)]
  refine ⟨hd5, ?_⟩
  have hdu : d ≤ 2650 / 1000 * u := by
    nlinarith only [hd2, hu0, hd0, sq_nonneg (d - 2650 / 1000 * u)]
  have hden : 62 / 100 ≤ 1 - 2 * d := by linarith only [hdu, hu]
  have hpen : d ^ 2 / (2 * (1 - 2 * d)) ≤ d ^ 2 / (124 / 100) :=
    div_le_div_of_nonneg_left (sq_nonneg d) (by norm_num) (by linarith only [hden])
  have hab2 : (a - 1) ^ 2 ≤ 2604 / 10000 * t0 := by rw [hab]; nlinarith only [hxi]
  have hYt : t0 ≤ Y := by rw [hYdef]; nlinarith only [sq_nonneg ρ]
  have hfin : 9 / 4 * (d ^ 2 / (124 / 100)) ≤ 1275 / 100 * u ^ 2 := by
    rw [div_eq_mul_inv]; nlinarith only [hd2]
  nlinarith only [hpen, hfin, hab2, hYt, hD2, hLJ3, hK2, hsum', sq_nonneg γ, hY0]

end CubicRigidity
