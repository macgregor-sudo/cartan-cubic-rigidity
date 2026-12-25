module

public import CubicRigidity.Tools.Round

/-!
# Numerical constants of the distance bound (Theorem 5.9)

The proof of Theorem 5.9 rounds the pencil of (5.4) with relative error `t = 5δ` (Lemma 4.1) and
bounds the sum in (4.1), `∑_{j<q} (r_j² + (q - 1 - j) b_j²)`, by a multiple of `δ²`. This file proves
that bound and the four numerical inequalities `B_m ≤ 169 N` closing the theorem.

## Main results

* `stabCostBound_le`: for `0 ≤ δ ≤ 1/100` and `q ≤ 9`,
  `costBound (5δ) q ≤ δ² · costConst q`, with
  `costConst q = ∑_{j<q} (100/(20 - j))² (0.52² + (q - 1 - j) · 12/11)`;
* `stabConst_le`: for `m ∈ {1, 2, 4, 8}`, `p = 2m`, `q = m + 1`, `n = 3m + 2`, the constant
  `stabConst m` collecting all terms of (5.10) is at most `169 N(n)`.

The printed proof uses `1/(1 - t_j) ≤ (20 - j)/(19 - j)`; here the uniform bound
`1/(1 - t_j) ≤ 12/11` suffices (the four constants become about 311, 1280, 7214 and 54289,
against `169 N = 2957.5, 6760, 18928, 61516`).
-/

@[expose] public section

namespace CubicRigidity

noncomputable section

/-- The constant multiplying `δ²` in the bound for the sum in (4.1) at relative error `5δ` (paper, proof of
Theorem 5.9, with the uniform bound `12/11` on `1/(1 - t_j)`). -/
def costConst (q : ℕ) : ℝ :=
  ∑ j ∈ Finset.range q,
    (100 / (20 - (j : ℝ))) ^ 2 * ((13 / 25) ^ 2 + ((q - 1 - j : ℕ) : ℝ) * (12 / 11))

/-- One term of the sum in (4.1). For `0 ≤ δ ≤ 1/100`, `j ≤ 8` and `k ≥ 0`, with
`t = t_j(5δ) = 5δ/(1 - 5jδ)`, `r = 1 - √(1 - t)` and `b = t/√(1 - t)`:
`r² + k b² ≤ δ² (100/(20 - j))² (0.52² + 12k/11)`. The steps are `t ≤ 100δ/(20 - j) ≤ 1/12`,
`r ≤ 0.52 t` and `b² = t²/(1 - t) ≤ 12t²/11`. -/
theorem roundR_sq_add_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 100) {j : ℕ} (hj : j ≤ 8)
    {k : ℝ} (hk : 0 ≤ k) :
    roundR (5 * δ) j ^ 2 + k * roundB (5 * δ) j ^ 2 ≤
      δ ^ 2 * ((100 / (20 - (j : ℝ))) ^ 2 * ((13 / 25) ^ 2 + k * (12 / 11))) := by
  have hJ : (j : ℝ) ≤ 8 := by exact_mod_cast hj
  have hJ0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the error bound `t = 5δ / (1 - 5jδ)` and its two estimates
  set t := roundT (5 * δ) j with ht
  have hden : (20 - (j : ℝ)) / 20 ≤ 1 - (j : ℝ) * (5 * δ) := by nlinarith
  have hden0 : 0 < (20 - (j : ℝ)) / 20 := by linarith
  have ht0 : 0 ≤ t := by
    rw [ht, roundT]; exact div_nonneg (by linarith) (by linarith)
  have htle : t ≤ 100 * δ / (20 - (j : ℝ)) := by
    rw [ht, roundT]
    calc 5 * δ / (1 - (j : ℝ) * (5 * δ)) ≤ 5 * δ / ((20 - (j : ℝ)) / 20) :=
          div_le_div_of_nonneg_left (by linarith) hden0 hden
      _ = 100 * δ / (20 - (j : ℝ)) := by field_simp; ring
  have h20 : (0 : ℝ) < 20 - j := by linarith
  have ht12 : t ≤ 1 / 12 := by
    refine htle.trans ?_
    rw [div_le_iff₀ h20]; nlinarith
  -- `r ≤ 0.52 t`
  have hr0 : 0 ≤ roundR (5 * δ) j := by
    rw [roundR, ← ht, sub_nonneg]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hrle : roundR (5 * δ) j ≤ 13 / 25 * t := by
    rw [roundR, ← ht]
    have : 1 - 13 / 25 * t ≤ Real.sqrt (1 - t) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  -- `b² = t² / (1 - t) ≤ 12 t² / 11`
  have hb : roundB (5 * δ) j ^ 2 ≤ 12 / 11 * t ^ 2 := by
    rw [roundB, ← ht, div_pow, Real.sq_sqrt (by linarith)]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg t]
  have hr2 : roundR (5 * δ) j ^ 2 ≤ (13 / 25) ^ 2 * t ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hr0 hrle 2
  have ht2 : t ^ 2 ≤ δ ^ 2 * (100 / (20 - (j : ℝ))) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ ht0 ?_ 2
    rw [mul_div_assoc', mul_comm]; exact htle
  calc roundR (5 * δ) j ^ 2 + k * roundB (5 * δ) j ^ 2
      ≤ (13 / 25) ^ 2 * t ^ 2 + k * (12 / 11 * t ^ 2) := by gcongr
    _ = t ^ 2 * ((13 / 25) ^ 2 + k * (12 / 11)) := by ring
    _ ≤ δ ^ 2 * (100 / (20 - (j : ℝ))) ^ 2 * ((13 / 25) ^ 2 + k * (12 / 11)) := by
        gcongr
    _ = _ := by ring

/-- **The sum in (4.1) at relative error `5δ`** (paper, proof of Theorem 5.9). For `0 ≤ δ ≤ 1/100` and
`q ≤ 9`, `∑_{j<q} (r_j² + (q - 1 - j) b_j²) ≤ δ² · costConst q`, where `r_j`, `b_j` are the
constants of Lemma 4.1 at `ε = 5δ`. -/
theorem stabCostBound_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 100) {q : ℕ} (hq : q ≤ 9) :
    costBound (5 * δ) q ≤ δ ^ 2 * costConst q := by
  rw [costBound, costConst, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjq : j < q := Finset.mem_range.mp hj
  exact roundR_sq_add_le hδ0 hδ (by omega) (Nat.cast_nonneg _)

/-- The constant `B_m` of the proof of Theorem 5.9, with `p = 2m`, `q = m + 1`, `n = 3m + 2`:
`0.51² + 3(n - 1) 1.26² + (p² + 3q²) 2.5² + q² 1.1² + (9/4) p · costConst q`. -/
def stabConst (m : ℕ) : ℝ :=
  (51 / 100) ^ 2 + 3 * ((2 * m : ℕ) + (m + 1 : ℕ) : ℝ) * (126 / 100) ^ 2 +
    (((2 * m : ℕ) : ℝ) ^ 2 + 3 * ((m + 1 : ℕ) : ℝ) ^ 2) * (5 / 2) ^ 2 +
    ((m + 1 : ℕ) : ℝ) ^ 2 * (11 / 10) ^ 2 +
    9 / 4 * ((2 * m : ℕ) : ℝ) * costConst (m + 1)

/-- **The four numerical bounds of Theorem 5.9**: for `m ∈ {1, 2, 4, 8}`,
`B_m ≤ 169 · N(3m + 2)` (with `N(n) = n(n + 2)/2`). -/
theorem stabConst_le {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8) :
    stabConst m ≤ 169 * ((3 * m + 2 : ℕ) : ℝ) * (((3 * m + 2 : ℕ) : ℝ) + 2) / 2 := by
  rcases hm with rfl | rfl | rfl | rfl <;>
    norm_num [stabConst, costConst, Finset.sum_range_succ]

end

end CubicRigidity
