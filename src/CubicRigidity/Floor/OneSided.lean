module

public import CubicRigidity.Floor.Classification

/-!
# A bound on the deviation from the peak alone

Paper, Corollary 3.9, first clause. With `η = peak T / r_T − 1` (the relative excess of
the peak over the averaging bound, `η ≥ 0` by Proposition 3.3) and `D = n(n+1)/2`,
`δ(T) ≤ (D − 1) η`.

## Main results

* `CubicRigidity.deviation_le_mul_excess`.

## Method

The high side of `‖T(x,x)‖²/r_T − 1` is at most `η`. For the low side, the quartic
`P(x) = (1+η)‖x‖⁴ − ‖T(x,x)‖²/r_T` is nonnegative on the sphere and has mean at most `η` by
Lemma 3.1, so Blekherman's bound (Theorem 3.8) gives `P ≤ Dη` on the sphere; subtracting `η` bounds
the low side by `(D−1)η`.

The statement needs `n ≥ 2`: in dimension one `D = 1`, every nonzero cubic has
`δ = η = 1/2`, and the bound would read `1/2 ≤ 0`. Corollary 3.9 uses `n ≥ 2` for this bound.

## References

* G. Blekherman, Discrete Comput. Geom. 32 (2004), Theorem 6.3, degree four.
-/

open scoped RealInnerProductSpace
open Metric

@[expose] public section

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The relative excess `η = peak T / r_T − 1` is nonnegative (Proposition 3.3). -/
theorem excess_nonneg {T : SymmetricCubic V} (hT : T ≠ 0) : 0 ≤ peak T / reference T - 1 := by
  have hr := reference_pos hT
  rw [sub_nonneg, le_div_iff₀ hr, one_mul]
  exact reference_le_peak T

/-- **Corollary 3.9, first clause.** For `T ≠ 0` on a space of dimension `n ≥ 2`, with
`η = peak T / r_T − 1` and `D = n(n+1)/2`, the deviation satisfies `δ(T) ≤ (D − 1) η`. -/
theorem deviation_le_mul_excess (hn : 2 ≤ Module.finrank ℝ V) {T : SymmetricCubic V}
    (hT : T ≠ 0) :
    deviation T ≤
      ((Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 1) / 2 - 1) *
        (peak T / reference T - 1) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set D : ℝ := (Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 1) / 2 with hD
  set η : ℝ := peak T / reference T - 1 with hη
  have hr := reference_pos hT
  have hη0 : 0 ≤ η := excess_nonneg hT
  have hn' : (2 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hn
  have hD2 : 2 ≤ D := by rw [hD]; nlinarith
  have hpeak : peak T = (1 + η) * reference T := by
    rw [hη]; field_simp; ring
  -- The quartic `P = (1+η)‖x‖⁴ − ‖T(x,x)‖²/r_T`.
  let P : V → ℝ := fun x => (1 + η) * ‖x‖ ^ 4 - (reference T)⁻¹ * ‖T.squareMap x‖ ^ 2
  have hP : P ∈ quarticForms V :=
    Submodule.sub_mem _ (Submodule.smul_mem _ (1 + η) (norm_pow_four_mem_quarticForms (V := V)))
      (Submodule.smul_mem _ (reference T)⁻¹ (norm_squareMap_sq_mem_quarticForms T))
  have hPnn : ∀ x : V, ‖x‖ = 1 → 0 ≤ P x := fun x hx => by
    have h1 := norm_squareMap_sq_le_peak_of_unit T hx
    have h2 : (reference T)⁻¹ * ‖T.squareMap x‖ ^ 2 ≤ 1 + η := by
      rw [inv_mul_le_iff₀ hr, mul_comm, ← hpeak]; exact h1
    simp only [P, hx, one_pow, mul_one]
    linarith
  -- Its mean is at most `η`, by Lemma 3.1.
  have hmean : sphereAverage P ≤ η := by
    have hsplit : sphereAverage P = sphereAverage (fun x : V => (1 + η) * ‖x‖ ^ 4) -
        sphereAverage (fun x => (reference T)⁻¹ * ‖T.squareMap x‖ ^ 2) :=
      sphereAverage_sub (by fun_prop) (continuous_const.mul (continuous_norm_squareMap_sq T))
    have hge : reference T ≤ sphereAverage (fun x => ‖T.squareMap x‖ ^ 2) :=
      norm_sq_div_le_sphereAverage_norm_squareMap_sq T
    have hge' : 1 ≤ (reference T)⁻¹ * sphereAverage (fun x => ‖T.squareMap x‖ ^ 2) := by
      rw [le_inv_mul_iff₀ hr, mul_one]; exact hge
    rw [hsplit, sphereAverage_const_mul, sphereAverage_const_mul, sphereAverage_norm_pow_four]
    linarith
  -- Two-sided bound at each unit vector.
  refine sphereSup_le (f := fun x => |‖T.squareMap x‖ ^ 2 / reference T - 1|)
    (mul_nonneg (by linarith) hη0) fun x hx => ?_
  have hup : ‖T.squareMap x‖ ^ 2 / reference T - 1 ≤ η := by
    have h1 := norm_squareMap_sq_le_peak_of_unit T hx
    rw [hη]
    have := div_le_div_of_nonneg_right h1 hr.le
    linarith
  have hlow : 1 - ‖T.squareMap x‖ ^ 2 / reference T ≤ (D - 1) * η := by
    have h1 := apply_le_mul_sphereAverage_of_nonneg hP hPnn hx
    have h2 : P x ≤ D * η := h1.trans (mul_le_mul_of_nonneg_left hmean (by linarith))
    simp only [P, hx, one_pow, mul_one] at h2
    rw [div_eq_inv_mul]
    linarith
  rw [abs_le]
  constructor
  · linarith
  · nlinarith

end

end CubicRigidity
