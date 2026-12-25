module

public import CubicRigidity.Main.Assembly
public import CubicRigidity.Rigidity.OneSidedStab
public import CubicRigidity.Floor.Ternary.Axis
public import CubicRigidity.Flow.Lojasiewicz

/-!
# Unconditional forms of the gap theorem, the distance bound and the rigidity corollary

The statements `GapRule`, `StabRule`, `RigidityRule` and `TernaryRule` are proved
(`CubicRigidity.Main.Assembly`, `CubicRigidity.Floor.Ternary`). This file restates the printed
results that consume them with explicit quantifiers and none of these as hypotheses.

## Main results

* `gap_theorem` (Theorem 5.6, (5.8)): the least deviation over all dimensions `n ≥ 3` outside
  `{5, 8, 14, 26}` and all nonzero cubics is `1/14`, attained exactly for the ternary cubic
  in dimension three. A minimizer exists in each excluded dimension.
* `stab_theorem` (Theorem 5.9): in the printed minimum form.
* `rigidity_corollary` (Corollary 5.10).
* `onesided_stab` (Corollary 3.9, second clause).
* `rigidityConstant_optimal_mem_Icc`, `ternary_example` (Remark 5.11).
* `one_div_fourteen_le_mul_excess`, `four_fields_excess` (the consequences for the excess of the
  peak drawn in the discussion, in particular `η > 1/126` and peak ratio `> 127/1512` for four
  fields).

## References

* G. Blekherman, Discrete Comput. Geom. 32 (2004), Theorem 6.3, through Corollary 3.9.
* V. G. Tkachev, on the cubic eikonal equation (2010), Theorem 1.1, through Proposition 3.3.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module Metric

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-! ### Theorem 5.6 -/

/-- The set of deviations of nonzero cubics on `ℝⁿ`, over all dimensions `n ≥ 3` outside the
Cartan dimensions `{5, 8, 14, 26}`: the set whose infimum is (5.8). -/
def gapDeviations : Set ℝ :=
  {d | ∃ n : ℕ, 3 ≤ n ∧ ¬ allowed n ∧
    ∃ T : SymmetricCubic (EuclideanSpace ℝ (Fin n)), T ≠ 0 ∧ deviation T = d}

/-- **Theorem 5.6** (5.8). Outside the four Cartan dimensions the least deviation is
`1/14`:

* `1/14` is the least element of the set of deviations of nonzero cubics on `ℝⁿ`, over all
  `n ≥ 3` with `n ∉ {5, 8, 14, 26}` (so the infimum over `n` is attained);
* in every such dimension, on any real inner product space, the minimum of `δ` over nonzero
  cubics is attained, every nonzero cubic has `δ(T) ≥ 1/14`, and `δ(T) = 1/14` exactly when
  `n = 3` and `T` is the ternary cubic `s³ − 3s‖y‖²` up to scale and orthogonal change of
  variables. -/
theorem gap_theorem :
    IsLeast gapDeviations (1 / 14) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      3 ≤ finrank ℝ E → ¬ allowed (finrank ℝ E) →
      (∃ T₀ : SymmetricCubic E, T₀ ≠ 0 ∧
        ∀ T : SymmetricCubic E, T ≠ 0 → deviation T₀ ≤ deviation T) ∧
      ∀ T : SymmetricCubic E, T ≠ 0 →
        1 / 14 ≤ deviation T ∧ (deviation T = 1 / 14 ↔ finrank ℝ E = 3 ∧ IsTernary T) := by
  refine ⟨⟨?_, ?_⟩, fun E _ _ _ hn hna => ⟨(gapRule E hn hna).2, (gapRule E hn hna).1⟩⟩
  · -- attained in dimension three by a ternary cubic
    have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    obtain ⟨hall, T, hT0, hT⟩ := ternaryRule (EuclideanSpace ℝ (Fin 3)) h3
    exact ⟨3, le_rfl, by simp [allowed], T, hT0, ((hall T hT0).2.mpr hT)⟩
  · -- lower bound in every dimension, by the gap theorem
    rintro d ⟨n, hn, hna, T, hT0, rfl⟩
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    exact ((gapRule (EuclideanSpace ℝ (Fin n)) (hfin.symm ▸ hn) (hfin.symm ▸ hna)).1 T hT0).1

/-! ### Theorem 5.9 and Corollary 5.10 -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Cartan orbit is compact in dimension `n ≥ 3`: it is closed (the zero set of the
residual) and bounded (every element has `‖C‖² = N`). -/
theorem isCompact_orbit (hn : 3 ≤ finrank ℝ E) : IsCompact (orbit E) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_orbit hn) ?_
  refine (Metric.isBounded_iff_subset_closedBall (0 : SymmetricCubic E)).mpr
    ⟨Real.sqrt (N (finrank ℝ E)), fun C hC => ?_⟩
  rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg C), norm_sq_of_mem_orbit hC]

/-- **Theorem 5.9**, printed form. Let `n ≥ 3` and `T` a nonzero cubic. If
`δ(T) ≤ 1/100`, then `n ∈ {5, 8, 14, 26}` and the minimum of `‖T − √r_T C‖` over the Cartan
orbit `𝒪_n` is attained and is at most `13 δ(T) ‖T‖`. -/
theorem stab_theorem (hn : 3 ≤ finrank ℝ E) {T : SymmetricCubic E} (hT : T ≠ 0)
    (hδ : deviation T ≤ 1 / 100) :
    allowed (finrank ℝ E) ∧
      ∃ C₀ ∈ orbit E, (∀ C ∈ orbit E,
          ‖T - Real.sqrt (reference T) • C₀‖ ≤ ‖T - Real.sqrt (reference T) • C‖) ∧
        ‖T - Real.sqrt (reference T) • C₀‖ ≤ 13 * deviation T * ‖T‖ := by
  obtain ⟨hall, C, hC, hle⟩ := stabRule E hn T hT hδ
  -- minimize the continuous distance over the compact orbit
  obtain ⟨C₀, hC₀, hmin⟩ := (isCompact_orbit hn).exists_isMinOn ⟨C, hC⟩
    (Continuous.continuousOn (f := fun C : SymmetricCubic E =>
      ‖T - Real.sqrt (reference T) • C‖) (by fun_prop))
  exact ⟨hall, C₀, hC₀, fun C' hC' => hmin hC', (hmin hC).trans hle⟩

/-- **Corollary 5.10**, printed form. For `n ≥ 3` and every nonzero cubic `T`,
`δ(T) ≥ (1/100) dist(T, 𝒞_n)/‖T‖`, with the Frobenius distance to the Cartan cone. -/
theorem rigidity_corollary (hn : 3 ≤ finrank ℝ E) {T : SymmetricCubic E} (hT : T ≠ 0) :
    1 / 100 * infDist T (cone E) / ‖T‖ ≤ deviation T :=
  rigidityRule E hn T hT

/-! ### Corollary 3.9 -/

/-- **Corollary 3.9**, both clauses, unconditional. Let `n ≥ 3`, `T ≠ 0`,
`η = max_{‖x‖=1} ‖T(x,x)‖²/r_T − 1` and `D = n(n+1)/2`. Then `δ(T) ≤ (D − 1)η`; and if
`(D − 1)η ≤ 1/100`, the conclusion of Theorem 5.9 holds with `(D − 1)η` in place of `δ(T)`:
`n ∈ {5, 8, 14, 26}` and some `C` in the Cartan orbit has `‖T − √r_T C‖ ≤ 13(D − 1)η‖T‖`. -/
theorem onesided_stab (hn : 3 ≤ finrank ℝ E) {T : SymmetricCubic E} (hT : T ≠ 0) :
    deviation T ≤ ((finrank ℝ E : ℝ) * (finrank ℝ E + 1) / 2 - 1) *
        (peak T / reference T - 1) ∧
    (((finrank ℝ E : ℝ) * (finrank ℝ E + 1) / 2 - 1) * (peak T / reference T - 1) ≤ 1 / 100 →
      allowed (finrank ℝ E) ∧
        ∃ C ∈ orbit E, ‖T - Real.sqrt (reference T) • C‖ ≤
          13 * (((finrank ℝ E : ℝ) * (finrank ℝ E + 1) / 2 - 1) *
            (peak T / reference T - 1)) * ‖T‖) :=
  ⟨deviation_le_mul_excess (by omega) hT, onesided_stab_of stabRule hn hT⟩

/-! ### Remark 5.11 -/

/-- **The ternary example of Remark 5.11.** On `ℝ³` the axial cubic `s³ − 3s‖y‖²` (axis the
first basis vector) is nonzero, ternary, has deviation `1/14` and lies at distance `‖T‖` from
the Cartan cone, which is `{0}` in dimension three. -/
theorem ternary_example :
    ∃ T : SymmetricCubic (EuclideanSpace ℝ (Fin 3)), T ≠ 0 ∧ IsTernary T ∧
      deviation T = 1 / 14 ∧ infDist T (cone _) = ‖T‖ := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hne : axialCubic e ≠ 0 := by
    intro h0
    have h := norm_sq_axialCubic he
    rw [h0, norm_zero, h3] at h
    norm_num at h
  have hdev := (deviation_axialCubic_values he).2.1 h3
  refine ⟨axialCubic e, hne, ((ternaryRule _ h3).1 _ hne).2.mp hdev, hdev,
    infDist_cone_eq_norm_of_finrank_three h3 _⟩

/-- **Remark 5.11.** The optimal constant in (1.3), the supremum of all valid constants
`c` (those with `δ(T) ≥ c · dist(T, 𝒞_n)/‖T‖` for every nonzero cubic in every dimension
`n ≥ 3`), lies in `[1/100, 1/14]`: `1/100` is valid (Corollary 5.10) and no constant above `1/14`
is valid (`ternary_example`). -/
theorem rigidityConstant_optimal_mem_Icc :
    RigidityConstant (1 / 100) ∧ (∀ c : ℝ, RigidityConstant c → c ≤ 1 / 14) ∧
      sSup {c : ℝ | RigidityConstant c} ∈ Set.Icc (1 / 100 : ℝ) (1 / 14) := by
  obtain ⟨h100, h14⟩ := rigidityConstant_bounds rigidityRule ternaryRule
  have hbdd : BddAbove {c : ℝ | RigidityConstant c} := ⟨1 / 14, fun c hc => h14 c hc⟩
  exact ⟨h100, h14, le_csSup hbdd h100, csSup_le ⟨_, h100⟩ h14⟩

/-! ### The excess of the peak (discussion) -/

/-- **The gap bounds the excess of the peak** (discussion, "Excess of the peak alone", from
Theorem 5.6 and Corollary 3.9). In a dimension `n ≥ 3` outside `{5, 8, 14, 26}`, every nonzero cubic
has `(D − 1)η ≥ 1/14`, where `η = max ‖T(x,x)‖²/r_T − 1` and `D = n(n+1)/2`; that is,
`η ≥ 1/(7(n − 1)(n + 2))`. -/
theorem one_div_fourteen_le_mul_excess (hn : 3 ≤ finrank ℝ E) (hna : ¬ allowed (finrank ℝ E))
    {T : SymmetricCubic E} (hT : T ≠ 0) :
    1 / 14 ≤ ((finrank ℝ E : ℝ) * (finrank ℝ E + 1) / 2 - 1) * (peak T / reference T - 1) ∧
      1 / (7 * ((finrank ℝ E : ℝ) - 1) * ((finrank ℝ E : ℝ) + 2)) ≤
        peak T / reference T - 1 := by
  have h1 := ((gapRule E hn hna).1 T hT).1.trans (deviation_le_mul_excess (by omega) hT)
  refine ⟨h1, ?_⟩
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hpos : 0 < 7 * ((finrank ℝ E : ℝ) - 1) * ((finrank ℝ E : ℝ) + 2) := by
    have : 0 < (finrank ℝ E : ℝ) - 1 := by linarith
    positivity
  rw [div_le_iff₀ hpos]
  nlinarith

/-- **Four fields** (discussion, "Excess of the peak alone"). In dimension four
(`D = 10`, `N = 12`), Theorem 5.6 gives `δ_*(4) > 1/14`, so by Corollary 3.9 the excess of the peak
`η = max ‖T(x,x)‖²/r_T − 1` exceeds `1/126` uniformly, and the ratio
`max_{‖x‖=1} ‖T(x,x)‖² / ‖T‖²` exceeds `127/1512` uniformly, over nonzero cubics: there are
constants `η₀ > 1/126` and `ρ₀ > 127/1512` bounding these quantities from below. The axial cubic
`s³ − 3s‖y‖²` has ratio `1/10`. -/
theorem four_fields_excess (h4 : finrank ℝ E = 4) :
    (∃ η₀ : ℝ, 1 / 126 < η₀ ∧
      ∀ T : SymmetricCubic E, T ≠ 0 → η₀ ≤ peak T / reference T - 1) ∧
    (∃ ρ₀ : ℝ, 127 / 1512 < ρ₀ ∧
      ∀ T : SymmetricCubic E, T ≠ 0 → ρ₀ ≤ peak T / ‖T‖ ^ 2) ∧
    ∀ e : E, ‖e‖ = 1 → peak (axialCubic e) / ‖axialCubic e‖ ^ 2 = 1 / 10 := by
  have hn : 3 ≤ finrank ℝ E := by omega
  have hna : ¬ allowed (finrank ℝ E) := by rw [h4]; simp [allowed]
  -- a minimizer of the deviation, with `δ(T₀) > 1/14`
  obtain ⟨T₀, hT₀, hmin⟩ := (gapRule E hn hna).2
  have hlt : 1 / 14 < deviation T₀ := one_div_fourteen_lt_deviation (by omega) hna hT₀
  have hD : ((finrank ℝ E : ℝ) * (finrank ℝ E + 1) / 2 - 1) = 9 := by rw [h4]; norm_num
  -- `η(T) ≥ δ(T)/9 ≥ δ(T₀)/9`
  have hη : ∀ T : SymmetricCubic E, T ≠ 0 → deviation T₀ / 9 ≤ peak T / reference T - 1 := by
    intro T hT
    have h := deviation_le_mul_excess (by omega) hT
    rw [hD] at h
    have := hmin T hT
    linarith
  -- `peak/‖T‖² = (1 + η)/12`
  have hratio : ∀ T : SymmetricCubic E, T ≠ 0 →
      peak T / ‖T‖ ^ 2 = (1 + (peak T / reference T - 1)) / 12 := by
    intro T hT
    have hT2 : ‖T‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT)
    rw [reference, N, h4]
    field_simp
    ring
  refine ⟨⟨deviation T₀ / 9, by linarith, hη⟩,
    ⟨(1 + deviation T₀ / 9) / 12, by linarith, fun T hT => ?_⟩, fun e he => ?_⟩
  · rw [hratio T hT]
    have := hη T hT
    linarith
  · -- the axial cubic: `‖T(x,x)‖ = ‖x‖²`, so the peak is one, and `‖T‖² = 3n − 2 = 10`
    have hpeak : peak (axialCubic e) = 1 := by
      obtain ⟨x, hx, hxp⟩ := exists_peak_eq (axialCubic e) (by omega)
      rw [← hxp, norm_squareMap_axialCubic he, hx]
      norm_num
    rw [hpeak, norm_sq_axialCubic he, h4]
    norm_num

end

end CubicRigidity
