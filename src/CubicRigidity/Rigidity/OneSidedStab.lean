module

public import CubicRigidity.Floor.OneSided
public import CubicRigidity.Contracts.Rigidity

/-!
# The distance bound from the peak alone (Corollary 3.9, second clause)

With `η = max_{‖x‖=1} 8V_T(x)/r_T − 1 = peak T / r_T − 1` and `D = n(n+1)/2`, the first clause
of Corollary 3.9 gives `δ(T) ≤ (D − 1)η` (`deviation_le_mul_excess`). If `(D − 1)η ≤ 1/100`,
Theorem 5.9 applies, and its conclusion holds with `(D − 1)η` in place of `δ(T)`.

## Main results

* `onesided_stab_of : StabRule → …` (Corollary 3.9, second clause).

## References

* G. Blekherman, Discrete Comput. Geom. 32 (2004), Theorem 6.3, degree four, through
  the first clause.
-/

@[expose] public section

open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Corollary 3.9, second clause.** Let `n ≥ 3`, `T ≠ 0`,
`η = peak T / r_T − 1` and `D = n(n+1)/2`. If `(D − 1)η ≤ 1/100`, then `n ∈ {5, 8, 14, 26}` and
some `C` in the Cartan orbit satisfies `‖T − √r_T C‖ ≤ 13 (D − 1) η ‖T‖`.
Takes Theorem 5.9 (`StabRule`) as a hypothesis; the first clause gives `δ(T) ≤ (D − 1)η`. -/
theorem onesided_stab_of (hs : StabRule) (hn : 3 ≤ finrank ℝ E) {T : SymmetricCubic E}
    (hT : T ≠ 0)
    (hsmall : ((finrank ℝ E : ℝ) * (finrank ℝ E + 1) / 2 - 1) *
      (peak T / reference T - 1) ≤ 1 / 100) :
    allowed (finrank ℝ E) ∧
      ∃ C ∈ orbit E, ‖T - Real.sqrt (reference T) • C‖ ≤
        13 * (((finrank ℝ E : ℝ) * (finrank ℝ E + 1) / 2 - 1) *
          (peak T / reference T - 1)) * ‖T‖ := by
  -- first clause: `δ(T) ≤ (D − 1)η`
  have hdev := deviation_le_mul_excess (by omega) hT
  obtain ⟨hall, C, hC, hle⟩ := hs E hn T hT (hdev.trans hsmall)
  refine ⟨hall, C, hC, hle.trans ?_⟩
  gcongr

end

end CubicRigidity
