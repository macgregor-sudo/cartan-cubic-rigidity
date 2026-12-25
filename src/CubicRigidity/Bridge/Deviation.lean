module

public import CubicRigidity.Bridge.Cubic
public import CubicRigidity.Bridge.Cartan
public import CubicRigidity.Core.Deviation
public import CubicRigidity.Contracts.Rigidity

/-!
# Derived quantities of a symmetric array and of its cubic

The statement file measures a symmetric array `T : Tensor n` by its averaging bound
`reference T = ‖T‖²/N`, its peak `sup_{‖x‖=1} ‖T(x,x)‖²` and its deviation
`sup_{‖x‖=1} |‖T(x,x)‖²/reference T − 1|`, and singles out the ternary Chebyshev cubics. The
proofs use the same quantities for the cubic `κ = toCubic n ⟨T, hT⟩` with coefficients `T`
(`CubicRigidity.reference`, `peak`, `deviation`, `IsTernary`). This file proves that the two
sides agree, through the dictionary `sq T x = κ(x,x)`, `cubic T x = κ(x,x,x)`, `‖T‖ = ‖κ‖` of
`CubicRigidity.Bridge.Cubic`, and states the same facts for `embed n κ`.

## Main results

* `reference_eq`, `peak_eq`, `deviation_eq`: the three derived quantities agree.
* `eq_zero_iff`: `T = 0 ↔ κ = 0`.
* `ternary_iff`: `ternary T ↔ n = 3 ∧ IsTernary κ`.
* `reference_embed`, `peak_embed`, `deviation_embed`, `embed_eq_zero_iff`, `ternary_embed_iff`:
  the same, read from a cubic.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Metric

namespace CubicRigidity.Bridge

noncomputable section

open Challenge.CartanRigidity ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {n : ℕ}

/-- The two normalizations `N n = n(n+2)/2` agree, that of the library being evaluated at the
dimension of `ℝⁿ`. -/
theorem N_eq_N_finrank (n : ℕ) :
    Challenge.CartanRigidity.N n = CubicRigidity.N (Module.finrank ℝ (E n)) := by
  rw [finrank_euclideanSpace_fin]
  rfl

/-- The averaging bound `‖T‖²/N` of a symmetric array equals that of its cubic. -/
theorem reference_eq {T : Tensor n} (hT : Sym T) :
    Challenge.CartanRigidity.reference T = CubicRigidity.reference (toCubic n ⟨T, hT⟩) := by
  rw [Challenge.CartanRigidity.reference, CubicRigidity.reference, norm_toCubic, N_eq_N_finrank]

/-- The peak `sup_{‖x‖=1} ‖T(x,x)‖²` of a symmetric array equals that of its cubic. -/
theorem peak_eq {T : Tensor n} (hT : Sym T) :
    Challenge.CartanRigidity.peak T = CubicRigidity.peak (toCubic n ⟨T, hT⟩) := by
  unfold Challenge.CartanRigidity.peak CubicRigidity.peak
  simp_rw [sq_eq_squareMap hT]

/-- The uniform relative deviation of a symmetric array equals that of its cubic. -/
theorem deviation_eq {T : Tensor n} (hT : Sym T) :
    Challenge.CartanRigidity.deviation T = CubicRigidity.deviation (toCubic n ⟨T, hT⟩) := by
  unfold Challenge.CartanRigidity.deviation CubicRigidity.deviation
  simp_rw [sq_eq_squareMap hT, reference_eq hT]

/-- A symmetric array vanishes exactly when its cubic does. -/
theorem eq_zero_iff {T : Tensor n} (hT : Sym T) : T = 0 ↔ toCubic n ⟨T, hT⟩ = 0 := by
  rw [← norm_eq_zero (a := toCubic n ⟨T, hT⟩), norm_toCubic, norm_eq_zero]

/-- A symmetric array is ternary (dimension three, and its cubic form `T(x,x,x)` a nonzero multiple of
`4⟪e,x⟫³ − 3⟪e,x⟫‖x‖²` for a unit `e`) exactly when `n = 3` and its cubic is ternary. -/
theorem ternary_iff {T : Tensor n} (hT : Sym T) :
    Challenge.CartanRigidity.ternary T ↔ n = 3 ∧ IsTernary (toCubic n ⟨T, hT⟩) := by
  unfold Challenge.CartanRigidity.ternary IsTernary
  simp_rw [cubic_eq_apply hT, cubicForm]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, e, hc, he, h⟩
    exact ⟨e, c, he, hc, h⟩
  · rintro ⟨e, c, he, hc, h⟩
    exact ⟨c, e, hc, he, h⟩

/-- The averaging bound of `embed n κ` is that of `κ`. -/
theorem reference_embed (κ : SymmetricCubic (E n)) :
    Challenge.CartanRigidity.reference (embed n κ) = CubicRigidity.reference κ := by
  rw [reference_eq (sym_embed κ), toCubic_embed]

/-- The peak of `embed n κ` is that of `κ`. -/
theorem peak_embed (κ : SymmetricCubic (E n)) :
    Challenge.CartanRigidity.peak (embed n κ) = CubicRigidity.peak κ := by
  rw [peak_eq (sym_embed κ), toCubic_embed]

/-- The deviation of `embed n κ` is that of `κ`. -/
theorem deviation_embed (κ : SymmetricCubic (E n)) :
    Challenge.CartanRigidity.deviation (embed n κ) = CubicRigidity.deviation κ := by
  rw [deviation_eq (sym_embed κ), toCubic_embed]

/-- `embed n κ` vanishes exactly when `κ` does. -/
theorem embed_eq_zero_iff (κ : SymmetricCubic (E n)) : embed n κ = 0 ↔ κ = 0 := by
  rw [eq_zero_iff (sym_embed κ), toCubic_embed]

/-- `embed n κ` is ternary exactly when `n = 3` and `κ` is ternary. -/
theorem ternary_embed_iff (κ : SymmetricCubic (E n)) :
    Challenge.CartanRigidity.ternary (embed n κ) ↔ n = 3 ∧ IsTernary κ := by
  rw [ternary_iff (sym_embed κ), toCubic_embed]

end

end CubicRigidity.Bridge
