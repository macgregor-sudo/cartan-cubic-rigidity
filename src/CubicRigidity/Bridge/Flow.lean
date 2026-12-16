module

public import CubicRigidity.Bridge.Cubic
public import CubicRigidity.Bridge.Cartan
public import CubicRigidity.Bridge.Deviation
public import CubicRigidity.Core.Flow

/-!
# The flow quantities of a symmetric array and of its cubic

The statement file measures a symmetric array `T : Tensor n` along the one-loop flow by its
potential `A T`, the floor `floorA n`, the equilibrium scale `scale n`, the shape
`shape T = √N · T/‖T‖` and the quartic excess `X T` of the shape. The proofs use the same
quantities for the cubic `κ = toCubic n ⟨T, hT⟩` (`ThirteenPlanes.aFunction`,
`CubicRigidity.floorA`, `√(kSq n)`, `CubicRigidity.shape`, `CubicRigidity.X`). This file proves
that the two sides agree, through the dictionary of `CubicRigidity.Bridge.Cubic`.

## Main results

* `floorA_eq_floorA_finrank`, `scale_eq_sqrt_kSq`: the floor and the scale agree.
* `shape_eq_embed`, `sym_shape`, `toCubic_shape`: the shape of an array is the coefficient array of
  the shape of its cubic.
* `X_eq`: the quartic excess of an array is that of its cubic.
* `shape_embed`, `X_embed`: the same, read from a cubic.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Metric

namespace CubicRigidity.Bridge

noncomputable section

open Challenge.CartanRigidity ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {n : ℕ}

/-- The floor `−N/(4(n+10))` of the statement file is that of the proofs at the dimension of
`ℝⁿ`. -/
theorem floorA_eq_floorA_finrank (n : ℕ) :
    Challenge.CartanRigidity.floorA n = CubicRigidity.floorA (Module.finrank ℝ (E n)) := by
  rw [finrank_euclideanSpace_fin]
  rfl

/-- The equilibrium scale `√(2/(n+10))` of the statement file is `√(k²)` at the dimension of
`ℝⁿ`. -/
theorem scale_eq_sqrt_kSq (n : ℕ) :
    Challenge.CartanRigidity.scale n = Real.sqrt (kSq (Module.finrank ℝ (E n))) := by
  rw [finrank_euclideanSpace_fin]
  rfl

/-- The shape `√N · T/‖T‖` of a symmetric array is the coefficient array of the shape of its
cubic. -/
theorem shape_eq_embed {T : Tensor n} (hT : Sym T) :
    Challenge.CartanRigidity.shape T = embed n (CubicRigidity.shape (toCubic n ⟨T, hT⟩)) := by
  rw [CubicRigidity.shape, embed_smul, embed_toCubic, norm_toCubic, ← N_eq_N_finrank]
  rfl

/-- The shape of a symmetric array is symmetric. -/
theorem sym_shape {T : Tensor n} (hT : Sym T) : Sym (Challenge.CartanRigidity.shape T) := by
  rw [shape_eq_embed hT]
  exact sym_embed _

/-- `toCubic` of the shape is the shape of `toCubic`. -/
theorem toCubic_shape {T : Tensor n} (hT : Sym T) :
    toCubic n ⟨Challenge.CartanRigidity.shape T, sym_shape hT⟩ =
      CubicRigidity.shape (toCubic n ⟨T, hT⟩) := by
  apply embed_injective
  rw [embed_toCubic, shape_eq_embed hT]

/-- The quartic excess `X` of a symmetric array is that of its cubic. -/
theorem X_eq {T : Tensor n} (hT : Sym T) :
    Challenge.CartanRigidity.X T = CubicRigidity.X (toCubic n ⟨T, hT⟩) := by
  rw [Challenge.CartanRigidity.X, CubicRigidity.X, A4_eq (sym_shape hT), toCubic_shape hT,
    CubicRigidity.A4, N_eq_N_finrank, finrank_euclideanSpace_fin]

/-- The shape of `embed n κ` is the coefficient array of the shape of `κ`. -/
theorem shape_embed (κ : SymmetricCubic (E n)) :
    Challenge.CartanRigidity.shape (embed n κ) = embed n (CubicRigidity.shape κ) := by
  rw [shape_eq_embed (sym_embed κ), toCubic_embed]

/-- The quartic excess of `embed n κ` is that of `κ`. -/
theorem X_embed (κ : SymmetricCubic (E n)) :
    Challenge.CartanRigidity.X (embed n κ) = CubicRigidity.X κ := by
  rw [X_eq (sym_embed κ), toCubic_embed]

end

end CubicRigidity.Bridge
