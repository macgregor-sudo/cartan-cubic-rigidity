module

public import CubicRigidity.Core.Deviation

/-!
# Continuity of the deviation on nonzero cubics

The deviation `δ(T) = sup_{‖x‖=1} |‖T(x,x)‖²/r_T − 1|` is continuous on the nonzero cubics:
the integrand is jointly continuous in `(T, x)` away from `T = 0` (where `r_T > 0`), and a
supremum over the compact unit sphere of a jointly continuous function is continuous
(`IsCompact.continuous_sSup`). This is used for the existence of a minimizer of `δ` in the gap
theorem (paper, Theorem 5.6).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Metric Set

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The vector square `(T, x) ↦ T(x,x)` is jointly continuous in the cubic and the vector. -/
theorem continuous_squareMap_joint :
    Continuous fun p : SymmetricCubic V × V => p.1.squareMap p.2 := by
  let toCLM : (V →ₗ[ℝ] V) ≃ₗ[ℝ] V →L[ℝ] V := LinearMap.toContinuousLinearMap
  let Blin : SymmetricCubic V →ₗ[ℝ] V →L[ℝ] V →L[ℝ] V :=
    (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] V →L[ℝ] V) ≃ₗ[ℝ] V →L[ℝ] V →L[ℝ] V).toLinearMap ∘ₗ
      (LinearMap.llcomp ℝ V (V →ₗ[ℝ] V) (V →L[ℝ] V) toCLM.toLinearMap) ∘ₗ SymmetricCubic.L
  let B : SymmetricCubic V →L[ℝ] V →L[ℝ] V →L[ℝ] V := LinearMap.toContinuousLinearMap Blin
  have hB : (fun p : SymmetricCubic V × V => p.1.squareMap p.2) = fun p => B p.1 p.2 p.2 := rfl
  rw [hB]
  exact ((B.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd

/-- The deviation is continuous on the set of nonzero cubics. -/
theorem continuousOn_deviation : ContinuousOn (deviation (V := V)) {T | T ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : {T : SymmetricCubic V // T ≠ 0} → V → ℝ := fun T x =>
    |‖T.1.squareMap x‖ ^ 2 / reference T.1 - 1|
  have hres : ({T | T ≠ 0} : Set (SymmetricCubic V)).domRestrict deviation =
      fun T => sSup (f T '' sphere (0 : V) 1) := by
    funext T
    rw [sSup_image']
    rfl
  rw [hres]
  refine (isCompact_sphere (0 : V) 1).continuous_sSup ?_
  have hsq : Continuous fun p : {T : SymmetricCubic V // T ≠ 0} × V => p.1.1.squareMap p.2 :=
    continuous_squareMap_joint.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)
  have href : Continuous fun p : {T : SymmetricCubic V // T ≠ 0} × V => reference p.1.1 :=
    ((continuous_subtype_val.comp continuous_fst).norm.pow 2).div_const _
  exact ((hsq.norm.pow 2).div href fun p => (reference_pos p.1.2).ne').sub continuous_const |>.abs

end

end CubicRigidity
