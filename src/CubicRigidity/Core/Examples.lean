module

public import CubicRigidity.Core.Cartan
public import CubicRigidity.Core.Flow
public import CubicRigidity.Core.Frame
public import CubicRigidity.Core.DeviationContinuity

/-!
# Examples in the Cartan dimensions and scaling laws

These examples give constants in the four Cartan dimensions, the floor in dimension five,
membership of the real model cubic in its orbit, and the scaling laws for the deviation,
the peak, the quartic excess and `A₄`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.Peirce

/-- The four values of `N = n(n+2)/2` in the Cartan dimensions. -/
theorem N_cartan : N 5 = 35 / 2 ∧ N 8 = 40 ∧ N 14 = 112 ∧ N 26 = 364 := by
  norm_num [N]

/-- The floor in dimension five: `A* = −35/120 = −7/24`. -/
theorem floorA_five : floorA 5 = -7 / 24 := by
  norm_num [floorA, N]

/-- The square of the equilibrium scale in dimension twenty-six: `k² = 1/18`. -/
theorem kSq_twentySix : kSq 26 = 1 / 18 := by
  norm_num [kSq]

theorem allowed_twentySix : allowed 26 := Or.inr (Or.inr (Or.inr rfl))

theorem not_allowed_three : ¬ allowed 3 := by
  unfold allowed; omega

/-- The real model cubic lies in its own orbit (pullback by the identity). -/
theorem realCartanCubic_mem_orbit : realCartanCubic ∈ orbit RealTracelessSymmetric3 := by
  refine Or.inl ⟨LinearIsometryEquiv.refl ℝ _, ?_⟩
  apply SymmetricCubic.ext
  intro x y z
  simp

/-- There is no Cartan cubic in dimension three. -/
theorem orbit_empty_of_finrank_three {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (h : Module.finrank ℝ V = 3) : orbit V = ∅ := by
  by_contra hne
  have := orbit_nonempty_iff.mp (Set.nonempty_iff_ne_empty.mpr hne)
  rw [h] at this
  exact not_allowed_three this

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

example (T : SymmetricCubic V) : deviation ((-3 : ℝ) • T) = deviation T :=
  deviation_smul (by norm_num) T

example (T : SymmetricCubic V) : peak ((2 : ℝ) • T) = 4 * peak T := by
  rw [peak_smul]; norm_num

example (κ : SymmetricCubic V) : X ((5 : ℝ) • κ) = X κ := X_smul (by norm_num) κ

example (κ : SymmetricCubic V) : A4 ((2 : ℝ) • κ) = 16 * A4 κ := by
  rw [A4_smul]; norm_num

example : (0 : SymmetricCubic V) ∈ cone V := zero_mem_cone

end

end CubicRigidity
