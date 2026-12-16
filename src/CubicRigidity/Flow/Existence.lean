module

public import CubicRigidity.Flow.GlobalODE
public import CubicRigidity.Flow.Squares

/-!
# Global forward existence and uniqueness for the one-loop flow

The one-loop flow `κ̇ = rescaledField κ = −∇A(κ)` on the space `SymmetricCubic V` of symmetric
cubics (with the Frobenius metric of cartan-cubic-planes) is solved forward in time on `[0, ∞)`.
This file specializes the abstract layer `CubicRigidity.ODE` to this field.

## Main results

* `solves_iff_odeSolves`: `CubicRigidity.Solves` is the abstract notion `ODE.Solves` for the
  field `rescaledField`.
* `inner_rescaledField_self_nonpos`: the radial trap `⟪rescaledField κ, κ⟫ ≤ 0` outside the ball of
  radius `trapRadius V = √(N k²)`, from the radial identity of Lemma 6.3.
* `exists_solves`, `Solves.eqOn`, `existsUnique_solves`: every initial coupling has a forward
  solution on `[0, ∞)`, and any two agree there.
* `Solves.norm_le`: every solution is bounded, `‖u s‖ ≤ max ‖κ₀‖ √(N k²)`.
* `Solves.ne_zero`: a solution from `κ₀ ≠ 0` never vanishes.
* `Solves.hasDerivWithinAt_aFunction`, `Solves.antitoneOn_aFunction`: the potential decreases
  along the flow, with derivative `−‖rescaledField (u s)‖²`.

## References

* Paper, Lemma 6.9 (the trajectory exists for all `s ≥ 0`). Picard–Lindelöf and Grönwall are
  used through `CubicRigidity.Flow.GlobalODE`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The one-loop field is `C¹` (it is polynomial in the coefficients). -/
theorem rescaledField_contDiff_one : ContDiff ℝ 1 (rescaledField (V := V)) :=
  PencilFlow.HessianBridge.rescaledField_contDiff 1

/-- The one-loop field is locally Lipschitz. -/
theorem rescaledField_locallyLipschitz : LocallyLipschitz (rescaledField (V := V)) :=
  rescaledField_contDiff_one.locallyLipschitz

/-- The one-loop field vanishes at the zero coupling. -/
theorem rescaledField_zero : rescaledField (0 : SymmetricCubic V) = 0 := by
  -- `∇A₄(0) = 0`: along `t ↦ t • w` the quartic `A₄` is `t⁴ A₄(w)`, with derivative `0` at `0`.
  have hzero : gradA4 (0 : SymmetricCubic V) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    set w := gradA4 (0 : SymmetricCubic V)
    have hl : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have h1 := (hasFDerivAt_A4 ((0 : ℝ) • w)).comp_hasDerivAt (0 : ℝ) hl
    have h2 : HasDerivAt (fun t : ℝ => A4 (t • w)) 0 0 := by
      have : (fun t : ℝ => A4 (t • w)) = fun t => A4 w * t ^ 4 := by
        funext t; rw [A4_smul]; ring
      rw [this]
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 4).const_mul (A4 w)
    have := h1.unique h2
    simpa [InnerProductSpace.toDual_apply_apply, w] using this
  have : rescaledField (0 : SymmetricCubic V) = (1 / 2 : ℝ) • 0 - gradA4 0 := by
    rw [gradA4]; abel
  rw [this, hzero, smul_zero, sub_zero]

/-- `CubicRigidity.Solves` is the abstract forward-solution notion for the one-loop field. -/
theorem solves_iff_odeSolves (κ₀ : SymmetricCubic V) (u : ℝ → SymmetricCubic V) :
    Solves κ₀ u ↔ ODE.Solves rescaledField κ₀ u := Iff.rfl

/-- The trap radius `√(N k²) = √(n(n+2)/(n+10))`: outside this ball the flow points inward. -/
def trapRadius (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : ℝ :=
  Real.sqrt (N (Module.finrank ℝ V) * kSq (Module.finrank ℝ V))

theorem trapRadius_nonneg : 0 ≤ trapRadius V := Real.sqrt_nonneg _

/-- **The radial trap.** Outside the ball of radius `√(N k²)` the field points inward:
`⟪rescaledField κ, κ⟫ ≤ 0`. From the radial identity of Lemma 6.3,
`⟪rescaledField κ, κ⟫ ≤ ½‖κ‖²(1 − ‖κ‖²/(N k²))`. -/
theorem inner_rescaledField_self_nonpos {κ : SymmetricCubic V} (hκ : trapRadius V ≤ ‖κ‖) :
    ⟪rescaledField κ, κ⟫ ≤ 0 := by
  by_cases h0 : κ = 0
  · rw [h0, inner_zero_right]
  have hn : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast finrank_pos_of_ne_zero h0
  have h := inner_rescaledField_self_le κ
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  have hR2 : trapRadius V ^ 2 = n * (n + 2) / (n + 10) := by
    rw [trapRadius, Real.sq_sqrt (mul_nonneg (N_nonneg _) (kSq_pos _).le), N, kSq]
    field_simp
    ring
  have hsq : n * (n + 2) / (n + 10) ≤ ‖κ‖ ^ 2 := by
    rw [← hR2]; exact pow_le_pow_left₀ trapRadius_nonneg hκ 2
  have hpos : 0 < n * (n + 2) := by positivity
  have key : 1 / 2 * ‖κ‖ ^ 2 - (n + 10) / (2 * n * (n + 2)) * ‖κ‖ ^ 4 =
      ‖κ‖ ^ 2 * ((n + 10) / (2 * n * (n + 2))) * (n * (n + 2) / (n + 10) - ‖κ‖ ^ 2) := by
    field_simp
  have hc : 0 ≤ ‖κ‖ ^ 2 * ((n + 10) / (2 * n * (n + 2))) := by positivity
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hsq)]

/-- **Global forward existence** (paper, Lemma 6.9): from every coupling the one-loop flow has a
solution on `[0, ∞)`. -/
theorem exists_solves (κ₀ : SymmetricCubic V) : ∃ u : ℝ → SymmetricCubic V, Solves κ₀ u :=
  ODE.exists_solves_of_trap rescaledField_contDiff_one trapRadius_nonneg
    (fun _ hx => inner_rescaledField_self_nonpos hx) κ₀

namespace Solves

variable {κ₀ : SymmetricCubic V} {u v : ℝ → SymmetricCubic V}

/-- **Uniqueness**: two forward solutions from the same coupling agree on `[0, ∞)`. -/
theorem eqOn (hu : Solves κ₀ u) (hv : Solves κ₀ v) : EqOn u v (Ici 0) :=
  ODE.Solves.eqOn rescaledField_locallyLipschitz hu hv

/-- The initial value of a solution. -/
theorem apply_zero (hu : Solves κ₀ u) : u 0 = κ₀ := hu.1

/-- The derivative law of a solution, within `[0, ∞)`. -/
theorem hasDerivWithinAt (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt u (rescaledField (u s)) (Ici 0) s := hu.2 s hs

/-- A solution is continuous on `[0, ∞)`. -/
theorem continuousOn (hu : Solves κ₀ u) : ContinuousOn u (Ici 0) :=
  ODE.Solves.continuousOn hu

/-- **Boundedness**: `‖u s‖ ≤ max ‖κ₀‖ √(N k²)` for all `s ≥ 0`. -/
theorem norm_le (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) : ‖u s‖ ≤ max ‖κ₀‖ (trapRadius V) :=
  ODE.Solves.norm_le_of_trap trapRadius_nonneg
    (fun _ hx => inner_rescaledField_self_nonpos hx) hu hs

/-- **Nonvanishing**: a solution from a nonzero coupling is nonzero at every time `s ≥ 0`. -/
theorem ne_zero (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) : u s ≠ 0 :=
  ODE.Solves.ne_zero rescaledField_locallyLipschitz rescaledField_zero hκ₀ hu hs

/-- The potential `A` decreases along the flow: `d/ds A(u s) = −‖rescaledField (u s)‖²`, since
`rescaledField = −∇A`. -/
theorem hasDerivWithinAt_aFunction (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => aFunction (u t)) (-‖rescaledField (u s)‖ ^ 2) (Ici 0) s := by
  have h := (PencilFlow.HessianBridge.aFunction_hasFDerivAt (u s)).comp_hasDerivWithinAt s
    (hu.hasDerivWithinAt hs)
  convert h using 1
  · rfl
  · rw [InnerProductSpace.toDual_apply_apply, inner_neg_left, real_inner_self_eq_norm_sq]

/-- `s ↦ A(u s)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_aFunction (hu : Solves κ₀ u) :
    AntitoneOn (fun t => aFunction (u t)) (Ici 0) :=
  ODE.antitoneOn_Ici_of_hasDerivWithinAt_nonpos (fun _ hs => hu.hasDerivWithinAt_aFunction hs)
    (fun _ _ => neg_nonpos.mpr (sq_nonneg _))

end Solves

/-- Existence and uniqueness together: there is a solution from `κ₀`, and every solution from
`κ₀` agrees with it on `[0, ∞)`. -/
theorem existsUnique_solves (κ₀ : SymmetricCubic V) :
    ∃ u : ℝ → SymmetricCubic V, Solves κ₀ u ∧ ∀ v, Solves κ₀ v → EqOn v u (Ici 0) := by
  obtain ⟨u, hu⟩ := exists_solves κ₀
  exact ⟨u, hu, fun v hv => hv.eqOn hu⟩

end

end CubicRigidity
