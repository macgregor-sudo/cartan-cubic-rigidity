module

public import CubicRigidity.Flow.Shape.Equations

/-!
# The rescaled time `τ` and the equations in `τ` (paper, Lemma 6.9)

Along a solution `u` from `κ₀ ≠ 0` the paper introduces the time `τ` with `dτ/ds = ρ²`,
`τ(0) = 0`. Here `flowTime u s = ∫₀ˢ ρ²(max t 0) dt`, where `ρ²` is extended to negative times by
its initial value so that `flowTime u` is differentiable on all of `ℝ`.

## Main results

* `Solves.hasDerivWithinAt_flowTime`: `dτ/ds = ρ²(s)` on `[0, ∞)`, and `flowTime_zero`.
* `Solves.strictMono_flowTime`, `Solves.flowTime_image_Ici`, `Solves.tendsto_flowTime_atTop`:
  `τ` is strictly increasing and maps `[0, ∞)` onto `[0, ∞)`; both times run to infinity.
* `Solves.mul_le_flowTime`: `τ(s) ≥ m s` with `m = strengthLower κ₀ > 0`.
* `flowTimeInv u`, the inverse time `s(τ)`, with `Solves.hasDerivWithinAt_flowTimeInv`.
* `Solves.hasDerivWithinAt_shape_tau`, `Solves.hasDerivWithinAt_X_tau`,
  `Solves.hasDerivWithinAt_strengthSq_tau`: (6.6) in the time `τ`,
  `κ̂' = −(3/4)∇_S X`, `X' = −(3/4)‖∇_S X‖²`, `(ρ²)' = 1 − (k⁻² + 6X/N)ρ²`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Set Filter

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The rescaled time `τ(s) = ∫₀ˢ ρ²(t) dt` along `u` (paper, Lemma 6.9: `dτ/ds = ρ²`,
`τ(0) = 0`), with `ρ²` held at its initial value for negative times. -/
def flowTime (u : ℝ → SymmetricCubic V) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, strengthSq (u (max t 0))

/-- The inverse time `s(τ)` of `flowTime u`. -/
def flowTimeInv (u : ℝ → SymmetricCubic V) : ℝ → ℝ := Function.invFun (flowTime u)

/-- The explicit lower bound `min(ρ₀², 1/(k⁻² + 6X(κ₀)/N))` for `ρ²` along the flow. -/
def strengthLower (κ₀ : SymmetricCubic V) : ℝ :=
  min (strengthSq κ₀) ((kSq (Module.finrank ℝ V))⁻¹ + 6 * X κ₀ / N (Module.finrank ℝ V))⁻¹

theorem strengthLower_pos {κ₀ : SymmetricCubic V} (hκ₀ : κ₀ ≠ 0) : 0 < strengthLower κ₀ := by
  have := strengthSq_pos hκ₀
  have := X_nonneg hκ₀
  have := kSq_pos (Module.finrank ℝ V)
  have := N_pos_of_ne_zero hκ₀
  unfold strengthLower
  positivity

theorem flowTime_zero (u : ℝ → SymmetricCubic V) : flowTime u 0 = 0 :=
  intervalIntegral.integral_same

namespace Solves

variable {κ₀ : SymmetricCubic V} {u : ℝ → SymmetricCubic V}

/-- `t ↦ ρ²(max t 0)` is continuous. -/
theorem continuous_strengthSq_max (hu : Solves κ₀ u) :
    Continuous fun t => strengthSq (u (max t 0)) := by
  have hc : Continuous fun t => u (max t 0) :=
    hu.continuousOn.comp_continuous (continuous_id.max continuous_const)
      (fun t => mem_Ici.mpr (le_max_right t 0))
  unfold strengthSq
  exact (hc.norm.pow 2).div_const _

theorem strengthLower_le (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) (t : ℝ) :
    strengthLower κ₀ ≤ strengthSq (u (max t 0)) :=
  hu.le_strengthSq hκ₀ (le_max_right t 0)

theorem hasDerivAt_flowTime (hu : Solves κ₀ u) (s : ℝ) :
    HasDerivAt (flowTime u) (strengthSq (u (max s 0))) s :=
  (hu.continuous_strengthSq_max.integral_hasStrictDerivAt 0 s).hasDerivAt

/-- **`dτ/ds = ρ²`** on `[0, ∞)` (paper, Lemma 6.9). -/
theorem hasDerivWithinAt_flowTime (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (flowTime u) (strengthSq (u s)) (Ici 0) s := by
  have := (hu.hasDerivAt_flowTime s).hasDerivWithinAt (s := Ici 0)
  rwa [max_eq_left hs] at this

theorem continuous_flowTime (hu : Solves κ₀ u) : Continuous (flowTime u) :=
  continuous_iff_continuousAt.mpr fun s => (hu.hasDerivAt_flowTime s).continuousAt

/-- `τ` is strictly increasing. -/
theorem strictMono_flowTime (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) : StrictMono (flowTime u) :=
  strictMono_of_deriv_pos fun s => by
    rw [(hu.hasDerivAt_flowTime s).deriv]
    exact (strengthLower_pos hκ₀).trans_le (hu.strengthLower_le hκ₀ s)

/-- `τ(s) ≥ m s` for `s ≥ 0`, with `m = strengthLower κ₀ > 0`. -/
theorem mul_le_flowTime (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    strengthLower κ₀ * s ≤ flowTime u s := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs
    intervalIntegrable_const (hu.continuous_strengthSq_max.intervalIntegrable 0 s)
    (fun t _ => hu.strengthLower_le hκ₀ t)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [flowTime]; linarith

/-- `τ(s) ≤ m s` for `s ≤ 0`. -/
theorem flowTime_le_mul (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : s ≤ 0) :
    flowTime u s ≤ strengthLower κ₀ * s := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs
    intervalIntegrable_const (hu.continuous_strengthSq_max.intervalIntegrable s 0)
    (fun t _ => hu.strengthLower_le hκ₀ t)
  rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at h
  rw [flowTime, intervalIntegral.integral_symm]; linarith

theorem flowTime_nonneg (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ flowTime u s :=
  (mul_nonneg (strengthLower_pos hκ₀).le hs).trans (hu.mul_le_flowTime hκ₀ hs)

/-- **Both times run to infinity**: `τ(s) → ∞` as `s → ∞` (paper, Lemma 6.9). -/
theorem tendsto_flowTime_atTop (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) :
    Tendsto (flowTime u) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (strengthLower_pos hκ₀))
  filter_upwards [eventually_ge_atTop 0] with s hs using hu.mul_le_flowTime hκ₀ hs

theorem tendsto_flowTime_atBot (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) :
    Tendsto (flowTime u) atBot atBot := by
  refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot (strengthLower_pos hκ₀))
  filter_upwards [eventually_le_atBot 0] with s hs using hu.flowTime_le_mul hκ₀ hs

theorem surjective_flowTime (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) :
    Function.Surjective (flowTime u) :=
  hu.continuous_flowTime.surjective (hu.tendsto_flowTime_atTop hκ₀) (hu.tendsto_flowTime_atBot hκ₀)

/-- **`τ` maps `[0, ∞)` onto `[0, ∞)`** (paper, Lemma 6.9). -/
theorem flowTime_image_Ici (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) :
    flowTime u '' Ici 0 = Ici 0 := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact hu.flowTime_nonneg hκ₀ hs
  · intro hy
    obtain ⟨s, rfl⟩ := hu.surjective_flowTime hκ₀ y
    refine ⟨s, ?_, rfl⟩
    rw [mem_Ici, ← (hu.strictMono_flowTime hκ₀).le_iff_le, flowTime_zero]
    exact hy

theorem flowTime_flowTimeInv (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) (y : ℝ) :
    flowTime u (flowTimeInv u y) = y :=
  Function.invFun_eq (hu.surjective_flowTime hκ₀ y)

theorem flowTimeInv_flowTime (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) (s : ℝ) :
    flowTimeInv u (flowTime u s) = s :=
  Function.leftInverse_invFun (hu.strictMono_flowTime hκ₀).injective s

theorem flowTimeInv_zero (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) : flowTimeInv u 0 = 0 := by
  simpa [flowTime_zero] using hu.flowTimeInv_flowTime hκ₀ 0

theorem monotone_flowTimeInv (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) : Monotone (flowTimeInv u) := by
  intro x y hxy
  rw [← (hu.strictMono_flowTime hκ₀).le_iff_le, hu.flowTime_flowTimeInv hκ₀,
    hu.flowTime_flowTimeInv hκ₀]
  exact hxy

theorem flowTimeInv_nonneg (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ flowTimeInv u y := by
  have := hu.monotone_flowTimeInv hκ₀ hy
  rwa [hu.flowTimeInv_zero hκ₀] at this

theorem continuous_flowTimeInv (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) :
    Continuous (flowTimeInv u) :=
  (hu.monotone_flowTimeInv hκ₀).continuous_of_surjective
    fun s => ⟨flowTime u s, hu.flowTimeInv_flowTime hκ₀ s⟩

/-- `ds/dτ = 1/ρ²`. -/
theorem hasDerivWithinAt_flowTimeInv (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt (flowTimeInv u) (strengthSq (u (flowTimeInv u y)))⁻¹ (Ici 0) y := by
  have hpos := (strengthLower_pos hκ₀).trans_le (hu.strengthLower_le hκ₀ (flowTimeInv u y))
  have h := HasDerivAt.of_local_left_inverse (hu.continuous_flowTimeInv hκ₀).continuousAt
    (hu.hasDerivAt_flowTime (flowTimeInv u y)) hpos.ne'
    (Eventually.of_forall (hu.flowTime_flowTimeInv hκ₀))
  rw [max_eq_left (hu.flowTimeInv_nonneg hκ₀ hy)] at h
  exact h.hasDerivWithinAt

theorem mapsTo_flowTimeInv (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) :
    MapsTo (flowTimeInv u) (Ici 0) (Ici 0) :=
  fun _ hy => hu.flowTimeInv_nonneg hκ₀ hy

/-- **The shape equation in `τ`** (paper, equation (6.6)): `κ̂' = −(3/4)∇_S X(κ̂)`. -/
theorem hasDerivWithinAt_shape_tau (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt (fun y => shape (u (flowTimeInv u y)))
      (-(3 / 4 : ℝ) • sphereGradX (shape (u (flowTimeInv u y)))) (Ici 0) y := by
  have hσ := hu.flowTimeInv_nonneg hκ₀ hy
  have hρ := (strengthSq_pos (hu.ne_zero hκ₀ hσ)).ne'
  have h : HasDerivWithinAt (fun y => shape (u (flowTimeInv u y))) _ (Ici 0) y :=
    (hu.hasDerivWithinAt_shape hκ₀ hσ).scomp y (hu.hasDerivWithinAt_flowTimeInv hκ₀ hy)
      (hu.mapsTo_flowTimeInv hκ₀)
  refine h.congr_deriv ?_
  rw [smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- **The excess equation in `τ`** (paper, equation (6.6)): `X' = −(3/4)‖∇_S X(κ̂)‖²`. -/
theorem hasDerivWithinAt_X_tau (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt (fun y => X (u (flowTimeInv u y)))
      (-(3 / 4) * ‖sphereGradX (shape (u (flowTimeInv u y)))‖ ^ 2) (Ici 0) y := by
  have hσ := hu.flowTimeInv_nonneg hκ₀ hy
  have hρ := (strengthSq_pos (hu.ne_zero hκ₀ hσ)).ne'
  have h : HasDerivWithinAt (fun y => X (u (flowTimeInv u y))) _ (Ici 0) y :=
    (hu.hasDerivWithinAt_X hκ₀ hσ).scomp y (hu.hasDerivWithinAt_flowTimeInv hκ₀ hy)
      (hu.mapsTo_flowTimeInv hκ₀)
  refine h.congr_deriv ?_
  rw [smul_eq_mul]
  field_simp

/-- **The radial equation in `τ`** (paper, equation (6.6)): `(ρ²)' = 1 − (k⁻² + 6X/N)ρ²`. -/
theorem hasDerivWithinAt_strengthSq_tau (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {y : ℝ}
    (hy : 0 ≤ y) :
    HasDerivWithinAt (fun y => strengthSq (u (flowTimeInv u y)))
      (1 - ((kSq (Module.finrank ℝ V))⁻¹ + 6 * X (u (flowTimeInv u y)) /
        N (Module.finrank ℝ V)) * strengthSq (u (flowTimeInv u y))) (Ici 0) y := by
  have hσ := hu.flowTimeInv_nonneg hκ₀ hy
  have hρ := (strengthSq_pos (hu.ne_zero hκ₀ hσ)).ne'
  have h : HasDerivWithinAt (fun y => strengthSq (u (flowTimeInv u y))) _ (Ici 0) y :=
    (hu.hasDerivWithinAt_strengthSq hκ₀ hσ).scomp y (hu.hasDerivWithinAt_flowTimeInv hκ₀ hy)
      (hu.mapsTo_flowTimeInv hκ₀)
  refine h.congr_deriv ?_
  rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]

end Solves

end

end CubicRigidity
