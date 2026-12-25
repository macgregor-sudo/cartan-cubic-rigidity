module

public import CubicRigidity.Flow.Basin.Length
public import CubicRigidity.Flow.Shape
public import CubicRigidity.Flow.Lojasiewicz
public import ThirteenPlanes.Basins.Calculus

/-!
# The basin of the Cartan orbit (paper, Theorem 6.10)

Let `κ` be a nonzero solution of the one-loop flow with `X(κ₀) ≤ b₀² = 1/196`, and write
`κ = ρ κ̂` as in Lemma 6.9. Then `n ∈ {5, 8, 14, 26}`, the shape stays in the sublevel,
`X(τ) ≤ X(0) e^{−27τ/4}`, `∫_τ^∞ ‖κ̂'‖ ≤ (2/3)√X(τ)`, the shape converges to a single point
`C` of the Cartan orbit, `ρ² → k²`, and `κ → kC`.

The local gradient inequality Lemma 6.8 (with the coarse bound Lemma 6.6 and the dimension
gap behind it) enters as the single hypothesis `GradientRule V`: on the sphere `‖T‖² = N`,
`√X(T) ≤ 1/14` gives `n ∈ {5, 8, 14, 26}`, `dist(T, 𝒪) ≤ √X(T)/2` and `‖∇_S X(T)‖ ≥ 3√X(T)`.

## Route

* Decay: along the flow `d/ds X = −(3/4)ρ²‖∇_S X‖² ≤ −(27/4)ρ² X`, so `X e^{27τ/4}` is
  nonincreasing (`Solves.X_le_mul_exp_flowTime`).
* Length: the shape curve is a `DescentCurve` both in the time `s` and in the time `τ`, and the
  file `CubicRigidity.Flow.Basin.Length` gives the two-time estimate, the speed integral and the
  variation bound, including the case where `X` reaches zero and the shape stops. The printed
  proof bounds `−(√X)'` below by Lemma 6.8 and integrates; the formal proof integrates the same
  inequality `‖κ̂'‖ ≤ (−(2/3)√X)'`.
* Convergence: finite variation gives a limit `C` (`BoundedVariationOn.exists_tendsto_atTop`);
  `dist(κ̂, 𝒪) ≤ √X/2 → 0` and closedness of the orbit put `C` in `𝒪`. The reciprocal `1/ρ²`
  solves `(1/ρ²)˙ = −1/ρ² + (k⁻² + 6X/N)` with forcing tending to `k⁻²`, so `ρ² → k²`.

## Main results

* `GradientRule`: the hypothesis (Lemma 6.8 on the sublevel `√X ≤ 1/14`).
* `Solves.basin`: Theorem 6.10.
* `Solves.basin_endpoint`: the conclusions used by the last block of the compared theorem B.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Set Filter Metric MeasureTheory

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The local gradient inequality on the sublevel `√X ≤ 1/14` of the sphere `‖T‖² = N`
(paper, Lemma 6.8 with Lemma 6.6): the dimension is a Cartan dimension, the distance to
the Cartan orbit is at most `√X/2`, and the sphere gradient has norm at least `3√X`. -/
def GradientRule (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Prop :=
  ∀ T : SymmetricCubic V, ‖T‖ ^ 2 = N (Module.finrank ℝ V) → Real.sqrt (X T) ≤ 1 / 14 →
    allowed (Module.finrank ℝ V) ∧ Metric.infDist T (orbit V) ≤ Real.sqrt (X T) / 2 ∧
      3 * Real.sqrt (X T) ≤ ‖sphereGradX T‖

/-- The sphere gradient `∇_S X` is continuous away from zero. -/
theorem continuousOn_sphereGradX : ContinuousOn (sphereGradX (V := V)) {T | T ≠ 0} := by
  have hg : Continuous (gradA4 (V := V)) := by
    have : (gradA4 (V := V)) = fun κ => (1 / 2 : ℝ) • κ - rescaledField κ := rfl
    rw [this]
    exact (continuous_id.const_smul (1 / 2 : ℝ)).sub
      (rescaledField_contDiff_one (V := V)).continuous
  intro T hT
  have hT' : ‖T‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT)
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun S : SymmetricCubic V => ⟪gradA4 S, S⟫ / ‖S‖ ^ 2) T :=
    (hg.continuousAt.inner continuousAt_id).div (continuousAt_id.norm.pow 2) hT'
  have h2 : ContinuousAt (fun S : SymmetricCubic V =>
      gradA4 S - (⟪gradA4 S, S⟫ / ‖S‖ ^ 2) • S) T :=
    hg.continuousAt.sub (h1.smul continuousAt_id)
  exact h2.const_smul (4 / 3 : ℝ)

/-- The shape map `κ ↦ κ̂` is continuous away from zero. -/
theorem continuousOn_shape : ContinuousOn (shape (V := V)) {T | T ≠ 0} := by
  intro T hT
  refine ContinuousAt.continuousWithinAt ?_
  unfold shape
  exact (continuousAt_const.div continuousAt_id.norm (norm_ne_zero_iff.mpr hT)).smul
    continuousAt_id

/-- A shape is nonzero. -/
theorem shape_ne_zero {κ : SymmetricCubic V} (hκ : κ ≠ 0) : shape κ ≠ 0 := by
  intro h
  have h1 := norm_shape_sq hκ
  rw [h, norm_zero] at h1
  exact (N_pos_of_ne_zero hκ).ne' (by rw [← h1]; ring)

namespace Solves

variable {κ₀ : SymmetricCubic V} {u : ℝ → SymmetricCubic V}

/-- On the sublevel `X(κ₀) ≤ 1/196`, `√X(u s) ≤ 1/14` for all `s ≥ 0` (the sublevel is kept). -/
theorem sqrt_X_le (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) (hX : X κ₀ ≤ 1 / 196) {s : ℝ}
    (hs : 0 ≤ s) : Real.sqrt (X (u s)) ≤ 1 / 14 := by
  refine (Real.sqrt_le_sqrt ((hu.X_le hκ₀ hs).trans hX)).trans_eq ?_
  rw [show (1 / 196 : ℝ) = (1 / 14) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The local gradient inequality (`GradientRule`) applies at every shape along the trajectory. -/
theorem gradientRule_shape (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) {s : ℝ} (hs : 0 ≤ s) :
    allowed (Module.finrank ℝ V) ∧
      Metric.infDist (shape (u s)) (orbit V) ≤ Real.sqrt (X (shape (u s))) / 2 ∧
      3 * Real.sqrt (X (shape (u s))) ≤ ‖sphereGradX (shape (u s))‖ := by
  have hne := hu.ne_zero hκ₀ hs
  refine hG _ (norm_shape_sq hne) ?_
  rw [X_shape hne]
  exact hu.sqrt_X_le hκ₀ hX hs

/-- The speed bound `3√X ‖c • (−(3/4)g)‖ ≤ (3/4) c ‖g‖²` from `3√X ≤ ‖g‖` and `c ≥ 0`. -/
theorem speed_le_of_gradient {g : SymmetricCubic V} {c x : ℝ} (hc : 0 ≤ c)
    (hg : 3 * Real.sqrt x ≤ ‖g‖) :
    3 * Real.sqrt x * ‖c • (-(3 / 4 : ℝ) • g)‖ ≤ -(-(3 / 4) * c * ‖g‖ ^ 2) := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc]
  have h34 : ‖(-(3 / 4 : ℝ))‖ = 3 / 4 := by norm_num
  rw [h34]
  nlinarith [mul_nonneg (mul_nonneg hc (norm_nonneg g)) (sub_nonneg.mpr hg),
    Real.sqrt_nonneg x]

/-- The shape curve in the time `s` is a descent curve for the excess `X`. -/
theorem descentCurve_shape (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) :
    DescentCurve (fun t => shape (u t))
      (fun t => strengthSq (u t) • (-(3 / 4 : ℝ) • sphereGradX (shape (u t))))
      (fun t => X (shape (u t)))
      (fun t => -(3 / 4) * strengthSq (u t) * ‖sphereGradX (shape (u t))‖ ^ 2) := by
  have hS := hu.shapeTrajectory hκ₀
  have hne : MapsTo u (Ici 0) {T | T ≠ 0} := fun s hs => hu.ne_zero hκ₀ hs
  have hY : ContinuousOn (fun t => shape (u t)) (Ici 0) :=
    continuousOn_shape.comp hu.continuousOn hne
  have hYne : MapsTo (fun t => shape (u t)) (Ici 0) {T | T ≠ 0} :=
    fun s hs => shape_ne_zero (hu.ne_zero hκ₀ hs)
  refine ⟨hS.hasDerivWithinAt_shape, hS.hasDerivWithinAt_X_shape, ?_, hS.X_shape_nonneg,
    fun s hs => ?_, fun s hs h0 => ?_⟩
  · have hρ : ContinuousOn (fun t => strengthSq (u t)) (Ici 0) := by
      unfold strengthSq
      exact (hu.continuousOn.norm.pow 2).div_const _
    have hgY : ContinuousOn (fun t => sphereGradX (shape (u t))) (Ici 0) :=
      continuousOn_sphereGradX.comp hY hYne
    exact hρ.fun_smul (hgY.fun_const_smul _)
  · exact speed_le_of_gradient (strengthSq_pos (hu.ne_zero hκ₀ hs)).le
      (hu.gradientRule_shape hG hκ₀ hX hs).2.2
  · have hρ := (strengthSq_pos (hu.ne_zero hκ₀ hs)).ne'
    have : ‖sphereGradX (shape (u s))‖ ^ 2 = 0 := by
      have h0' : -(3 / 4) * strengthSq (u s) * ‖sphereGradX (shape (u s))‖ ^ 2 = 0 := h0
      rcases mul_eq_zero.mp h0' with h | h
      · exact absurd h (mul_ne_zero (by norm_num) hρ)
      · exact h
    have hg : sphereGradX (shape (u s)) = 0 :=
      norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    simp [hg]

/-- The shape curve in the time `τ` is a descent curve for the excess `X`. -/
theorem descentCurve_shape_tau (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) :
    DescentCurve (fun y => shape (u (flowTimeInv u y)))
      (fun y => -(3 / 4 : ℝ) • sphereGradX (shape (u (flowTimeInv u y))))
      (fun y => X (u (flowTimeInv u y)))
      (fun y => -(3 / 4) * ‖sphereGradX (shape (u (flowTimeInv u y)))‖ ^ 2) := by
  have hne : MapsTo u (Ici 0) {T | T ≠ 0} := fun s hs => hu.ne_zero hκ₀ hs
  have hσ : ContinuousOn (flowTimeInv u) (Ici 0) := (hu.continuous_flowTimeInv hκ₀).continuousOn
  have hY : ContinuousOn (fun y => shape (u (flowTimeInv u y))) (Ici 0) :=
    (continuousOn_shape.comp hu.continuousOn hne).comp hσ (hu.mapsTo_flowTimeInv hκ₀)
  have hYne : MapsTo (fun y => shape (u (flowTimeInv u y))) (Ici 0) {T | T ≠ 0} :=
    fun y hy => shape_ne_zero (hu.ne_zero hκ₀ (hu.flowTimeInv_nonneg hκ₀ hy))
  refine ⟨fun y hy => hu.hasDerivWithinAt_shape_tau hκ₀ hy,
    fun y hy => hu.hasDerivWithinAt_X_tau hκ₀ hy,
    ContinuousOn.fun_const_smul (continuousOn_sphereGradX.comp hY hYne :
      ContinuousOn (fun y => sphereGradX (shape (u (flowTimeInv u y)))) (Ici 0)) _,
    fun y hy => hu.X_nonneg hκ₀ (hu.flowTimeInv_nonneg hκ₀ hy), fun y hy => ?_,
    fun y hy h0 => ?_⟩
  · have hσ0 := hu.flowTimeInv_nonneg hκ₀ hy
    have hg := (hu.gradientRule_shape hG hκ₀ hX hσ0).2.2
    rw [X_shape (hu.ne_zero hκ₀ hσ0)] at hg
    have := speed_le_of_gradient (c := 1) zero_le_one hg
    simpa using this
  · have : ‖sphereGradX (shape (u (flowTimeInv u y)))‖ ^ 2 = 0 := by
      have h0' : -(3 / 4) * ‖sphereGradX (shape (u (flowTimeInv u y)))‖ ^ 2 = 0 := h0
      linarith
    have hg : sphereGradX (shape (u (flowTimeInv u y))) = 0 :=
      norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    simp [hg]

/-- **Exponential decay in the time `s`** (Theorem 6.10): `X(u s) ≤ X(κ₀) e^{−27τ(s)/4}`. -/
theorem X_le_mul_exp_flowTime (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) {s : ℝ} (hs : 0 ≤ s) :
    X (u s) ≤ X κ₀ * Real.exp (-(27 / 4 * flowTime u s)) := by
  -- `φ = X e^{27τ/4}` is nonincreasing
  have hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun t => X (u t) * Real.exp (27 / 4 * flowTime u t))
      (-(3 / 4) * strengthSq (u t) * ‖sphereGradX (shape (u t))‖ ^ 2 *
          Real.exp (27 / 4 * flowTime u t) +
        X (u t) * (Real.exp (27 / 4 * flowTime u t) * (27 / 4 * strengthSq (u t))))
      (Ici 0) t := fun t ht =>
    (hu.hasDerivWithinAt_X hκ₀ ht).mul
      (((hu.hasDerivWithinAt_flowTime ht).const_mul (27 / 4)).exp)
  have hanti := ODE.antitoneOn_Ici_of_hasDerivWithinAt_nonpos hφ fun t ht => by
    have ht' : 0 ≤ t := ht
    have hρ := (strengthSq_pos (hu.ne_zero hκ₀ ht')).le
    have hg := (hu.gradientRule_shape hG hκ₀ hX ht').2.2
    rw [X_shape (hu.ne_zero hκ₀ ht')] at hg
    have hx := hu.X_nonneg hκ₀ ht'
    have hsq : 9 * X (u t) ≤ ‖sphereGradX (shape (u t))‖ ^ 2 := by
      have h1 : (3 * Real.sqrt (X (u t))) ^ 2 ≤ ‖sphereGradX (shape (u t))‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hg 2
      rw [mul_pow, Real.sq_sqrt hx] at h1
      norm_num at h1
      exact h1
    have he := Real.exp_pos (27 / 4 * flowTime u t)
    nlinarith [mul_nonneg (mul_nonneg hρ he.le) (sub_nonneg.mpr hsq)]
  have h0 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  simp only [flowTime_zero, mul_zero, Real.exp_zero, mul_one, hu.apply_zero] at h0
  have he : X (u s) = X (u s) * Real.exp (27 / 4 * flowTime u s) *
      Real.exp (-(27 / 4 * flowTime u s)) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [he]
  exact mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le

/-- **Exponential decay in the time `τ`** (Theorem 6.10): `X(τ) ≤ X(0) e^{−27τ/4}`. -/
theorem X_le_mul_exp_tau (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) {y : ℝ} (hy : 0 ≤ y) :
    X (u (flowTimeInv u y)) ≤ X κ₀ * Real.exp (-(27 / 4 * y)) := by
  have := hu.X_le_mul_exp_flowTime hG hκ₀ hX (hu.flowTimeInv_nonneg hκ₀ hy)
  rwa [hu.flowTime_flowTimeInv hκ₀] at this

/-- The excess tends to zero along the flow. -/
theorem tendsto_X_zero (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) : Tendsto (fun s => X (u s)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun s => X κ₀ * Real.exp (-(27 / 4 * flowTime u s))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((hu.tendsto_flowTime_atTop hκ₀).const_mul_atTop (by norm_num : (0 : ℝ) < 27 / 4)))
    simpa using this.const_mul (X κ₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with s hs using hu.X_nonneg hκ₀ hs
  · filter_upwards [eventually_ge_atTop 0] with s hs using hu.X_le_mul_exp_flowTime hG hκ₀ hX hs

/-- **Tail length** (Theorem 6.10): from any time `s ≥ 0` the shape curve has variation at most
`(2/3)√X(u s)`. -/
theorem eVariationOn_shape_Ici_le (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) {s : ℝ} (hs : 0 ≤ s) :
    eVariationOn (shape ∘ u) (Ici s) ≤ ENNReal.ofReal (2 / 3 * Real.sqrt (X (u s))) := by
  have := (hu.descentCurve_shape hG hκ₀ hX).eVariationOn_le hs
  rwa [X_shape (hu.ne_zero hκ₀ hs)] at this

/-- **Length** (Theorem 6.10): the shape curve has variation at most `(2/3)√X(κ₀)` on `[0, ∞)`. -/
theorem eVariationOn_shape_le (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) :
    eVariationOn (shape ∘ u) (Ici 0) ≤ ENNReal.ofReal (2 / 3 * Real.sqrt (X κ₀)) := by
  have := hu.eVariationOn_shape_Ici_le hG hκ₀ hX le_rfl
  rwa [hu.apply_zero] at this

/-- **The printed speed integral** (Theorem 6.10): in the time `τ`, the speed
`‖κ̂'(v)‖ = ‖−(3/4)∇_S X(κ̂(v))‖` is integrable on `(τ, ∞)` and
`∫_τ^∞ ‖κ̂'(v)‖ dv ≤ (2/3)√X(τ)`. -/
theorem integral_speed_tau_le (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun v => -(3 / 4 : ℝ) • sphereGradX (shape (u (flowTimeInv u v)))) (Ioi y) ∧
      ∫ v in Ioi y, ‖-(3 / 4 : ℝ) • sphereGradX (shape (u (flowTimeInv u v)))‖ ≤
        2 / 3 * Real.sqrt (X (u (flowTimeInv u y))) :=
  ⟨(hu.descentCurve_shape_tau hG hκ₀ hX).integrableOn_Ioi hy,
    (hu.descentCurve_shape_tau hG hκ₀ hX).integral_Ioi_norm_le hy⟩

/-- The Cartan dimension: `X(κ₀) ≤ 1/196` forces `n ∈ {5, 8, 14, 26}`. -/
theorem allowed_of_basin (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) : allowed (Module.finrank ℝ V) :=
  (hu.gradientRule_shape hG hκ₀ hX le_rfl).1

/-- The shape converges to a single point of the Cartan orbit. -/
theorem exists_tendsto_shape (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) : ∃ C ∈ orbit V, Tendsto (shape ∘ u) atTop (𝓝 C) := by
  have hBV : BoundedVariationOn (shape ∘ u) (Ici 0) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu.eVariationOn_shape_le hG hκ₀ hX)
  obtain ⟨C, hC⟩ := hBV.exists_tendsto_atTop
  have hfil : 𝓟 (Ici (0 : ℝ)) ⊓ atTop = atTop :=
    inf_eq_right.mpr (le_principal_iff.mpr (Ici_mem_atTop 0))
  rw [hfil] at hC
  refine ⟨C, ?_, hC⟩
  have hall := hu.allowed_of_basin hG hκ₀ hX
  have hn : 3 ≤ Module.finrank ℝ V := by
    rcases hall with h | h | h | h <;> omega
  rw [(isClosed_orbit hn).mem_iff_infDist_zero (orbit_nonempty_iff.mpr hall)]
  -- `dist(κ̂, 𝒪) ≤ √X/2 → 0`
  have h1 : Tendsto (fun s => infDist ((shape ∘ u) s) (orbit V)) atTop
      (𝓝 (infDist C (orbit V))) := ((continuous_infDist_pt _).tendsto C).comp hC
  have h2 : Tendsto (fun s => Real.sqrt (X (u s)) / 2) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp (hu.tendsto_X_zero hG hκ₀ hX)).div_const 2
    simpa using this
  have hle : infDist C (orbit V) ≤ 0 := by
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    have := (hu.gradientRule_shape hG hκ₀ hX hs).2.1
    rwa [X_shape (hu.ne_zero hκ₀ hs)] at this
  exact le_antisymm hle infDist_nonneg

/-- The strength divided by `N` converges: `ρ² → k²` (from the radial equation and `X → 0`). -/
theorem tendsto_strengthSq (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) :
    Tendsto (fun s => strengthSq (u s)) atTop (𝓝 (kSq (Module.finrank ℝ V))) := by
  set F : ℝ → ℝ := fun s =>
    (kSq (Module.finrank ℝ V))⁻¹ + 6 * X (u s) / N (Module.finrank ℝ V) with hF
  have hv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => (strengthSq (u t))⁻¹)
      (-1 * (strengthSq (u s))⁻¹ + F s) (Ici 0) s := fun s hs =>
    (hu.hasDerivWithinAt_inv_strengthSq hκ₀ hs).congr_deriv (by simp only [hF]; ring)
  have hFlim : Tendsto F atTop (𝓝 (kSq (Module.finrank ℝ V))⁻¹) := by
    have := ((hu.tendsto_X_zero hG hκ₀ hX).const_mul 6).div_const (N (Module.finrank ℝ V))
    simpa using this.const_add (kSq (Module.finrank ℝ V))⁻¹
  have hlim := tendsto_of_forced_linear one_pos hv hFlim
  rw [div_one] at hlim
  have := hlim.inv₀ (inv_ne_zero (kSq_pos _).ne')
  simpa using this

/-- The solution converges to `kC` with `k = √(k²)`, for the limit `C` of the shape. -/
theorem tendsto_of_tendsto_shape (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) {C : SymmetricCubic V} (hC : Tendsto (shape ∘ u) atTop (𝓝 C)) :
    Tendsto u atTop (𝓝 (Real.sqrt (kSq (Module.finrank ℝ V)) • C)) := by
  have h := ((Real.continuous_sqrt.tendsto _).comp (hu.tendsto_strengthSq hG hκ₀ hX)).smul hC
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact ((hu.shapeTrajectory hκ₀).eq_smul_shape s hs).symm

/-- **Theorem 6.10.** Assume the local gradient inequality (`GradientRule V`). Let `u` solve the
one-loop flow from `κ₀ ≠ 0` with `X(κ₀) ≤ b₀² = 1/196`. Then `n ∈ {5, 8, 14, 26}`; the
trajectory stays in the sublevel; in the time `τ`, `X(τ) ≤ X(0)e^{−27τ/4}` and the speed
`‖κ̂'‖ = ‖−(3/4)∇_S X(κ̂)‖` is integrable on `(τ, ∞)` with `∫_τ^∞ ‖κ̂'‖ ≤ (2/3)√X(τ)`; the
shape curve has length at most `(2/3)√X(κ₀)`; the shape converges to a single point `C` of the
Cartan orbit, `ρ² → k²`, and `κ → kC`. -/
theorem basin (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) :
    allowed (Module.finrank ℝ V) ∧
      (∀ s, 0 ≤ s → X (u s) ≤ X κ₀) ∧
      (∀ y, 0 ≤ y → X (u (flowTimeInv u y)) ≤ X κ₀ * Real.exp (-(27 / 4 * y))) ∧
      (∀ y, 0 ≤ y →
        IntegrableOn (fun v => -(3 / 4 : ℝ) • sphereGradX (shape (u (flowTimeInv u v))))
          (Ioi y) ∧
        ∫ v in Ioi y, ‖-(3 / 4 : ℝ) • sphereGradX (shape (u (flowTimeInv u v)))‖ ≤
          2 / 3 * Real.sqrt (X (u (flowTimeInv u y)))) ∧
      eVariationOn (shape ∘ u) (Ici 0) ≤ ENNReal.ofReal (2 / 3 * Real.sqrt (X κ₀)) ∧
      ∃ C ∈ orbit V, Tendsto (shape ∘ u) atTop (𝓝 C) ∧
        Tendsto (fun s => strengthSq (u s)) atTop (𝓝 (kSq (Module.finrank ℝ V))) ∧
        Tendsto u atTop (𝓝 (Real.sqrt (kSq (Module.finrank ℝ V)) • C)) := by
  obtain ⟨C, hCo, hC⟩ := hu.exists_tendsto_shape hG hκ₀ hX
  exact ⟨hu.allowed_of_basin hG hκ₀ hX, fun s hs => hu.X_le hκ₀ hs,
    fun y hy => hu.X_le_mul_exp_tau hG hκ₀ hX hy,
    fun y hy => hu.integral_speed_tau_le hG hκ₀ hX hy, hu.eVariationOn_shape_le hG hκ₀ hX,
    C, hCo, hC, hu.tendsto_strengthSq hG hκ₀ hX, hu.tendsto_of_tendsto_shape hG hκ₀ hX hC⟩

/-- The conclusions of Theorem 6.10 and Lemma 6.8 used by the last block of theorem B,
in coordinate-free form: Cartan dimension, convergence to `kC` with `C` in the Cartan orbit,
`dist(κ̂₀, 𝒪) ≤ √X(κ₀)/2`, and length of the shape curve at most `(2/3)√X(κ₀)`. -/
theorem basin_endpoint (hG : GradientRule V) (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hX : X κ₀ ≤ 1 / 196) :
    allowed (Module.finrank ℝ V) ∧
      (∃ C ∈ orbit V, Tendsto u atTop (𝓝 (Real.sqrt (kSq (Module.finrank ℝ V)) • C))) ∧
      Metric.infDist (shape κ₀) (orbit V) ≤ Real.sqrt (X κ₀) / 2 ∧
      eVariationOn (shape ∘ u) (Ici 0) ≤ ENNReal.ofReal (2 / 3 * Real.sqrt (X κ₀)) := by
  obtain ⟨C, hCo, hC⟩ := hu.exists_tendsto_shape hG hκ₀ hX
  have hd := (hu.gradientRule_shape hG hκ₀ hX le_rfl).2.1
  rw [hu.apply_zero, X_shape hκ₀] at hd
  exact ⟨hu.allowed_of_basin hG hκ₀ hX, ⟨C, hCo, hu.tendsto_of_tendsto_shape hG hκ₀ hX hC⟩, hd,
    hu.eVariationOn_shape_le hG hκ₀ hX⟩

end Solves

end

end CubicRigidity
