module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import CubicRigidity.Flow.GlobalODE

/-!
# Finite length of a curve driven by a decreasing excess

This file isolates the length estimate in the proof of Theorem 6.10 from the cubic setting. A curve
`Z : ℝ → W` and a scalar excess `x : ℝ → ℝ` are differentiable within `[0, ∞)`, with derivatives
`Z'` and `x'`, and

* `x ≥ 0`;
* `3 √x ‖Z'‖ ≤ −x'` (along the shape flow this is `‖∇_S X‖ ≥ 3√X` of Lemma 6.8, since
  `Z' = −(3/4)c ∇_S X` and `x' = −(3/4)c ‖∇_S X‖²` with the same factor `c > 0`);
* `x' = 0` forces `Z' = 0`.

Where `x > 0` this says `‖Z'‖ ≤ (−(2/3)√x)'`; integrating gives the two-time estimate
`‖Z b − Z a‖ ≤ ∫ₐᵇ ‖Z'‖ ≤ (2/3)(√x(a) − √x(b))`. Once `x` reaches `0` it stays there, its
derivative vanishes, and the curve stops; so the estimate holds for all `0 ≤ a ≤ b`, splitting at
the first zero of `x`. This gives `∫ ‖κ̂'‖ ≤ ∫₀^{X(τ)} dx/(3√x) = (2/3)√X(τ)`, together
with the paper's remark that a shape with `X = 0` stays fixed.

## Main results

* `DescentCurve.integral_norm_le`: `∫ₐᵇ ‖Z'‖ ≤ (2/3)(√x(a) − √x(b))`.
* `DescentCurve.norm_sub_le`: `‖Z b − Z a‖ ≤ (2/3)(√x(a) − √x(b))`.
* `DescentCurve.integrableOn_Ioi` and `DescentCurve.integral_Ioi_norm_le`: the speed is
  integrable on `(a, ∞)` with `∫_a^∞ ‖Z'‖ ≤ (2/3)√x(a)`.
* `DescentCurve.eVariationOn_le`: the variation of `Z` on `[a, ∞)` is at most `(2/3)√x(a)`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace CubicRigidity

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A curve `Z` driven by a nonnegative excess `x` with the speed bound `3√x ‖Z'‖ ≤ −x'`
on `[0, ∞)`, and which stops where `x' = 0`. -/
structure DescentCurve (Z Z' : ℝ → W) (x x' : ℝ → ℝ) : Prop where
  hasDerivWithinAt_curve : ∀ s, 0 ≤ s → HasDerivWithinAt Z (Z' s) (Ici 0) s
  hasDerivWithinAt_excess : ∀ s, 0 ≤ s → HasDerivWithinAt x (x' s) (Ici 0) s
  continuousOn_deriv : ContinuousOn Z' (Ici 0)
  excess_nonneg : ∀ s, 0 ≤ s → 0 ≤ x s
  speed_le : ∀ s, 0 ≤ s → 3 * Real.sqrt (x s) * ‖Z' s‖ ≤ -x' s
  deriv_eq_zero : ∀ s, 0 ≤ s → x' s = 0 → Z' s = 0

namespace DescentCurve

variable {Z Z' : ℝ → W} {x x' : ℝ → ℝ}

theorem continuousOn_curve (h : DescentCurve Z Z' x x') : ContinuousOn Z (Ici 0) :=
  fun s hs => (h.hasDerivWithinAt_curve s hs).continuousWithinAt

theorem continuousOn_excess (h : DescentCurve Z Z' x x') : ContinuousOn x (Ici 0) :=
  fun s hs => (h.hasDerivWithinAt_excess s hs).continuousWithinAt

/-- The excess is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_excess (h : DescentCurve Z Z' x x') : AntitoneOn x (Ici 0) := by
  refine ODE.antitoneOn_Ici_of_hasDerivWithinAt_nonpos (φ' := x')
    (fun s hs => h.hasDerivWithinAt_excess s hs) (fun s hs => ?_)
  have h1 := h.speed_le s hs
  have : 0 ≤ 3 * Real.sqrt (x s) * ‖Z' s‖ := by positivity
  linarith

/-- Once the excess vanishes it stays zero, and its derivative vanishes there. -/
theorem deriv_excess_eq_zero (h : DescentCurve Z Z' x x') {s : ℝ} (hs : 0 ≤ s)
    (hx : x s = 0) : x' s = 0 := by
  have hzero : ∀ t ∈ Ici s, x t = 0 := fun t ht =>
    le_antisymm (hx ▸ h.antitoneOn_excess (mem_Ici.mpr hs) (mem_Ici.mpr (hs.trans ht)) ht)
      (h.excess_nonneg t (hs.trans ht))
  have h1 : HasDerivWithinAt x (x' s) (Ici s) s :=
    (h.hasDerivWithinAt_excess s hs).mono (Ici_subset_Ici.mpr hs)
  have h2 : HasDerivWithinAt x 0 (Ici s) s :=
    (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr (fun t ht => hzero t ht) hx
  exact (uniqueDiffWithinAt_Ici s).eq_deriv _ h1 h2

/-- The curve stops where the excess vanishes. -/
theorem deriv_curve_eq_zero (h : DescentCurve Z Z' x x') {s : ℝ} (hs : 0 ≤ s)
    (hx : x s = 0) : Z' s = 0 :=
  h.deriv_eq_zero s hs (h.deriv_excess_eq_zero hs hx)

/-- A split point for `[a, b]`: before it the excess is positive, after it the excess is zero,
and the excess at the split point equals the excess at `b`. -/
theorem exists_split (h : DescentCurve Z Z' x x') {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ c ∈ Icc a b, (∀ v ∈ Ioo a c, 0 < x v) ∧ (∀ v ∈ Ioc c b, x v = 0) ∧ x c = x b := by
  have hb : 0 ≤ b := ha.trans hab
  rcases (h.excess_nonneg b hb).lt_or_eq with hpos | hzero
  · -- the excess is positive on the whole interval
    refine ⟨b, ⟨hab, le_rfl⟩, fun v hv => ?_, fun v hv => absurd hv.2 (not_le.mpr hv.1), rfl⟩
    exact hpos.trans_le (h.antitoneOn_excess (mem_Ici.mpr (ha.trans hv.1.le))
      (mem_Ici.mpr hb) hv.2.le)
  · -- split at the first zero of the excess in `[a, b]`
    set S : Set ℝ := {v ∈ Icc a b | x v = 0} with hS
    have hcont : ContinuousOn x (Icc a b) :=
      h.continuousOn_excess.mono fun v hv => mem_Ici.mpr (ha.trans hv.1)
    have hclosed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
    have hne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hzero.symm⟩
    have hbdd : BddBelow S := ⟨a, fun v hv => hv.1.1⟩
    have hcS : sInf S ∈ S := hclosed.csInf_mem hne hbdd
    refine ⟨sInf S, hcS.1, fun v hv => ?_, fun v hv => ?_, by rw [hcS.2, ← hzero]⟩
    · rcases (h.excess_nonneg v (ha.trans hv.1.le)).lt_or_eq with hp | h0
      · exact hp
      · exact absurd (csInf_le hbdd ⟨⟨hv.1.le, hv.2.le.trans hcS.1.2⟩, h0.symm⟩)
          (not_le.mpr hv.2)
    · have hc0 : 0 ≤ sInf S := ha.trans hcS.1.1
      exact le_antisymm (hcS.2 ▸ h.antitoneOn_excess (mem_Ici.mpr hc0)
        (mem_Ici.mpr (hc0.trans hv.1.le)) hv.1.le) (h.excess_nonneg v (hc0.trans hv.1.le))

theorem intervalIntegrable_deriv (h : DescentCurve Z Z' x x') {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable Z' volume a b :=
  (h.continuousOn_deriv.mono fun v (hv : v ∈ uIcc a b) => mem_Ici.mpr
    ((le_min ha hb).trans hv.1)).intervalIntegrable

theorem intervalIntegrable_norm_deriv (h : DescentCurve Z Z' x x') {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (fun v => ‖Z' v‖) volume a b :=
  (h.intervalIntegrable_deriv ha hb).norm

/-- **Length on an interval** (Theorem 6.10): `∫ₐᵇ ‖Z'‖ ≤ (2/3)(√x(a) − √x(b))`. -/
theorem integral_norm_le (h : DescentCurve Z Z' x x') {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ v in a..b, ‖Z' v‖ ≤ 2 / 3 * (Real.sqrt (x a) - Real.sqrt (x b)) := by
  have hb : 0 ≤ b := ha.trans hab
  obtain ⟨c, hc, hpos, hzero, hcb⟩ := h.exists_split ha hab
  have hc0 : 0 ≤ c := ha.trans hc.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable_norm_deriv ha hc0) (h.intervalIntegrable_norm_deriv hc0 hb)]
  -- after the split point the speed vanishes
  have htail : ∫ v in c..b, ‖Z' v‖ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    refine Eventually.of_forall fun v hv => ?_
    rw [uIoc_of_le hc.2] at hv
    simp [h.deriv_curve_eq_zero (hc0.trans hv.1.le) (hzero v hv)]
  -- before it, compare with the derivative of `−(2/3)√x`
  have hhead : ∫ v in a..c, ‖Z' v‖ ≤
      -(2 / 3) * Real.sqrt (x c) - -(2 / 3) * Real.sqrt (x a) := by
    refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hc.1
      (g := fun v => -(2 / 3) * Real.sqrt (x v))
      (g' := fun v => -(2 / 3) * (x' v / (2 * Real.sqrt (x v)))) ?_ (fun v hv => ?_) ?_
      (fun v hv => ?_)
    · exact continuousOn_const.mul ((h.continuousOn_excess.mono fun v (hv : v ∈ Icc a c) =>
        mem_Ici.mpr (ha.trans hv.1)).sqrt)
    · have hv0 : 0 ≤ v := ha.trans hv.1.le
      exact (((h.hasDerivWithinAt_excess v hv0).mono (Ioi_subset_Ici hv0)).sqrt
        (hpos v hv).ne').const_mul _
    · exact (h.continuousOn_deriv.mono fun v (hv : v ∈ Icc a c) =>
        mem_Ici.mpr (ha.trans hv.1)).norm
        |>.integrableOn_Icc
    · have hv0 : 0 ≤ v := ha.trans hv.1.le
      have hs : 0 < Real.sqrt (x v) := Real.sqrt_pos.mpr (hpos v hv)
      have hsp := h.speed_le v hv0
      rw [show -(2 / 3) * (x' v / (2 * Real.sqrt (x v))) = -x' v / (3 * Real.sqrt (x v)) by
        field_simp, le_div_iff₀ (by positivity)]
      linarith
  rw [htail, add_zero, ← hcb]
  linarith

/-- **Two-time estimate** (Theorem 6.10): `‖Z b − Z a‖ ≤ (2/3)(√x(a) − √x(b))`. -/
theorem norm_sub_le [CompleteSpace W] (h : DescentCurve Z Z' x x') {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ‖Z b - Z a‖ ≤ 2 / 3 * (Real.sqrt (x a) - Real.sqrt (x b)) := by
  have hb : 0 ≤ b := ha.trans hab
  have hFTC : ∫ v in a..b, Z' v = Z b - Z a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (h.continuousOn_curve.mono fun v hv => mem_Ici.mpr (ha.trans hv.1))
      (fun v hv => (h.hasDerivWithinAt_curve v (ha.trans hv.1.le)).mono
        (Ioi_subset_Ici (ha.trans hv.1.le)))
      (h.intervalIntegrable_deriv ha hb)
  rw [← hFTC]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans (h.integral_norm_le ha hab)

/-- The speed is integrable on `(a, ∞)`. -/
theorem integrableOn_Ioi (h : DescentCurve Z Z' x x') {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn Z' (Ioi a) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 / 3 * Real.sqrt (x a)) a
    (b := id) (l := atTop) (fun i => ?_) tendsto_id ?_
  · rcases le_total a i with hai | hia
    · exact ((h.continuousOn_deriv.mono fun v (hv : v ∈ Icc a i) =>
        mem_Ici.mpr (ha.trans hv.1))
        |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · simp [Ioc_eq_empty (not_lt.mpr hia)]
  · filter_upwards [eventually_ge_atTop a] with i hai
    have := h.integral_norm_le ha hai
    have : 0 ≤ Real.sqrt (x i) := Real.sqrt_nonneg _
    simp only [id]
    linarith

/-- **Tail length** (Theorem 6.10, the printed speed integral): `∫_a^∞ ‖Z'‖ ≤ (2/3)√x(a)`. -/
theorem integral_Ioi_norm_le (h : DescentCurve Z Z' x x') {a : ℝ} (ha : 0 ≤ a) :
    ∫ v in Ioi a, ‖Z' v‖ ≤ 2 / 3 * Real.sqrt (x a) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi a (h.integrableOn_Ioi ha).norm tendsto_id
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop a] with i hai
  have := h.integral_norm_le ha hai
  have : 0 ≤ Real.sqrt (x i) := Real.sqrt_nonneg _
  simp only [id]
  linarith

/-- **Finite length** (Theorem 6.10): the variation of `Z` on `[a, ∞)` is at most `(2/3)√x(a)`. -/
theorem eVariationOn_le [CompleteSpace W] (h : DescentCurve Z Z' x x') {a : ℝ} (ha : 0 ≤ a) :
    eVariationOn Z (Ici a) ≤ ENNReal.ofReal (2 / 3 * Real.sqrt (x a)) := by
  refine iSup_le fun p => ?_
  obtain ⟨n, w, hw, hws⟩ := p
  set φ : ℝ → ℝ := fun v => 2 / 3 * Real.sqrt (x v) with hφ
  have hw0 : ∀ i, 0 ≤ w i := fun i => ha.trans (hws i)
  have hstep : ∀ i, φ (w (i + 1)) ≤ φ (w i) := fun i => by
    have := h.antitoneOn_excess (mem_Ici.mpr (hw0 i)) (mem_Ici.mpr (hw0 (i + 1)))
      (hw (Nat.le_succ i))
    simp only [hφ]
    gcongr
  calc ∑ i ∈ Finset.range n, edist (Z (w (i + 1))) (Z (w i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (φ (w i) - φ (w (i + 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_dist, dist_eq_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have := h.norm_sub_le (hw0 i) (hw (Nat.le_succ i))
        simp only [hφ]
        linarith
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (φ (w i) - φ (w (i + 1)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.mpr (hstep i)).symm
    _ = ENNReal.ofReal (φ (w 0) - φ (w n)) := by rw [Finset.sum_range_sub']
    _ ≤ ENNReal.ofReal (φ a) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : φ (w 0) ≤ φ a := by
          have := h.antitoneOn_excess (mem_Ici.mpr ha) (mem_Ici.mpr (hw0 0)) (hws 0)
          simp only [hφ]
          gcongr
        have h2 : 0 ≤ φ (w n) := by simp only [hφ]; positivity
        linarith

end DescentCurve

end

end CubicRigidity
