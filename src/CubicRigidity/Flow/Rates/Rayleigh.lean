module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.MonotoneConvergence
public import CubicRigidity.Flow.GlobalODE

/-!
# A single exponential rate for a perturbed linear flow (convergence of the Rayleigh quotient)

Let `H` be a symmetric operator on a finite-dimensional real inner product space and let `w`
solve `w' = −b(t) H w + g(t)` for `t > 0`, where `0 < b₀ ≤ b ≤ b₁` and the perturbation is
exponentially small relative to `w`: `‖g‖ ≤ K e^{−at} ‖w‖`. If `w` never vanishes, then the
Rayleigh quotient `r = ⟪Hw, w⟫/‖w‖²` converges to an eigenvalue `λ` of `H`, and
`log ‖w(t)‖ + λ B(t)` converges, where `B` is any primitive of `b` up to an exponentially small
error. This is the abstract core of Corollary 6.13.

## Route

* `r' = −2b ‖Hv − rv‖² + O(e^{−at})` with `v = w/‖w‖`, so `R = r + c e^{−at}` is
  nonincreasing and bounded below, hence convergent (`exists_tendsto_of_antitoneOn`).
* The residual `V = ‖Hv − rv‖²` is a weighted average of `(μ − r)²` over the eigenvalues `μ`
  (spectral theorem, `LinearMap.IsSymmetric.eigenvectorBasis`). If the limit `λ` were not an
  eigenvalue, `V` would stay bounded below and `R` would decrease linearly, which is
  impossible.
* Near `λ`, spectral separation gives `|r − λ| ≤ (4/γ) V`, with `γ` the gap. Then
  `L = log ‖w‖ + λB` has `|L'| ≤ M (−R') + c e^{−at}`, so `L ± (MR + c' e^{−at})` are monotone
  in opposite directions, and `L` converges.

This replaces the printed residual-subsequence and integration argument by monotone
comparisons only.

## Main results

* `ne_zero_of_hasDerivWithinAt`: backward uniqueness in Grönwall form, `w(0) ≠ 0` gives
  `w(t) ≠ 0` for all `t ≥ 0`.
* `exists_eigenvalue_tendsto_log_norm`: the rate theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Set Filter

namespace CubicRigidity.Rates

noncomputable section

/-! ### Scalar monotonicity on a half-line -/

/-- A real function with derivative `f' ≤ 0` at every point of `(T, ∞)`, differentiable on
`[T, ∞)`, is antitone on `[T, ∞)`. -/
theorem antitoneOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t, T ≤ t → HasDerivAt f (f' t) t) (h : ∀ t, T < t → f' t ≤ 0) :
    AntitoneOn f (Ici T) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici T)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hf t (le_of_lt ht)).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact h t ht

/-- A real function with derivative `f' ≥ 0` at every point of `(T, ∞)`, differentiable on
`[T, ∞)`, is monotone on `[T, ∞)`. -/
theorem monotoneOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t, T ≤ t → HasDerivAt f (f' t) t) (h : ∀ t, T < t → 0 ≤ f' t) :
    MonotoneOn f (Ici T) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici T)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hf t (le_of_lt ht)).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact h t ht

/-- A function antitone and bounded below on `[T, ∞)` converges at `+∞`. -/
theorem exists_tendsto_of_antitoneOn {f : ℝ → ℝ} {T m : ℝ} (hf : AntitoneOn f (Ici T))
    (hm : ∀ t, T ≤ t → m ≤ f t) : ∃ l, Tendsto f atTop (𝓝 l) := by
  set g : ℝ → ℝ := fun t => f (max t T)
  have hg : Antitone g := fun a b hab =>
    hf (le_max_right a T) (le_max_right b T) (max_le_max hab le_rfl)
  have hbdd : BddBelow (range g) := ⟨m, by rintro _ ⟨t, rfl⟩; exact hm _ (le_max_right t T)⟩
  refine ⟨⨅ t, g t, (tendsto_atTop_ciInf hg hbdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  simp only [g, max_eq_left ht]

/-- The derivative of `c e^{−at}`. -/
theorem hasDerivAt_mul_exp (c a t : ℝ) :
    HasDerivAt (fun s => c * Real.exp (-a * s)) (-(a * c) * Real.exp (-a * t)) t := by
  have h := ((hasDerivAt_id' t).const_mul (-a)).exp.const_mul c
  convert h using 1
  ring

/-! ### Spectral averages -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : E →ₗ[ℝ] E}

/-- The Rayleigh quotient `⟪Hw, w⟫/‖w‖²`. -/
def rayleigh (H : E →ₗ[ℝ] E) (w : E) : ℝ := ⟪H w, w⟫ / ‖w‖ ^ 2

/-- The normalized squared residual `‖Hw − r w‖²/‖w‖²` at the Rayleigh quotient `r`. -/
def residualSq (H : E →ₗ[ℝ] E) (w : E) : ℝ := ‖H w - rayleigh H w • w‖ ^ 2 / ‖w‖ ^ 2

omit [FiniteDimensional ℝ E] in
theorem residualSq_nonneg (w : E) : 0 ≤ residualSq H w := by
  unfold residualSq; positivity

theorem inner_eigenvectorBasis_apply (hH : H.IsSymmetric) (i : Fin (Module.finrank ℝ E))
    (x : E) :
    ⟪hH.eigenvectorBasis rfl i, H x⟫ =
      hH.eigenvalues rfl i * ⟪hH.eigenvectorBasis rfl i, x⟫ := by
  rw [← hH, hH.apply_eigenvectorBasis, real_inner_smul_left]
  rfl

/-- `⟪Hx, x⟫ = Σ μᵢ cᵢ²` in an eigenbasis. -/
theorem inner_apply_self_eq_sum (hH : H.IsSymmetric) (x : E) :
    ⟪H x, x⟫ = ∑ i, hH.eigenvalues rfl i * ⟪hH.eigenvectorBasis rfl i, x⟫ ^ 2 := by
  rw [← (hH.eigenvectorBasis rfl).sum_inner_mul_inner (H x) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, inner_eigenvectorBasis_apply hH]
  ring

/-- `‖Hx − r x‖² = Σ (μᵢ − r)² cᵢ²` in an eigenbasis. -/
theorem norm_apply_sub_smul_sq_eq_sum (hH : H.IsSymmetric) (r : ℝ) (x : E) :
    ‖H x - r • x‖ ^ 2 =
      ∑ i, (hH.eigenvalues rfl i - r) ^ 2 * ⟪hH.eigenvectorBasis rfl i, x⟫ ^ 2 := by
  rw [← (hH.eigenvectorBasis rfl).sum_sq_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_right, inner_eigenvectorBasis_apply hH, real_inner_smul_right]
  ring

/-- If every eigenvalue is at squared distance at least `d` from `r`, then
`d ‖x‖² ≤ ‖Hx − r x‖²`. -/
theorem mul_norm_sq_le_of_forall (hH : H.IsSymmetric) {r d : ℝ}
    (hd : ∀ i, d ≤ (hH.eigenvalues rfl i - r) ^ 2) (x : E) :
    d * ‖x‖ ^ 2 ≤ ‖H x - r • x‖ ^ 2 := by
  rw [norm_apply_sub_smul_sq_eq_sum hH, ← (hH.eigenvectorBasis rfl).sum_sq_inner_right,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

/-- Spectral separation: if the eigenvalues different from `λ` are at distance at least `γ > 0`
from `λ`, and `|r − λ| ≤ γ/2`, then `|⟪Hx, x⟫ − λ‖x‖²| ≤ (4/γ) ‖Hx − r x‖²`. -/
theorem abs_inner_sub_le (hH : H.IsSymmetric) {lam γ r : ℝ} (hγ : 0 < γ)
    (hgap : ∀ i, hH.eigenvalues rfl i ≠ lam → γ ≤ |hH.eigenvalues rfl i - lam|)
    (hr : |r - lam| ≤ γ / 2) (x : E) :
    |⟪H x, x⟫ - lam * ‖x‖ ^ 2| ≤ 4 / γ * ‖H x - r • x‖ ^ 2 := by
  have hx : ⟪H x, x⟫ - lam * ‖x‖ ^ 2 =
      ∑ i, (hH.eigenvalues rfl i - lam) * ⟪hH.eigenvectorBasis rfl i, x⟫ ^ 2 := by
    rw [inner_apply_self_eq_sum hH, ← (hH.eigenvectorBasis rfl).sum_sq_inner_right,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hx, norm_apply_sub_smul_sq_eq_sum hH, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  set μ := hH.eigenvalues rfl i
  set c := ⟪hH.eigenvectorBasis rfl i, x⟫
  rw [abs_mul, abs_of_nonneg (sq_nonneg c), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
  by_cases hμ : μ = lam
  · rw [hμ, sub_self, abs_zero]; positivity
  have h1 := hgap i hμ
  set d := |μ - lam|
  have h2 : d / 2 ≤ |μ - r| := by
    have := abs_sub_abs_le_abs_sub (μ - lam) (r - lam)
    rw [show μ - lam - (r - lam) = μ - r by ring] at this
    linarith
  have h3 : d ^ 2 / 4 ≤ (μ - r) ^ 2 := by
    rw [← sq_abs (μ - r)]
    nlinarith [abs_nonneg (μ - r), abs_nonneg (μ - lam)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
  nlinarith [abs_nonneg (μ - lam)]

/-- A finite family of reals has a positive gap to any value it does not take. -/
theorem exists_gap {ι : Type*} [Fintype ι] (f : ι → ℝ) (lam : ℝ) :
    ∃ γ > 0, ∀ i, f i ≠ lam → γ ≤ |f i - lam| := by
  classical
  set s := Finset.univ.filter fun i => f i ≠ lam
  by_cases hs : s.Nonempty
  · refine ⟨s.inf' hs fun i => |f i - lam|, ?_, fun i hi => ?_⟩
    · show 0 < _
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
    · exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · refine ⟨1, one_pos, fun i hi => absurd ⟨i, ?_⟩ hs⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩

theorem tendsto_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => Real.exp (-a * t)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)

/-- A function bounded below cannot decrease at a fixed positive linear rate forever. -/
theorem false_of_hasDerivAt_le_neg {f f' : ℝ → ℝ} {T m d : ℝ} (hd : 0 < d)
    (hf : ∀ t, T ≤ t → HasDerivAt f (f' t) t) (hle : ∀ t, T < t → f' t ≤ -d)
    (hm : ∀ t, T ≤ t → m ≤ f t) : False := by
  have hanti : AntitoneOn (fun t => f t + d * t) (Ici T) :=
    antitoneOn_Ici_of_hasDerivAt (f' := fun t => f' t + d)
      (fun t ht => by
        have := (hf t ht).add ((hasDerivAt_id' t).const_mul d)
        convert this using 1; ring)
      (fun t ht => by linarith [hle t ht])
  set t := T + (f T - m) / d + 1
  have hT : T ≤ t := by
    have : 0 ≤ (f T - m) / d := div_nonneg (by linarith [hm T le_rfl]) hd.le
    simp only [t]; linarith
  have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT) hT
  have h2 := hm t hT
  simp only at h1
  have h3 : d * t = d * T + (f T - m) + d := by
    simp only [t]; field_simp
  linarith

omit [FiniteDimensional ℝ E] in
/-- Derivative of the Rayleigh quotient along a curve: `r' = 2⟪Hw − rw, w'⟫/‖w‖²`. -/
theorem hasDerivAt_rayleigh (hH : H.IsSymmetric) {w : ℝ → E} {w' : E} {t : ℝ}
    (hw : HasDerivAt w w' t) (hne : w t ≠ 0) (hHw : HasDerivAt (fun s => H (w s)) (H w') t) :
    HasDerivAt (fun s => rayleigh H (w s))
      (2 * ⟪H (w t) - rayleigh H (w t) • w t, w'⟫ / ‖w t‖ ^ 2) t := by
  have hP := hHw.inner ℝ hw
  have hQ := hw.inner ℝ hw
  have hQ0 : ⟪w t, w t⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have h := hP.div hQ hQ0
  have hfun : (fun s => rayleigh H (w s)) = fun s => ⟪H (w s), w s⟫ / ⟪w s, w s⟫ := by
    funext s; rw [rayleigh, real_inner_self_eq_norm_sq]
  rw [hfun]
  convert h using 1
  have hs : ⟪H w', w t⟫ = ⟪H (w t), w'⟫ := by rw [hH, real_inner_comm]
  rw [hs, real_inner_comm (w t) w', rayleigh, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hn : ‖w t‖ ^ 2 ≠ 0 := by rwa [← real_inner_self_eq_norm_sq]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
/-- Along `w' = −b Hw + g`, the derivative of the Rayleigh quotient splits as
`−2b · residual + 2⟪Hw − rw, g⟫/‖w‖²`. -/
theorem rayleigh_deriv_eq (x g : E) (hx : x ≠ 0) (b : ℝ) :
    2 * ⟪H x - rayleigh H x • x, -b • H x + g⟫ / ‖x‖ ^ 2 =
      -2 * b * residualSq H x + 2 * ⟪H x - rayleigh H x • x, g⟫ / ‖x‖ ^ 2 := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  set y := H x - rayleigh H x • x
  have hyx : ⟪y, x⟫ = 0 := by
    simp only [y, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, rayleigh]
    field_simp; ring
  have hHx : H x = y + rayleigh H x • x := by simp only [y]; abel
  rw [residualSq, hHx, smul_add, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, hyx, real_inner_self_eq_norm_sq, add_sub_cancel_right]
  field_simp
  ring

/-- **Convergence of the Rayleigh quotient.** Let `H` be symmetric and let `w` solve
`w' = −b(t) H w + g(t)` for `t > 0`, with `0 < b₀ ≤ b ≤ b₁`, `‖g‖ ≤ K e^{−at}‖w‖` and `w`
nonvanishing. Let `B' = b + β` with `|β| ≤ K e^{−at}`. Then the Rayleigh quotient of `w`
converges to an eigenvalue `λ` of `H`, and `log ‖w(t)‖ + λ B(t)` converges. -/
theorem exists_eigenvalue_tendsto_log_norm (hH : H.IsSymmetric) {w g : ℝ → E}
    {b β B : ℝ → ℝ} {a K b₀ b₁ : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hb₀ : 0 < b₀)
    (hw : ∀ t, 0 < t → HasDerivAt w (-(b t) • H (w t) + g t) t)
    (hne : ∀ t, 0 < t → w t ≠ 0)
    (hb : ∀ t, 0 < t → b₀ ≤ b t ∧ b t ≤ b₁)
    (hg : ∀ t, 0 < t → ‖g t‖ ≤ K * Real.exp (-a * t) * ‖w t‖)
    (hB : ∀ t, 0 < t → HasDerivAt B (b t + β t) t)
    (hβ : ∀ t, 0 < t → |β t| ≤ K * Real.exp (-a * t)) :
    ∃ lam, Module.End.HasEigenvalue H lam ∧
      Tendsto (fun t => rayleigh H (w t)) atTop (𝓝 lam) ∧
      ∃ L, Tendsto (fun t => Real.log ‖w t‖ + lam * B t) atTop (𝓝 L) := by
  -- the operator bound
  set HL := LinearMap.toContinuousLinearMap H
  set M := ‖HL‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM : ∀ x, ‖H x‖ ≤ M * ‖x‖ := fun x => HL.le_opNorm x
  have hr_abs : ∀ x, |rayleigh H x| ≤ M := by
    intro x
    by_cases hx : x = 0
    · simp [rayleigh, hx, hM0]
    have hn : 0 < ‖x‖ ^ 2 := by positivity
    rw [rayleigh, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    calc |⟪H x, x⟫| ≤ ‖H x‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ M * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
      _ = M * ‖x‖ ^ 2 := by ring
  have hres : ∀ x, ‖H x - rayleigh H x • x‖ ≤ 2 * M * ‖x‖ := by
    intro x
    calc ‖H x - rayleigh H x • x‖ ≤ ‖H x‖ + ‖rayleigh H x • x‖ := norm_sub_le _ _
      _ ≤ M * ‖x‖ + M * ‖x‖ := by
          refine add_le_add (hM x) ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hr_abs x) (norm_nonneg _)
      _ = 2 * M * ‖x‖ := by ring
  have hHw : ∀ t, 0 < t →
      HasDerivAt (fun s => H (w s)) (H (-(b t) • H (w t) + g t)) t := fun t ht =>
    HL.hasFDerivAt.comp_hasDerivAt t (hw t ht)
  -- the Rayleigh quotient and its nonincreasing modification `R`
  set r : ℝ → ℝ := fun t => rayleigh H (w t)
  set V : ℝ → ℝ := fun t => residualSq H (w t)
  set r' : ℝ → ℝ := fun t =>
    -2 * b t * V t + 2 * ⟪H (w t) - rayleigh H (w t) • w t, g t⟫ / ‖w t‖ ^ 2
  have hr : ∀ t, 0 < t → HasDerivAt r (r' t) t := by
    intro t ht
    have h := hasDerivAt_rayleigh hH (hw t ht) (hne t ht) (hHw t ht)
    rwa [rayleigh_deriv_eq _ _ (hne t ht)] at h
  have hr'le : ∀ t, 0 < t → r' t ≤ -2 * b₀ * V t + 4 * M * K * Real.exp (-a * t) := by
    intro t ht
    have hn : 0 < ‖w t‖ ^ 2 := by have := norm_pos_iff.mpr (hne t ht); positivity
    have hV := residualSq_nonneg (H := H) (w t)
    have h1 : 2 * ⟪H (w t) - rayleigh H (w t) • w t, g t⟫ / ‖w t‖ ^ 2 ≤
        4 * M * K * Real.exp (-a * t) := by
      rw [div_le_iff₀ hn]
      have := real_inner_le_norm (H (w t) - rayleigh H (w t) • w t) (g t)
      have h2 := hres (w t)
      have h3 := hg t ht
      have h4 : ‖H (w t) - rayleigh H (w t) • w t‖ * ‖g t‖ ≤
          2 * M * ‖w t‖ * (K * Real.exp (-a * t) * ‖w t‖) :=
        mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
      nlinarith
    simp only [r']
    nlinarith [(hb t ht).1]
  set c₁ := 4 * M * K / a
  set R : ℝ → ℝ := fun t => r t + c₁ * Real.exp (-a * t)
  have hR : ∀ t, 0 < t → HasDerivAt R (r' t + -(a * c₁) * Real.exp (-a * t)) t :=
    fun t ht => (hr t ht).add (hasDerivAt_mul_exp c₁ a t)
  have hac : a * c₁ = 4 * M * K := by simp only [c₁]; field_simp
  have hR'le : ∀ t, 0 < t → r' t + -(a * c₁) * Real.exp (-a * t) ≤ -2 * b₀ * V t := by
    intro t ht; rw [hac]; linarith [hr'le t ht]
  have hc₁ : 0 ≤ c₁ := by positivity
  have hRlow : ∀ t, -M ≤ R t := by
    intro t
    have := (abs_le.mp (hr_abs (w t))).1
    have : 0 ≤ c₁ * Real.exp (-a * t) := by positivity
    simp only [R, r]; linarith
  have hRanti : AntitoneOn R (Ici 1) :=
    antitoneOn_Ici_of_hasDerivAt (fun t ht => hR t (by linarith)) (fun t ht => by
      have := hR'le t (by linarith)
      have := residualSq_nonneg (H := H) (w t)
      nlinarith)
  obtain ⟨lam, hRlim⟩ := exists_tendsto_of_antitoneOn hRanti (fun t _ => hRlow t)
  have hexp := tendsto_exp_neg_mul ha
  have hrlim : Tendsto r atTop (𝓝 lam) := by
    have h := hRlim.sub (hexp.const_mul c₁)
    rw [mul_zero, sub_zero] at h
    refine h.congr fun t => ?_
    simp only [R]; ring
  -- spectral data
  set μ := hH.eigenvalues rfl
  -- the limit is an eigenvalue
  have heig : ∃ i, μ i = lam := by
    by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ, hδ'⟩ := exists_gap μ lam
    have hev : ∀ᶠ t in atTop, |r t - lam| ≤ δ / 2 := by
      have := (Metric.tendsto_nhds.mp hrlim) (δ / 2) (by positivity)
      filter_upwards [this] with t ht
      rw [Real.dist_eq] at ht; exact ht.le
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    set T' := max T 1
    have hVlow : ∀ t, T' < t → δ ^ 2 / 4 ≤ V t := by
      intro t ht
      have ht0 : 0 < t := by linarith [le_max_right T 1]
      have hrt := hT t (by linarith [le_max_left T 1])
      have hn : 0 < ‖w t‖ ^ 2 := by have := norm_pos_iff.mpr (hne t ht0); positivity
      have hall : ∀ i, δ ^ 2 / 4 ≤ (μ i - rayleigh H (w t)) ^ 2 := by
        intro i
        have h1 := hδ' i (hcon i)
        have h2 : δ / 2 ≤ |μ i - rayleigh H (w t)| := by
          have := abs_sub_abs_le_abs_sub (μ i - lam) (rayleigh H (w t) - lam)
          rw [show μ i - lam - (rayleigh H (w t) - lam) = μ i - rayleigh H (w t) by ring]
            at this
          simp only [r] at hrt
          linarith
        rw [← sq_abs (μ i - _)]
        nlinarith
      have := mul_norm_sq_le_of_forall hH hall (w t)
      simp only [V, residualSq]
      rw [le_div_iff₀ hn]; linarith
    refine false_of_hasDerivAt_le_neg (d := 2 * b₀ * (δ ^ 2 / 4)) (by positivity)
      (T := T') (fun t ht => hR t (by linarith [le_max_right T 1]))
      (fun t ht => ?_) (fun t _ => hRlow t)
    have h1 := hR'le t (by linarith [le_max_right T 1])
    have h2 := hVlow t ht
    nlinarith
  obtain ⟨i₀, hi₀⟩ := heig
  have hlamEig : Module.End.HasEigenvalue H lam := hi₀ ▸ hH.hasEigenvalue_eigenvalues rfl i₀
  refine ⟨lam, hlamEig, hrlim, ?_⟩
  -- the gap and the bound `|r − λ| ≤ (4/γ) V`
  obtain ⟨γ, hγ, hγ'⟩ := exists_gap μ lam
  have hev : ∀ᶠ t in atTop, |r t - lam| ≤ γ / 2 := by
    have := (Metric.tendsto_nhds.mp hrlim) (γ / 2) (by positivity)
    filter_upwards [this] with t ht
    rw [Real.dist_eq] at ht; exact ht.le
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  set T := max T₀ 1
  have hT1 : 1 ≤ T := le_max_right _ _
  have hrV : ∀ t, T ≤ t → |r t - lam| ≤ 4 / γ * V t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hn : 0 < ‖w t‖ ^ 2 := by have := norm_pos_iff.mpr (hne t ht0); positivity
    have h := abs_inner_sub_le hH hγ hγ' (hT₀ t (le_trans (le_max_left _ _) ht)) (w t)
    have he : r t - lam = (⟪H (w t), w t⟫ - lam * ‖w t‖ ^ 2) / ‖w t‖ ^ 2 := by
      simp only [r, rayleigh]; rw [sub_div, mul_div_cancel_right₀ _ hn.ne']
    rw [he, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    simp only [V, residualSq]
    rw [mul_div_assoc', div_mul_cancel₀ _ hn.ne']
    exact h
  -- the logarithm of the norm
  set L : ℝ → ℝ := fun t => Real.log ‖w t‖ + lam * B t
  set L' : ℝ → ℝ := fun t =>
    -(b t) * (r t - lam) + ⟪w t, g t⟫ / ‖w t‖ ^ 2 + lam * β t
  have hL : ∀ t, 0 < t → HasDerivAt L (L' t) t := by
    intro t ht
    have hQ := (hw t ht).inner ℝ (hw t ht)
    have hQ0 : ⟪w t, w t⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne t ht))
    have hlog := (hQ.log hQ0).const_mul (1 / 2 : ℝ)
    have hfun : (fun s => 1 / 2 * Real.log ⟪w s, w s⟫) = fun s => Real.log ‖w s‖ := by
      funext s; rw [real_inner_self_eq_norm_sq, Real.log_pow]; push_cast; ring
    rw [hfun] at hlog
    have h := hlog.add ((hB t ht).const_mul lam)
    convert h using 1
    have hn : ‖w t‖ ^ 2 ≠ 0 := by rwa [← real_inner_self_eq_norm_sq]
    simp only [L', r, rayleigh]
    rw [real_inner_comm (w t) (-(b t) • H (w t) + g t), inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (H (w t)) (w t)]
    field_simp
    ring
  set M₂ := b₁ * (4 / γ) / (2 * b₀)
  set c₃ := K * (1 + |lam|)
  have hb₁ : 0 ≤ b₁ := by linarith [(hb 1 one_pos).1, (hb 1 one_pos).2]
  have hM₂ : 0 ≤ M₂ := by positivity
  have hc₃ : 0 ≤ c₃ := by positivity
  have hL'le : ∀ t, T ≤ t →
      |L' t| ≤ M₂ * -(r' t + -(a * c₁) * Real.exp (-a * t)) + c₃ * Real.exp (-a * t) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hn : 0 < ‖w t‖ ^ 2 := by have := norm_pos_iff.mpr (hne t ht0); positivity
    have he : 0 < Real.exp (-a * t) := Real.exp_pos _
    have h1 : |⟪w t, g t⟫ / ‖w t‖ ^ 2| ≤ K * Real.exp (-a * t) := by
      rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
      calc |⟪w t, g t⟫| ≤ ‖w t‖ * ‖g t‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖w t‖ * (K * Real.exp (-a * t) * ‖w t‖) :=
            mul_le_mul_of_nonneg_left (hg t ht0) (norm_nonneg _)
        _ = K * Real.exp (-a * t) * ‖w t‖ ^ 2 := by ring
    have h2 : |lam * β t| ≤ |lam| * (K * Real.exp (-a * t)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hβ t ht0) (abs_nonneg _)
    have h3 : |-(b t) * (r t - lam)| ≤ b₁ * (4 / γ * V t) := by
      rw [abs_mul, abs_neg, abs_of_pos (by linarith [(hb t ht0).1])]
      exact mul_le_mul (hb t ht0).2 (hrV t ht) (abs_nonneg _) hb₁
    have h4 : 2 * b₀ * V t ≤ -(r' t + -(a * c₁) * Real.exp (-a * t)) := by
      linarith [hR'le t ht0]
    have h5 : b₁ * (4 / γ * V t) ≤ M₂ * -(r' t + -(a * c₁) * Real.exp (-a * t)) := by
      have : b₁ * (4 / γ * V t) = M₂ * (2 * b₀ * V t) := by
        simp only [M₂]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h4 hM₂
    calc |L' t| ≤ |-(b t) * (r t - lam)| + |⟪w t, g t⟫ / ‖w t‖ ^ 2| + |lam * β t| :=
          abs_add_three _ _ _
      _ ≤ _ := by simp only [c₃]; nlinarith [abs_nonneg lam]
  -- two monotone envelopes
  set c₄ := c₃ / a
  have hac₄ : a * c₄ = c₃ := by simp only [c₄]; field_simp
  set F : ℝ → ℝ := fun t => L t + M₂ * R t + c₄ * Real.exp (-a * t)
  set G : ℝ → ℝ := fun t => L t - M₂ * R t - c₄ * Real.exp (-a * t)
  have hFanti : AntitoneOn F (Ici T) := by
    refine antitoneOn_Ici_of_hasDerivAt (fun t ht => (((hL t (by linarith)).add
      ((hR t (by linarith)).const_mul M₂)).add (hasDerivAt_mul_exp c₄ a t))) ?_
    intro t ht
    have h := (abs_le.mp (hL'le t ht.le)).2
    rw [hac₄]; linarith
  have hGmono : MonotoneOn G (Ici T) := by
    refine monotoneOn_Ici_of_hasDerivAt (fun t ht => (((hL t (by linarith)).sub
      ((hR t (by linarith)).const_mul M₂)).sub (hasDerivAt_mul_exp c₄ a t))) ?_
    intro t ht
    have h := (abs_le.mp (hL'le t ht.le)).1
    rw [hac₄]; linarith
  have hc₄ : 0 ≤ c₄ := by positivity
  have hFlow : ∀ t, T ≤ t → G T - 2 * M₂ * M ≤ F t := by
    intro t ht
    have h1 := hGmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have h2 := hRlow t
    have h3 : 0 ≤ c₄ * Real.exp (-a * t) := by positivity
    simp only [F, G] at h1 ⊢
    nlinarith
  obtain ⟨l, hFlim⟩ := exists_tendsto_of_antitoneOn hFanti hFlow
  refine ⟨l - M₂ * lam - c₄ * 0, ?_⟩
  have h := (hFlim.sub (hRlim.const_mul M₂)).sub (hexp.const_mul c₄)
  refine h.congr fun t => ?_
  simp only [F]; ring

/-- **Backward uniqueness in Grönwall form.** If `w' = −b(t) H w + g(t)` on `[0, ∞)` with
`|b| ≤ b₁` and `‖g‖ ≤ K‖w‖`, then `‖w(t)‖² ≥ ‖w(0)‖² e^{−ct}`; in particular `w(0) ≠ 0` gives
`w(t) ≠ 0` for every `t ≥ 0`. -/
theorem ne_zero_of_hasDerivWithinAt {w g : ℝ → E} {b : ℝ → ℝ} {b₁ K : ℝ}
    (hw : ∀ t, 0 ≤ t → HasDerivWithinAt w (-(b t) • H (w t) + g t) (Ici 0) t)
    (hb : ∀ t, 0 ≤ t → |b t| ≤ b₁) (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ K * ‖w t‖) (h0 : w 0 ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : w t ≠ 0 := by
  set HL := LinearMap.toContinuousLinearMap H
  set M := ‖HL‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM : ∀ x, ‖H x‖ ≤ M * ‖x‖ := fun x => HL.le_opNorm x
  set c := 2 * (b₁ * M + K)
  have hφ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r => -⟪w r, w r⟫)
      (-(⟪w s, -(b s) • H (w s) + g s⟫ + ⟪-(b s) • H (w s) + g s, w s⟫)) (Ici 0) s :=
    fun s hs => ((hw s hs).inner ℝ (hw s hs)).neg
  have hle : ∀ s ∈ Ici (0 : ℝ),
      -(⟪w s, -(b s) • H (w s) + g s⟫ + ⟪-(b s) • H (w s) + g s, w s⟫) ≤
        -c * -⟪w s, w s⟫ := by
    intro s hs
    have hs' : (0 : ℝ) ≤ s := hs
    rw [real_inner_comm (w s) (-(b s) • H (w s) + g s), real_inner_self_eq_norm_sq]
    have h1 : ‖-(b s) • H (w s) + g s‖ ≤ (b₁ * M + K) * ‖w s‖ := by
      calc ‖-(b s) • H (w s) + g s‖ ≤ ‖-(b s) • H (w s)‖ + ‖g s‖ := norm_add_le _ _
        _ ≤ b₁ * (M * ‖w s‖) + K * ‖w s‖ := by
            refine add_le_add ?_ (hg s hs')
            rw [norm_smul, Real.norm_eq_abs, abs_neg]
            exact mul_le_mul (hb s hs') (hM _) (norm_nonneg _)
              ((abs_nonneg _).trans (hb s hs'))
        _ = (b₁ * M + K) * ‖w s‖ := by ring
    have h2 := abs_real_inner_le_norm (w s) (-(b s) • H (w s) + g s)
    have h3 := (abs_le.mp h2).1
    have h4 : ‖w s‖ * ‖-(b s) • H (w s) + g s‖ ≤ ‖w s‖ * ((b₁ * M + K) * ‖w s‖) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    simp only [c]
    nlinarith
  have h := ODE.le_mul_exp_of_hasDerivWithinAt_le hφ hle ht
  have hpos : 0 < ⟪w 0, w 0⟫ := real_inner_self_pos.mpr h0
  intro hwt
  rw [hwt, inner_zero_left, neg_zero] at h
  have : 0 < ⟪w 0, w 0⟫ * Real.exp (-c * t) := mul_pos hpos (Real.exp_pos _)
  linarith

end

end CubicRigidity.Rates
