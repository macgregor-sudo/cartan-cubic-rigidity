module

public import CubicRigidity.Flow.RoundFlow.Identities
public import CubicRigidity.Floor.Axial
public import ThirteenPlanes.Nonharmonic.Classification

/-!
# Persistence of spherical energy along the one-loop flow

Let `κ ≠ 0` be a symmetric cubic on a real inner product space `V` of dimension `n ≥ 3` whose
energy `V_κ(x) = ‖κ(x,x)‖²/8` is constant on the unit sphere, i.e. `‖κ(x,x)‖² = c‖x‖⁴`.
Along the one-loop flow `κ̇ = F(κ)` (`rescaledField` of cartan-cubic-planes) the derivative of `V_κ(x)` is
`¼⟪κ(x,x), F(κ)(x,x)⟫` (`Solves.hasDerivWithinAt_energy`).

## Main results

* `round_flow` (Proposition 6.1): the derivative of the energy is constant on the
  unit sphere iff `h(κ) = 0` iff `κ` lies in the Cartan cone; in that case every forward
  solution from `κ` stays on the open ray `ℝ_{>0} κ`.
* `energyLogDeriv_axialCubic` (Remark 6.2): for the axial cubic
  `f(x) = x₁³ − 3x₁ Σ_{j>1} x_j²` scaled by `a`, the logarithmic derivative of the energy at a
  unit vector is `1 − ½(n+10)a² + (n−2)a²(4z² − 2z − ½)`, `z = x₁²`.
* `isMaxOn_energyLogDeriv_axialCubic`, `isMinOn_energyLogDeriv_axialCubic`,
  `energyLogDeriv_axialCubic_spread`: its maximum at `z = 1` exceeds its minimum at `z = 1/4`
  by `9(n−2)a²/4`.

The non-harmonic case of Proposition 6.1 is reduced to the axial cubic by the nonharmonic
alternative of Tkachev's classification of eikonal cubics (Tkachev 2010, arXiv:1001.2387,
Theorem 1.1), proved in cartan-cubic-planes as `ThirteenPlanes.ClosedBlocks.tkachevNonharmonic`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set Module Metric

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements
open RoundFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The energy derivative -/

/-- Evaluation of the vector square at a fixed point, as a linear map in the cubic. -/
def squareMapAt (x : V) : SymmetricCubic V →ₗ[ℝ] V where
  toFun T := T.squareMap x
  map_add' T S := squareMap_add T S x
  map_smul' t T := squareMap_smul t T x

/-- **The energy derivative along the flow.** Along a forward solution, the energy
`V_κ(x) = ‖κ(x,x)‖²/8` at a fixed `x` has derivative `¼⟪κ(x,x), F(κ)(x,x)⟫`. -/
theorem Solves.hasDerivWithinAt_energy {κ₀ : SymmetricCubic V} {u : ℝ → SymmetricCubic V}
    (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) (x : V) :
    HasDerivWithinAt (fun t => energy (u t) x)
      (⟪(u s).squareMap x, (rescaledField (u s)).squareMap x⟫ / 4) (Ici 0) s := by
  let ℓ := LinearMap.toContinuousLinearMap (squareMapAt (V := V) x)
  have h1 : HasDerivWithinAt (fun t => ℓ (u t)) (ℓ (rescaledField (u s))) (Ici 0) s :=
    ℓ.hasFDerivAt.comp_hasDerivWithinAt s (hu.2 s hs)
  have h2 := (h1.norm_sq).div_const 8
  have hℓ : ∀ T, ℓ T = T.squareMap x := fun T => rfl
  simp only [hℓ] at h2
  exact h2.congr_deriv (by ring)

/-- The logarithmic derivative `d/ds log V_κ(x) = 2⟪κ(x,x), F(κ)(x,x)⟫ / ‖κ(x,x)‖²` of the
energy along the one-loop field (Remark 6.2). -/
def energyLogDeriv (κ : SymmetricCubic V) (x : V) : ℝ :=
  2 * ⟪κ.squareMap x, (rescaledField κ).squareMap x⟫ / ‖κ.squareMap x‖ ^ 2

/-! ### The axial cubic -/

omit [FiniteDimensional ℝ V] in
/-- The axial cubic of a unit vector has `‖T(x,x)‖² = ‖x‖⁴`. -/
theorem isRound_axialCubic {e : V} (he : ‖e‖ = 1) : IsRound (axialCubic e) 1 :=
  ⟨one_pos, fun x => by rw [norm_squareMap_axialCubic he, one_mul]⟩

/-- The energy derivative of the scaled axial cubic `a f_n` at a unit vector `x`, with
`z = ⟪e,x⟫²`: `⟪κ(x,x), F(κ)(x,x)⟫ = (a²/2)(1 − ½(n+10)a² + (n−2)a²(4z² − 2z − ½))`. -/
theorem inner_squareMap_rescaledField_axialCubic {e : V} (he : ‖e‖ = 1) {a : ℝ} (ha : a ≠ 0)
    {x : V} (hx : ‖x‖ = 1) :
    ⟪(a • axialCubic e).squareMap x, (rescaledField (a • axialCubic e)).squareMap x⟫ =
      a ^ 2 / 2 * (1 - ((finrank ℝ V : ℝ) + 10) / 2 * a ^ 2 +
        ((finrank ℝ V : ℝ) - 2) * a ^ 2 * (4 * (⟪e, x⟫ ^ 2) ^ 2 - 2 * ⟪e, x⟫ ^ 2 - 1 / 2)) := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hr := isRound_smul (isRound_axialCubic he) ha
  rw [inner_squareMap_rescaledField_of_round hr, trVector_smul, trVector_axialCubic he,
    cubicForm_smul, cubicForm_axialCubic, squareMap_smul, squareMap_axialCubic, hx]
  simp only [inner_smul_left, inner_smul_right, inner_sub_right, hee, RCLike.conj_to_real,
    real_inner_comm x e]
  ring

/-- **Remark 6.2.** For the scaled axial cubic `a f_n` (axis `e`, `a ≠ 0`) and a unit
vector `x`, with `z = ⟪e,x⟫²`, the logarithmic derivative of the energy is
`1 − ½(n+10)a² + (n−2)a²(4z² − 2z − ½)`. -/
theorem energyLogDeriv_axialCubic {e : V} (he : ‖e‖ = 1) {a : ℝ} (ha : a ≠ 0) {x : V}
    (hx : ‖x‖ = 1) :
    energyLogDeriv (a • axialCubic e) x =
      1 - ((finrank ℝ V : ℝ) + 10) / 2 * a ^ 2 +
        ((finrank ℝ V : ℝ) - 2) * a ^ 2 * (4 * (⟪e, x⟫ ^ 2) ^ 2 - 2 * ⟪e, x⟫ ^ 2 - 1 / 2) := by
  have hn : ‖(a • axialCubic e).squareMap x‖ ^ 2 = a ^ 2 := by
    rw [(isRound_smul (isRound_axialCubic he) ha).square_norm, hx]; ring
  rw [energyLogDeriv, inner_squareMap_rescaledField_axialCubic he ha hx, hn]
  field_simp

omit [FiniteDimensional ℝ V] in
/-- `⟪e,x⟫² ≤ 1` for unit vectors. -/
theorem inner_sq_le_one {e x : V} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) : ⟪e, x⟫ ^ 2 ≤ 1 := by
  have h := abs_real_inner_le_norm e x
  rw [he, hx, one_mul] at h
  have h0 := abs_nonneg ⟪e, x⟫
  calc ⟪e, x⟫ ^ 2 = |⟪e, x⟫| ^ 2 := (sq_abs _).symm
    _ ≤ 1 := by nlinarith

/-- **Remark 6.2, maximum.** For `n ≥ 2` the logarithmic derivative of the energy of
`a f_n` on the unit sphere is largest at the axis (`z = 1`). -/
theorem isMaxOn_energyLogDeriv_axialCubic (hn : 2 ≤ finrank ℝ V) {e : V} (he : ‖e‖ = 1)
    {a : ℝ} (ha : a ≠ 0) : IsMaxOn (energyLogDeriv (a • axialCubic e)) (sphere 0 1) e := by
  intro x hx
  have hx1 : ‖x‖ = 1 := by simpa using hx
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  show _ ≤ _
  rw [energyLogDeriv_axialCubic he ha hx1, energyLogDeriv_axialCubic he ha he, hee]
  have hz := inner_sq_le_one he hx1
  have hz0 := sq_nonneg ⟪e, x⟫
  have hn' : (0 : ℝ) ≤ (finrank ℝ V : ℝ) - 2 := by
    have : (2 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
    linarith
  have hk : 0 ≤ ((finrank ℝ V : ℝ) - 2) * a ^ 2 := mul_nonneg hn' (sq_nonneg a)
  have hp : 0 ≤ 2 * (1 - ⟪e, x⟫ ^ 2) * (1 + 2 * ⟪e, x⟫ ^ 2) := by
    apply mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  nlinarith [mul_nonneg hk hp]

/-- **Remark 6.2, minimum.** For `n ≥ 2` the logarithmic derivative of the energy of
`a f_n` on the unit sphere is smallest where `z = ⟪e,x⟫² = 1/4`. -/
theorem isMinOn_energyLogDeriv_axialCubic (hn : 2 ≤ finrank ℝ V) {e : V} (he : ‖e‖ = 1)
    {a : ℝ} (ha : a ≠ 0) {x₀ : V} (hx₀ : ‖x₀‖ = 1) (hz₀ : ⟪e, x₀⟫ ^ 2 = 1 / 4) :
    IsMinOn (energyLogDeriv (a • axialCubic e)) (sphere 0 1) x₀ := by
  intro x hx
  have hx1 : ‖x‖ = 1 := by simpa using hx
  show _ ≤ _
  rw [energyLogDeriv_axialCubic he ha hx1, energyLogDeriv_axialCubic he ha hx₀, hz₀]
  have hn' : (0 : ℝ) ≤ (finrank ℝ V : ℝ) - 2 := by
    have : (2 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
    linarith
  have hk : 0 ≤ ((finrank ℝ V : ℝ) - 2) * a ^ 2 := mul_nonneg hn' (sq_nonneg a)
  nlinarith [mul_nonneg hk (sq_nonneg (⟪e, x⟫ ^ 2 - 1 / 4))]

/-- **Remark 6.2, spread.** The maximum of the logarithmic derivative (at `z = 1`)
exceeds its value at `z = 1/4` by `9(n−2)a²/4`. -/
theorem energyLogDeriv_axialCubic_spread {e : V} (he : ‖e‖ = 1) {a : ℝ} (ha : a ≠ 0) {x₀ : V}
    (hx₀ : ‖x₀‖ = 1) (hz₀ : ⟪e, x₀⟫ ^ 2 = 1 / 4) :
    energyLogDeriv (a • axialCubic e) e - energyLogDeriv (a • axialCubic e) x₀ =
      9 * ((finrank ℝ V : ℝ) - 2) * a ^ 2 / 4 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [energyLogDeriv_axialCubic he ha he, energyLogDeriv_axialCubic he ha hx₀, hee, hz₀]
  ring

/-- In dimension `n ≥ 2`, a unit vector `e` has a unit vector orthogonal to it. -/
theorem roundFlow_exists_unit_inner_eq_zero (hn : 2 ≤ finrank ℝ V) {e : V} (he : ‖e‖ = 1) :
    ∃ w : V, ‖w‖ = 1 ∧ ⟪e, w⟫ = 0 := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  rw [finrank_span_singleton he0] at hsum
  have hne : (ℝ ∙ e)ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · rw [inner_smul_right, (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hv, mul_zero]

/-- In dimension `n ≥ 2` the level `z = ⟪e,x⟫² = 1/4` of Remark 6.2 is attained on the
unit sphere. -/
theorem exists_unit_inner_sq_eq_quarter (hn : 2 ≤ finrank ℝ V) {e : V} (he : ‖e‖ = 1) :
    ∃ x₀ : V, ‖x₀‖ = 1 ∧ ⟪e, x₀⟫ ^ 2 = 1 / 4 := by
  obtain ⟨w, hw, hew⟩ := roundFlow_exists_unit_inner_eq_zero hn he
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨(1 / 2 : ℝ) • e + (Real.sqrt 3 / 2) • w, ?_, ?_⟩
  · have : ‖(1 / 2 : ℝ) • e + (Real.sqrt 3 / 2) • w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hee, hww, hew, real_inner_comm e w]
      nlinarith [h3]
    have h0 := norm_nonneg ((1 / 2 : ℝ) • e + (Real.sqrt 3 / 2) • w)
    nlinarith
  · simp only [inner_add_right, inner_smul_right, hee, hew]
    norm_num

/-! ### Proposition 6.1 -/

/-- The trace vector of a member of the Cartan cone vanishes. -/
theorem trVector_eq_zero_of_mem_cone {κ : SymmetricCubic V} (hκ : κ ∈ cone V) :
    κ.trVector = 0 := by
  rcases hκ with rfl | ⟨t, C, hC, rfl⟩
  · apply ext_inner_right ℝ
    intro x
    rw [inner_trVector]
    simp
  · rw [trVector_smul, trVector_eq_zero_of_mem_orbit hC, smul_zero]

/-- **Proposition 6.1.** Let `n ≥ 3` and `κ ≠ 0` with energy constant on the unit
sphere, `‖κ(x,x)‖² = c‖x‖⁴`. Then the following are equivalent: (1) the derivative
`¼⟪κ(x,x), F(κ)(x,x)⟫` of the energy along the one-loop flow is constant on the unit sphere;
(2) `h(κ) = 0`; (3) `κ` lies in the Cartan cone. In this case every forward solution from `κ`
stays on the open ray `ℝ_{>0} κ` (of Cartan cubics). -/
theorem round_flow (hn : 3 ≤ finrank ℝ V) {κ : SymmetricCubic V} (hκ : κ ≠ 0) {c : ℝ}
    (hc : ∀ x : V, ‖κ.squareMap x‖ ^ 2 = c * ‖x‖ ^ 4) :
    ((∃ d : ℝ, ∀ x : V, ‖x‖ = 1 → ⟪κ.squareMap x, (rescaledField κ).squareMap x⟫ = d) ↔
        κ.trVector = 0) ∧
      (κ.trVector = 0 ↔ κ ∈ cone V) ∧
      (κ ∈ cone V → ∀ u : ℝ → SymmetricCubic V, Solves κ u →
        ∀ s : ℝ, 0 ≤ s → ∃ p : ℝ, 0 < p ∧ u s = p • κ) := by
  have hr : IsRound κ c := isRound_of_ne_zero hκ hc
  have h23 : κ.trVector = 0 ↔ κ ∈ cone V :=
    ⟨fun h0 => mem_cone_of_eikonal hn ((traceFree_iff_trVector_eq_zero κ).2 h0) hr.positive hc,
      trVector_eq_zero_of_mem_cone⟩
  refine ⟨⟨fun ⟨d, hd⟩ => ?_, fun h0 => ?_⟩, h23, fun hcone u hu s hs => ?_⟩
  · -- (1) ⇒ (2): otherwise `κ` is a multiple of the axial cubic (Tkachev), whose energy
    -- derivative differs between the axis and an orthogonal unit vector.
    by_contra hne
    have htf : ¬ κ.TraceFree := fun h => hne ((traceFree_iff_trVector_eq_zero κ).1 h)
    obtain ⟨-, e, he, hform⟩ := ClosedBlocks.tkachevNonharmonic κ c hr htf
    set a := Real.sqrt c
    have ha : a ≠ 0 := (Real.sqrt_pos.mpr hr.positive).ne'
    have hκa : κ = a • axialCubic e := by
      apply cubic_ext
      intro x
      have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
      have hnorm : ‖x - ⟪x, e⟫ • e‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, e⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hee, real_inner_comm e x]
        ring
      rw [cubicForm_smul, cubicForm_axialCubic, cubicForm, hform x]
      rw [hnorm, real_inner_comm x e]
      ring
    obtain ⟨w, hw, hew⟩ := roundFlow_exists_unit_inner_eq_zero (by omega) he
    have hde := hd e he
    have hdw := hd w hw
    rw [hκa, inner_squareMap_rescaledField_axialCubic he ha he] at hde
    rw [hκa, inner_squareMap_rescaledField_axialCubic he ha hw, hew] at hdw
    have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    rw [hee] at hde
    have hn3 : (3 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
    have hdiff : a ^ 4 * ((finrank ℝ V : ℝ) - 2) = 0 := by linear_combination hde - hdw
    have : a ^ 4 * ((finrank ℝ V : ℝ) - 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 ha) (by linarith)
    exact this hdiff
  · -- (2) ⇒ (1): the field is radial, `F(κ) = λκ`.
    refine ⟨(1 / 2 - c * ((finrank ℝ V : ℝ) + 10) / 4) * c, fun x hx => ?_⟩
    rw [rescaledField_eq_smul_of_round hr h0, squareMap_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, hc, hx]
    ring
  · -- The ray: `F(κ)` is a multiple of `κ`.
    have h0 := h23.2 hcone
    have hF : rescaledField κ ∈ ℝ ∙ κ := by
      rw [rescaledField_eq_smul_of_round hr h0]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self κ)
    exact RoundFlow.Solves.exists_pos_smul hκ hF hu hs

end

end CubicRigidity
