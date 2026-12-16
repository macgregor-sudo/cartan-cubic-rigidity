module

public import CubicRigidity.Flow.Shape.Homogeneity

/-!
# The shape and strength equations along the one-loop flow (paper, Lemma 6.9)

Let `u` solve the one-loop flow `u' = rescaledField u = −∇A(u)` from `κ₀ ≠ 0`, and write
`u = ρ • κ̂` with `ρ² = strengthSq u = ‖u‖²/N` and `κ̂ = shape u`, `‖κ̂‖² = N`. In the original
time `s` (derivatives within `[0, ∞)`):

* `Solves.hasDerivWithinAt_strengthSq`: `(ρ²)˙ = ρ² (1 − (k⁻² + 6X/N) ρ²)`;
* `Solves.hasDerivWithinAt_shape`: `κ̂˙ = ρ² · (−(3/4)∇_S X(κ̂))`;
* `Solves.hasDerivWithinAt_X`: `X˙ = −(3/4) ρ² ‖∇_S X(κ̂)‖²`.

Dividing by `ρ² = dτ/ds` gives (6.6) in the time `τ`. Consequences: `X` is nonnegative and
antitone along the flow (`Solves.antitoneOn_X`), and `ρ²` stays between explicit positive
bounds (`Solves.le_strengthSq`, `Solves.strengthSq_le`):
`min(ρ₀², 1/(k⁻² + 6X(κ₀)/N)) ≤ ρ²(s) ≤ max(ρ₀², k²)`.

The bounds follow the printed comparison argument: the radial coefficient `k⁻² + 6X/N` lies
between `k⁻²` and `k⁻² + 6X(κ₀)/N`; here the comparison is run on `1/ρ²`, which solves the
linear equation `(1/ρ²)˙ = (k⁻² + 6X/N) − 1/ρ²`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A scalar consequence of exponential decay: if `φ(s) ≤ φ(0) e^{−s}` with `s ≥ 0`, then
`φ(s) ≤ max φ(0) 0`. -/
theorem le_max_zero_of_le_mul_exp {a b s : ℝ} (hs : 0 ≤ s) (h : b ≤ a * Real.exp (-1 * s)) :
    b ≤ max a 0 := by
  have he : Real.exp (-1 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he0 : 0 < Real.exp (-1 * s) := Real.exp_pos _
  rcases le_total 0 a with ha | ha
  · exact h.trans ((mul_le_of_le_one_right ha he).trans (le_max_left _ _))
  · exact h.trans ((mul_nonpos_of_nonpos_of_nonneg ha he0.le).trans (le_max_right _ _))

namespace Solves

variable {κ₀ : SymmetricCubic V} {u : ℝ → SymmetricCubic V}

/-- `d/ds ‖u‖² = ‖u‖² − 8A₄(u)`, by the radial identity. -/
theorem hasDerivWithinAt_norm_sq (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => ‖u t‖ ^ 2) (‖u s‖ ^ 2 - 8 * A4 (u s)) (Ici 0) s := by
  have h := ODE.Solves.hasDerivWithinAt_norm_sq hu hs
  rw [inner_rescaledField_self] at h
  convert h using 1
  ring

/-- **The radial equation** (paper, equation (6.6), third equation, in the time `s`):
`d/ds ρ² = ρ² (1 − (k⁻² + 6X/N) ρ²)` with `ρ² = ‖u‖²/N`. Dividing by `dτ/ds = ρ²` gives
`(ρ²)' = 1 − (k⁻² + 6X/N) ρ²`. -/
theorem hasDerivWithinAt_strengthSq (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => strengthSq (u t))
      (strengthSq (u s) * (1 - ((kSq (Module.finrank ℝ V))⁻¹ +
        6 * X (u s) / N (Module.finrank ℝ V)) * strengthSq (u s))) (Ici 0) s := by
  have hne := hu.ne_zero hκ₀ hs
  have ha : ‖u s‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hN := (N_pos_of_ne_zero hne).ne'
  have h : HasDerivWithinAt (fun t => strengthSq (u t)) _ (Ici 0) s :=
    (hu.hasDerivWithinAt_norm_sq hs).div_const (N (Module.finrank ℝ V))
  refine h.congr_deriv ?_
  rw [strengthSq, X_eq_of_ne_zero hne, kSq]
  have h10 : (Module.finrank ℝ V : ℝ) + 10 ≠ 0 := by positivity
  field_simp
  ring

/-- **The shape equation** (paper, equation (6.6), first equation, in the time `s`): the shape
`κ̂ = shape u` satisfies `d/ds κ̂ = ρ² · (−(3/4)∇_S X(κ̂))`. -/
theorem hasDerivWithinAt_shape (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => shape (u t))
      (strengthSq (u s) • (-(3 / 4 : ℝ) • sphereGradX (shape (u s)))) (Ici 0) s := by
  have hne := hu.ne_zero hκ₀ hs
  have ha : 0 < ‖u s‖ := norm_pos_iff.mpr hne
  have hNpos := N_pos_of_ne_zero hne
  -- derivative of `‖u‖ = √(‖u‖²)`
  have hr := ODE.Solves.hasDerivWithinAt_norm_sq hu hs
  have hnorm := hr.sqrt (pow_ne_zero 2 ha.ne')
  have hfun : (fun t => Real.sqrt (‖u t‖ ^ 2)) = fun t => ‖u t‖ := by
    funext t; exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun, Real.sqrt_sq ha.le] at hnorm
  -- derivative of `(√N/‖u‖) • u`
  have h : HasDerivWithinAt (fun t => shape (u t)) _ (Ici 0) s :=
    ((hasDerivWithinAt_const s (Ici 0) (Real.sqrt (N (Module.finrank ℝ V)))).div
      hnorm ha.ne').smul (hu.hasDerivWithinAt hs)
  have key : -(3 / 4 : ℝ) • sphereGradX (shape (u s)) =
      (Real.sqrt (N (Module.finrank ℝ V)) / ‖u s‖) ^ 3 •
        (rescaledField (u s) - (⟪rescaledField (u s), u s⟫ / ‖u s‖ ^ 2) • u s) := by
    rw [sphereGradX_shape hne, smul_comm, neg_smul_sphereGradX hne]
  refine h.congr_deriv ?_
  rw [key, strengthSq, smul_smul]
  set b := Real.sqrt (N (Module.finrank ℝ V)) with hb
  have hb0 : 0 < b := Real.sqrt_pos.mpr hNpos
  have hbN : N (Module.finrank ℝ V) = b ^ 2 := (Real.sq_sqrt hNpos.le).symm
  rw [hbN]
  simp only [smul_sub, smul_smul, Pi.div_apply]
  match_scalars
  · field_simp
  · field_simp
    ring

/-- **The excess equation** (paper, equation (6.6), second equation, in the time `s`):
`d/ds X(u) = −(3/4) ρ² ‖∇_S X(κ̂)‖²`. -/
theorem hasDerivWithinAt_X (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => X (u t))
      (-(3 / 4) * strengthSq (u s) * ‖sphereGradX (shape (u s))‖ ^ 2) (Ici 0) s := by
  have hne := hu.ne_zero hκ₀ hs
  have ha : 0 < ‖u s‖ := norm_pos_iff.mpr hne
  have hNpos := N_pos_of_ne_zero hne
  set Nn := N (Module.finrank ℝ V) with hNn
  set c := Nn * ((Module.finrank ℝ V : ℝ) + 10) / 16
  have hA := (hasFDerivAt_A4 (u s)).comp_hasDerivWithinAt s (hu.hasDerivWithinAt hs)
  have hr := hu.hasDerivWithinAt_norm_sq hs
  have h := (((((hasDerivWithinAt_const s (Ici 0) Nn).div hr
    (pow_ne_zero 2 ha.ne')).pow 2).mul hA).sub_const c).const_mul (4 / 3 : ℝ)
  have hcongr : ∀ t ∈ Ici (0 : ℝ), X (u t) = 4 / 3 * ((Nn / ‖u t‖ ^ 2) ^ 2 * A4 (u t) - c) :=
    fun t ht => X_eq_of_ne_zero (hu.ne_zero hκ₀ ht)
  refine (h.congr hcongr (hcongr s hs)).congr_deriv ?_
  -- evaluate both sides in terms of `a = ‖u s‖`, `A = A₄(u s)`, `G = ‖∇A₄(u s)‖²`
  have hF : rescaledField (u s) = (1 / 2 : ℝ) • u s - gradA4 (u s) := by rw [gradA4]; abel
  have hgF : ⟪gradA4 (u s), rescaledField (u s)⟫ = 2 * A4 (u s) - ‖gradA4 (u s)‖ ^ 2 := by
    rw [hF, inner_sub_right, real_inner_smul_right, inner_gradA4_self,
      real_inner_self_eq_norm_sq]
    ring
  have hpos : 0 < Real.sqrt Nn / ‖u s‖ := div_pos (Real.sqrt_pos.mpr hNpos) ha
  have hb : ((Real.sqrt Nn / ‖u s‖) ^ 3) ^ 2 = Nn ^ 3 / ‖u s‖ ^ 6 := by
    rw [← pow_mul, div_pow, show 3 * 2 = 2 * 3 from rfl, pow_mul (Real.sqrt Nn),
      Real.sq_sqrt hNpos.le]
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply, hgF]
  rw [sphereGradX_shape hne, norm_smul, Real.norm_of_nonneg (pow_nonneg hpos.le 3), mul_pow,
    norm_sphereGradX_sq hne, strengthSq, ← hNn, hb]
  norm_num
  field_simp
  ring

/-- `X ≥ 0` along a nonzero solution (paper, Lemma 6.3). -/
theorem X_nonneg (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ X (u s) :=
  CubicRigidity.X_nonneg (hu.ne_zero hκ₀ hs)

/-- `X` is nonincreasing along a nonzero solution (paper, proof of Theorem B). -/
theorem antitoneOn_X (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) :
    AntitoneOn (fun t => X (u t)) (Ici 0) := by
  refine ODE.antitoneOn_Ici_of_hasDerivWithinAt_nonpos
    (fun s hs => hu.hasDerivWithinAt_X hκ₀ hs) (fun s hs => ?_)
  have := (strengthSq_pos (hu.ne_zero hκ₀ hs)).le
  have : 0 ≤ strengthSq (u s) * ‖sphereGradX (shape (u s))‖ ^ 2 := by positivity
  nlinarith

/-- `X(u s) ≤ X(κ₀)` for `s ≥ 0`. -/
theorem X_le (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) : X (u s) ≤ X κ₀ := by
  have := hu.antitoneOn_X hκ₀ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  simpa [hu.apply_zero] using this

/-- The reciprocal `1/ρ²` solves the linear equation `d/ds (1/ρ²) = (k⁻² + 6X/N) − 1/ρ²`. -/
theorem hasDerivWithinAt_inv_strengthSq (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ}
    (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => (strengthSq (u t))⁻¹)
      ((kSq (Module.finrank ℝ V))⁻¹ + 6 * X (u s) / N (Module.finrank ℝ V) -
        (strengthSq (u s))⁻¹) (Ici 0) s := by
  have hρ := (strengthSq_pos (hu.ne_zero hκ₀ hs)).ne'
  have h := (hu.hasDerivWithinAt_strengthSq hκ₀ hs).inv hρ
  convert h using 1
  field_simp
  ring

/-- **Lower bound on the strength** (paper, Lemma 6.9): `ρ²` stays away from zero,
`min(ρ₀², 1/(k⁻² + 6X(κ₀)/N)) ≤ ρ²(s)` for all `s ≥ 0`. -/
theorem le_strengthSq (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    min (strengthSq κ₀) ((kSq (Module.finrank ℝ V))⁻¹ +
      6 * X κ₀ / N (Module.finrank ℝ V))⁻¹ ≤ strengthSq (u s) := by
  set c₀ := (kSq (Module.finrank ℝ V))⁻¹ + 6 * X κ₀ / N (Module.finrank ℝ V)
  have hNpos := N_pos_of_ne_zero hκ₀
  have hc₀ : 0 < c₀ := by
    have := CubicRigidity.X_nonneg hκ₀
    have := kSq_pos (Module.finrank ℝ V)
    positivity
  -- `φ = 1/ρ² − c₀` satisfies `φ' ≤ −φ`
  have hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => (strengthSq (u t))⁻¹ - c₀)
      ((kSq (Module.finrank ℝ V))⁻¹ + 6 * X (u t) / N (Module.finrank ℝ V) -
        (strengthSq (u t))⁻¹) (Ici 0) t :=
    fun t ht => (hu.hasDerivWithinAt_inv_strengthSq hκ₀ ht).sub_const c₀
  have hle : ∀ t ∈ Ici (0 : ℝ), (kSq (Module.finrank ℝ V))⁻¹ +
      6 * X (u t) / N (Module.finrank ℝ V) - (strengthSq (u t))⁻¹ ≤
        -1 * ((strengthSq (u t))⁻¹ - c₀) := by
    intro t ht
    have := hu.X_le hκ₀ ht
    have : 6 * X (u t) / N (Module.finrank ℝ V) ≤ 6 * X κ₀ / N (Module.finrank ℝ V) := by
      gcongr
    linarith
  have h := ODE.le_mul_exp_of_hasDerivWithinAt_le hφ hle hs
  simp only [hu.apply_zero] at h
  have hψ := le_max_zero_of_le_mul_exp hs h
  have hψ' : (strengthSq (u s))⁻¹ ≤ max (strengthSq κ₀)⁻¹ c₀ := by
    rcases le_max_iff.mp hψ with h1 | h1
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  have hρ := strengthSq_pos (hu.ne_zero hκ₀ hs)
  have hρ₀ := strengthSq_pos hκ₀
  rcases max_choice (strengthSq κ₀)⁻¹ c₀ with hm | hm <;> rw [hm] at hψ'
  · exact (min_le_left _ _).trans ((inv_le_inv₀ hρ hρ₀).mp hψ')
  · exact (min_le_right _ _).trans ((inv_le_inv₀ hρ (inv_pos.mpr hc₀)).mp (by rwa [inv_inv]))

/-- **Upper bound on the strength** (paper, Lemma 6.9): `ρ²(s) ≤ max(ρ₀², k²)` for all
`s ≥ 0`. -/
theorem strengthSq_le (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) {s : ℝ} (hs : 0 ≤ s) :
    strengthSq (u s) ≤ max (strengthSq κ₀) (kSq (Module.finrank ℝ V)) := by
  set k₀ := (kSq (Module.finrank ℝ V))⁻¹
  have hNpos := N_pos_of_ne_zero hκ₀
  have hk := kSq_pos (Module.finrank ℝ V)
  -- `φ = k⁻² − 1/ρ²` satisfies `φ' ≤ −φ`
  have hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => k₀ - (strengthSq (u t))⁻¹)
      (-((kSq (Module.finrank ℝ V))⁻¹ + 6 * X (u t) / N (Module.finrank ℝ V) -
        (strengthSq (u t))⁻¹)) (Ici 0) t :=
    fun t ht => (hu.hasDerivWithinAt_inv_strengthSq hκ₀ ht).const_sub k₀
  have hle : ∀ t ∈ Ici (0 : ℝ), -((kSq (Module.finrank ℝ V))⁻¹ +
      6 * X (u t) / N (Module.finrank ℝ V) - (strengthSq (u t))⁻¹) ≤
        -1 * (k₀ - (strengthSq (u t))⁻¹) := by
    intro t ht
    have := hu.X_nonneg hκ₀ ht
    have : 0 ≤ 6 * X (u t) / N (Module.finrank ℝ V) := by positivity
    linarith
  have h := ODE.le_mul_exp_of_hasDerivWithinAt_le hφ hle hs
  simp only [hu.apply_zero] at h
  have hψ := le_max_zero_of_le_mul_exp hs h
  have hψ' : min (strengthSq κ₀)⁻¹ k₀ ≤ (strengthSq (u s))⁻¹ := by
    rcases le_max_iff.mp hψ with h1 | h1
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  have hρ := strengthSq_pos (hu.ne_zero hκ₀ hs)
  have hρ₀ := strengthSq_pos hκ₀
  rcases min_choice (strengthSq κ₀)⁻¹ k₀ with hm | hm <;> rw [hm] at hψ'
  · exact ((inv_le_inv₀ hρ₀ hρ).mp hψ').trans (le_max_left _ _)
  · exact ((inv_le_inv₀ hk hρ).mp hψ').trans (le_max_right _ _)

end Solves

end

end CubicRigidity
