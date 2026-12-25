module

public import CubicRigidity.Contracts.Rigidity

/-!
# Sharp pencil bounds at a maximizer

At a unit maximizer `e` of the cubic form `f_T`, with a frame `e⊥ = U ⊕ V` satisfying the
splitting, block and pencil specifications of §5, the pencil `P = F.pencil` of (5.4)
(`⟪P(v)u, w⟫ = 2T(u,w,v)/√3`) satisfies the sharp bounds of `SharpPencilSpec`:

* `⟪Ax, x⟫ ≤ 0.502 a ‖x‖²` on `U`, where `A = T(e,·)` and `a = f_T(e)`;
* `0.835 < Σᵢ ⟪P(vᵢ)x, x⟫² < 1.205` for unit `x ∈ U` and every orthonormal basis `(vᵢ)` of `V`;
* `0.69 · 1.205 ‖v‖²‖x‖² ≤ ‖P(v)x‖² ≤ 1.205 ‖v‖²‖x‖²` for all `v ∈ V`, `x ∈ U`.

The formalization appendix explains how these estimates give the dimension
restriction in Lemma 5.5 by the five-direction argument.

## Method

* The first bound compares `f_T(10‖x‖e + x) + f_T(10‖x‖e − x) = 2(1000‖x‖³a + 30‖x‖⟪Ax,x⟫)`
  with the maximality bound `f_T(y) ≤ a‖y‖³` at `‖y‖ = √101 ‖x‖`, using `√101 ≤ 10.05`.
* For `x ∈ U` the functional `v ↦ ⟪P(v)x, x⟫` on `V` is represented by
  `g(x) = (2/√3) π_V T(x,x)`. Splitting `T(x,x)` along `e ⊕ U ⊕ V` gives
  `‖g(x)‖² = (4/3)(‖T(x,x)‖² − ⟪Ax,x⟫² − ‖π_U T(x,x)‖²)`, and the standing, splitting and block
  bounds put this in `(0.835, 1.205)` for unit `x`.
* The upper operator bound follows by testing the eigenvectors of the symmetric `P(v)`.
* For the lower bound, `‖P(v)x‖²` is minimized over the product of the unit spheres. At a
  minimizer, the first-order conditions (a quadratic in one real variable with zero constant
  term that is nonnegative has zero linear coefficient) give `P(v)²x = c²x`; a suitable
  combination of `x` and `P(v)x` is an eigenvector of `P(v)` that is still a minimizer, and there
  the variation in `v` shows `g(x)` is parallel to `v`, so the minimum `c²` equals `‖g(x)‖²`.
  Nonsingularity (`c ≠ 0`) comes from the pencil bound (5.5).

## Main results

* `CubicRigidity.sharpPencilRule`: the statement `SharpPencilRule`.
* `CubicRigidity.SharpPencil.le_norm_sq_of_min`: the compact-minimum lemma for a nonsingular
  symmetric pencil, for arbitrary finite-dimensional real inner product spaces.
* `CubicRigidity.SharpPencil.inner_slice_le_of_unitMax`: the bound `⟪Ax,x⟫ ≤ 0.502 a ‖x‖²`.

## References

* The minimization argument is the standard first-order (Lagrange) analysis of a Rayleigh
  quotient, carried out here without differentiating eigenvalues.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

namespace SharpPencil

/-! ### A scalar fact -/

/-- A real quadratic `2 s b + s² c` with zero constant term that is nonnegative for every real
`s` has vanishing linear coefficient `b`. -/
theorem eq_zero_of_forall_quadratic_nonneg {b c : ℝ} (h : ∀ s : ℝ, 0 ≤ 2 * s * b + s ^ 2 * c) :
    b = 0 := by
  by_contra hb
  have hc : 0 ≤ c := by linarith [h 1, h (-1)]
  have hp : 0 < c + 1 := by linarith
  have H := h (-b / (c + 1))
  field_simp at H
  nlinarith [sq_pos_of_ne_zero hb, mul_nonneg hc (sq_nonneg b)]

/-! ### The compact-minimum lemma for a symmetric pencil -/

section Minimum

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **First-order condition at a minimum.** If `m ‖y‖² ≤ ‖φ y‖²` for all `y` and equality holds
at `a`, then `⟪φ a, φ b⟫ = 0` for every `b ⊥ a`. -/
theorem inner_map_eq_zero_of_min (φ : W →ₗ[ℝ] U) {m : ℝ}
    (hmin : ∀ y, m * ‖y‖ ^ 2 ≤ ‖φ y‖ ^ 2) {a : W} (ha : ‖φ a‖ ^ 2 = m * ‖a‖ ^ 2)
    {b : W} (hab : ⟪a, b⟫ = 0) : ⟪φ a, φ b⟫ = 0 := by
  refine eq_zero_of_forall_quadratic_nonneg (c := ‖φ b‖ ^ 2 - m * ‖b‖ ^ 2) fun s => ?_
  have h := hmin (a + s • b)
  rw [map_add, map_smul, norm_add_sq_real, norm_add_sq_real, inner_smul_right,
    inner_smul_right, hab, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs] at h
  nlinarith [h, ha]

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]

/-- A pencil is jointly continuous in its two arguments. -/
theorem continuous_pencil_apply (P : W →ₗ[ℝ] Module.End ℝ U) :
    Continuous fun p : W × U => P p.1 p.2 := by
  let Q : W →ₗ[ℝ] U →L[ℝ] U :=
    (LinearMap.toContinuousLinearMap : (U →ₗ[ℝ] U) ≃ₗ[ℝ] (U →L[ℝ] U)).toLinearMap ∘ₗ P
  have hQ : Continuous Q := LinearMap.continuous_of_finiteDimensional Q
  have h : Continuous fun p : W × U => Q p.1 p.2 :=
    (hQ.comp continuous_fst).clm_apply continuous_snd
  exact h

/-- **A minimizing pair of unit vectors.** If both spaces contain unit vectors, some pair of unit
vectors `(v₀, x₀)` minimizes `‖P(v)x‖²` on the product of the unit spheres; by homogeneity,
`‖P(v₀)x₀‖² ‖v‖² ‖x‖² ≤ ‖P(v)x‖²` for all `v`, `x`. -/
theorem exists_min_pencil (P : W →ₗ[ℝ] Module.End ℝ U) {v₁ : W} {x₁ : U}
    (hv₁ : ‖v₁‖ = 1) (hx₁ : ‖x₁‖ = 1) :
    ∃ v₀ x₀, ‖v₀‖ = 1 ∧ ‖x₀‖ = 1 ∧
      ∀ v x, ‖P v₀ x₀‖ ^ 2 * ‖v‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖P v x‖ ^ 2 := by
  set S : Set (W × U) := Metric.sphere (0 : W) 1 ×ˢ Metric.sphere (0 : U) 1
  have hS : IsCompact S := (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
  have hne : S.Nonempty := ⟨(v₁, x₁), by simp [S, hv₁, hx₁]⟩
  have hcont : Continuous fun p : W × U => ‖P p.1 p.2‖ ^ 2 :=
    ((continuous_pencil_apply P).norm).pow 2
  obtain ⟨⟨v₀, x₀⟩, hp, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hv₀ : ‖v₀‖ = 1 := by simpa using hp.1
  have hx₀ : ‖x₀‖ = 1 := by simpa using hp.2
  refine ⟨v₀, x₀, hv₀, hx₀, fun v x => ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨v', hv', hvv⟩ := exists_unit_eq_norm_smul hv
  obtain ⟨x', hx', hxx⟩ := exists_unit_eq_norm_smul hx
  have hm := hmin (show (v', x') ∈ S by simp [S, hv', hx'])
  simp only at hm
  have hPvx : P v x = (‖v‖ * ‖x‖) • P v' x' := by
    conv_lhs => rw [hvv, hxx]
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [hPvx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h0 : 0 ≤ (‖v‖ * ‖x‖) ^ 2 := sq_nonneg _
  calc ‖P v₀ x₀‖ ^ 2 * ‖v‖ ^ 2 * ‖x‖ ^ 2 = (‖v‖ * ‖x‖) ^ 2 * ‖P v₀ x₀‖ ^ 2 := by ring
    _ ≤ (‖v‖ * ‖x‖) ^ 2 * ‖P v' x'‖ ^ 2 := mul_le_mul_of_nonneg_left hm h0

/-- **Compact-minimum lemma for a nonsingular symmetric pencil.** Let `P` be a linear pencil of
symmetric operators on `U` with coefficients in `W`, nonsingular on unit vectors. Suppose that
`κ ≤ ⟪P(v)x, x⟫²` whenever `v`, `x` are unit vectors such that `⟪P(z)x, x⟫ = 0` for every
`z ⊥ v` (that is, the functional `z ↦ ⟪P(z)x, x⟫` is carried by `v`). Then
`κ ‖v‖² ‖x‖² ≤ ‖P(v)x‖²` for all `v`, `x`.

Proof: at a minimizing pair of unit vectors `(v₀, x₀)` with minimum `m = c² > 0`, the variation in
`x` gives `P(v₀)²x₀ = m x₀`; then `P(v₀)x₀ ± c x₀` provides a unit eigenvector `u` of `P(v₀)`
with eigenvalue `±c`, still a minimizer, and the variation in `v` at `(v₀, u)` shows that
`z ↦ ⟪P(z)u, u⟫` vanishes on `v₀⊥`. Hence `κ ≤ ⟪P(v₀)u, u⟫² = m`. -/
theorem le_norm_sq_of_min (P : W →ₗ[ℝ] Module.End ℝ U) (hP : ∀ v, (P v).IsSymmetric)
    (hnz : ∀ v x, ‖v‖ = 1 → ‖x‖ = 1 → P v x ≠ 0) {κ : ℝ}
    (hκ : ∀ v x, ‖v‖ = 1 → ‖x‖ = 1 → (∀ z, ⟪v, z⟫ = 0 → ⟪P z x, x⟫ = 0) →
      κ ≤ ⟪P v x, x⟫ ^ 2)
    (v : W) (x : U) : κ * ‖v‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖P v x‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨v₁, hv₁, -⟩ := exists_unit_eq_norm_smul hv
  obtain ⟨x₁, hx₁, -⟩ := exists_unit_eq_norm_smul hx
  obtain ⟨v₀, x₀, hv₀, hx₀, hmin⟩ := exists_min_pencil P hv₁ hx₁
  set m := ‖P v₀ x₀‖ ^ 2 with hm_def
  have hmpos : 0 < m := by
    have := hnz v₀ x₀ hv₀ hx₀
    positivity
  set S := P v₀ with hS_def
  -- Variation in `x`: `P(v₀)² x₀ = m x₀`.
  have hminx : ∀ y, m * ‖y‖ ^ 2 ≤ ‖S y‖ ^ 2 := fun y => by
    simpa [hv₀] using hmin v₀ y
  have hvarx : ∀ w, ⟪x₀, w⟫ = 0 → ⟪S x₀, S w⟫ = 0 := fun w hw =>
    inner_map_eq_zero_of_min S hminx (by rw [hx₀]; ring) hw
  have hSS : S (S x₀) = m • x₀ := by
    set r := S (S x₀) - m • x₀ with hr
    have h1 : ⟪x₀, r⟫ = 0 := by
      rw [hr, inner_sub_right, inner_smul_right, ← hP v₀ x₀ (S x₀), real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hx₀]
      ring
    have h2 : ⟪S (S x₀), r⟫ = 0 := by
      rw [hP v₀ (S x₀) r]
      exact hvarx r h1
    have h3 : ⟪r, r⟫ = 0 := by
      conv_lhs => rw [hr]
      rw [inner_sub_left, inner_smul_left, h2, h1]
      simp
    rw [← sub_eq_zero]
    exact inner_self_eq_zero.mp h3
  -- An eigenvector of `P(v₀)` with eigenvalue `±√m`.
  set c := Real.sqrt m with hc_def
  have hc2 : c ^ 2 = m := Real.sq_sqrt hmpos.le
  have hcpos : 0 < c := Real.sqrt_pos.mpr hmpos
  obtain ⟨y, ε, hy0, hSy, hε⟩ : ∃ (y : U) (ε : ℝ), y ≠ 0 ∧ S y = ε • y ∧ ε ^ 2 = m := by
    by_cases hy : S x₀ + c • x₀ = 0
    · refine ⟨x₀, -c, ?_, ?_, by rw [neg_sq, hc2]⟩
      · intro h; rw [h, norm_zero] at hx₀; exact zero_ne_one hx₀
      · rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hy
    · refine ⟨S x₀ + c • x₀, c, hy, ?_, hc2⟩
      rw [map_add, map_smul, hSS, smul_add, smul_smul, ← sq, hc2, add_comm]
  obtain ⟨u, hu, hyu⟩ := exists_unit_eq_norm_smul hy0
  have hSu : S u = ε • u := by
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    have h1 : S y = ‖y‖ • S u := by
      conv_lhs => rw [hyu]
      rw [map_smul]
    have : (‖y‖) • S u = (‖y‖) • (ε • u) := by
      rw [← h1, hSy]
      conv_lhs => rw [hyu]
      rw [smul_comm]
    exact smul_right_injective U hy' this
  have hSu2 : ‖S u‖ ^ 2 = m := by
    rw [hSu, norm_smul, mul_pow, hu, Real.norm_eq_abs, sq_abs, hε]; ring
  -- Variation in `v` at `(v₀, u)`.
  let φ : W →ₗ[ℝ] U := P.flip u
  have hφ : ∀ z, φ z = P z u := fun z => rfl
  have hminv : ∀ z, m * ‖z‖ ^ 2 ≤ ‖φ z‖ ^ 2 := fun z => by
    have := hmin z u
    rw [hu, hφ] at *
    linarith
  have hvarv : ∀ z, ⟪v₀, z⟫ = 0 → ⟪P z u, u⟫ = 0 := fun z hz => by
    have h := inner_map_eq_zero_of_min φ hminv (a := v₀)
      (by rw [hφ, ← hS_def, hSu2, hv₀]; ring) hz
    rw [hφ, hφ, ← hS_def, hSu, inner_smul_left, real_inner_comm] at h
    have hε0 : ε ≠ 0 := by
      intro h0; rw [h0] at hε; linarith
    simpa [hε0] using h
  have hκm : κ ≤ m := by
    have := hκ v₀ u hv₀ hu hvarv
    rwa [← hS_def, hSu, inner_smul_left, real_inner_self_eq_norm_sq, hu, conj_trivial,
      one_pow, mul_one, hε] at this
  have h0 : 0 ≤ ‖v‖ ^ 2 * ‖x‖ ^ 2 := by positivity
  calc κ * ‖v‖ ^ 2 * ‖x‖ ^ 2 = κ * (‖v‖ ^ 2 * ‖x‖ ^ 2) := by ring
    _ ≤ m * (‖v‖ ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_right hκm h0
    _ = m * ‖v‖ ^ 2 * ‖x‖ ^ 2 := by ring
    _ ≤ ‖P v x‖ ^ 2 := hmin v x

end Minimum

/-! ### The tangential bound at a maximizer -/

section Maximizer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : SymmetricCubic E} {e : E}

omit [FiniteDimensional ℝ E] in
/-- The cubic form is homogeneous of degree three. -/
theorem cubicForm_smul (T : SymmetricCubic E) (c : ℝ) (x : E) :
    cubicForm T (c • x) = c ^ 3 * cubicForm T x := by
  simp only [cubicForm, apply_smul₁, apply_smul₂, apply_smul₃]
  ring

omit [FiniteDimensional ℝ E] in
/-- **Maximality in homogeneous form.** At a unit maximizer `e`, `f_T(y) ≤ f_T(e) ‖y‖³` for
every `y`. -/
theorem cubicForm_le_of_unitMax (hmax : UnitMax T e) (y : E) :
    cubicForm T y ≤ cubicForm T e * ‖y‖ ^ 3 := by
  by_cases hy : y = 0
  · subst hy
    have h0 : cubicForm T 0 = 0 := by simpa using cubicForm_smul T 0 e
    simp [h0]
  obtain ⟨u, hu, hyu⟩ := exists_unit_eq_norm_smul hy
  calc cubicForm T y = ‖y‖ ^ 3 * cubicForm T u := by
        conv_lhs => rw [hyu]
        rw [cubicForm_smul]
    _ ≤ ‖y‖ ^ 3 * cubicForm T e := mul_le_mul_of_nonneg_left (hmax.2 u hu) (by positivity)
    _ = cubicForm T e * ‖y‖ ^ 3 := by ring

omit [FiniteDimensional ℝ E] in
/-- **The tangential bound** `⟪Ax, x⟫ ≤ 0.502 a ‖x‖²` for `x ⊥ e`, where `A = T(e,·)` and
`a = f_T(e) ≥ 0` at a unit maximizer with `T(e,e) = a e`. Proof: with `t = ‖x‖`,
`f_T(10te + x) + f_T(10te − x) = 2(1000 t³ a + 30 t ⟪Ax,x⟫)`, while each term is at most
`a (√101 t)³ ≤ 1015.05 a t³` by maximality. -/
theorem inner_slice_le_of_unitMax (hmax : UnitMax T e)
    (hsq : T.squareMap e = cubicForm T e • e) (ha : 0 ≤ cubicForm T e) {x : E}
    (hx : ⟪e, x⟫ = 0) :
    ⟪T.L e x, x⟫ ≤ 502 / 1000 * cubicForm T e * ‖x‖ ^ 2 := by
  have he : ‖e‖ = 1 := hmax.1
  set a := cubicForm T e with ha_def
  set l := ⟪T.L e x, x⟫ with hl_def
  -- The terms of `T(e + x)` that involve `e` twice vanish; those that involve it once are `l`.
  have hee : T.apply e e x = 0 := by
    show ⟪T.L e e, x⟫ = 0
    rw [show T.L e e = T.squareMap e from rfl, hsq, real_inner_smul_left, hx, mul_zero]
  have h1 : T.apply e x e = 0 := by rw [T.apply_swap₂₃]; exact hee
  have h2 : T.apply x e e = 0 := by rw [T.apply_swap₁₂]; exact h1
  have hexx : T.apply e x x = l := rfl
  have h3 : T.apply x e x = l := by rw [T.apply_swap₁₂]; exact hexx
  have h4 : T.apply x x e = l := by rw [T.apply_swap₂₃]; exact h3
  have heee : T.apply e e e = a := rfl
  have hexp : ∀ c s : ℝ,
      cubicForm T (c • e + s • x) = c ^ 3 * a + 3 * c * s ^ 2 * l + s ^ 3 * cubicForm T x := by
    intro c s
    simp only [cubicForm, apply_add₁, apply_add₂, apply_add₃, apply_smul₁, apply_smul₂,
      apply_smul₃, hee, h1, h2, hexx, h3, h4, heee]
    ring
  have hnorm : ∀ c s : ℝ, ‖c • e + s • x‖ ^ 2 = c ^ 2 + s ^ 2 * ‖x‖ ^ 2 := by
    intro c s
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hx, norm_smul, norm_smul, he,
      Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_zero, mul_pow, sq_abs, mul_one, add_zero]
  set t := ‖x‖ with ht_def
  have ht : 0 ≤ t := norm_nonneg x
  -- Each of the two test vectors has norm `√101 t ≤ 10.05 t`.
  have hbound : ∀ s : ℝ, s ^ 2 = 1 →
      cubicForm T ((10 * t) • e + s • x) ≤ a * (101 * t ^ 2) * (201 / 20 * t) := by
    intro s hs
    set n := ‖(10 * t) • e + s • x‖ with hn_def
    have hn2 : n ^ 2 = 101 * t ^ 2 := by rw [hn_def, hnorm, hs]; ring
    have hn0 : 0 ≤ n := norm_nonneg _
    have hnle : n ≤ 201 / 20 * t := by
      nlinarith [sq_nonneg (n - 201 / 20 * t), sq_nonneg (n + 201 / 20 * t)]
    calc cubicForm T ((10 * t) • e + s • x) ≤ a * n ^ 3 := cubicForm_le_of_unitMax hmax _
      _ = a * n ^ 2 * n := by ring
      _ ≤ a * (101 * t ^ 2) * (201 / 20 * t) := by
        rw [hn2]
        exact mul_le_mul_of_nonneg_left hnle (by positivity)
  have hp := hbound 1 (by norm_num)
  have hm := hbound (-1) (by norm_num)
  rw [hexp] at hp hm
  -- Summing: `60 t l ≤ 30.1 a t³`.
  have hsum : t * (60 * l) ≤ t * (301 / 10 * a * t ^ 2) := by nlinarith [hp, hm]
  by_cases ht0 : t = 0
  · have hx0 : x = 0 := norm_eq_zero.mp ht0
    simp [hl_def, hx0, ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hl : 60 * l ≤ 301 / 10 * a * t ^ 2 := le_of_mul_le_mul_left hsum htpos
  nlinarith [mul_nonneg ha (sq_nonneg t)]

end Maximizer

/-! ### The functional `v ↦ ⟪P(v)x, x⟫` -/

section Gradient

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : SymmetricCubic E} {e : E} (F : Frame T e)

/-- The vector `g(x) = (2/√3) π_V T(x,x)` of `V` representing the functional
`v ↦ ⟪P(v)x, x⟫` (see `inner_pencil_self`). -/
def grad (x : F.U) : F.V :=
  (2 / Real.sqrt 3 : ℝ) • F.V.orthogonalProjectionOnto (T.squareMap x)

/-- `g(x)` represents the diagonal functional of the pencil: `⟪P(v)x, x⟫ = ⟪g(x), v⟫`. -/
theorem inner_pencil_self (v : F.V) (x : F.U) : ⟪F.pencil v x, x⟫ = ⟪grad F x, v⟫ := by
  rw [F.inner_pencil, grad, inner_smul_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  simp only [conj_trivial]
  show 2 * ⟪T.L x x, (v : E)⟫ / Real.sqrt 3 = 2 / Real.sqrt 3 * ⟪T.squareMap x, (v : E)⟫
  rw [show T.squareMap x = T.L x x from rfl]
  ring

/-- `g` is quadratic: `g(c x) = c² g(x)`. -/
theorem grad_smul (c : ℝ) (x : F.U) : grad F (c • x) = c ^ 2 • grad F x := by
  rw [grad, grad, Submodule.coe_smul, squareMap_smul_vector, map_smul, smul_comm]

/-- `‖g(x)‖² = (4/3) ‖π_V T(x,x)‖²`. -/
theorem norm_grad_sq (x : F.U) :
    ‖grad F x‖ ^ 2 = 4 / 3 * ‖F.projV (T.squareMap x)‖ ^ 2 := by
  rw [grad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Frame.projV, Submodule.starProjection_apply,
    Submodule.norm_coe]
  norm_num

/-- The squared norm of `T(x,x)` splits along `e ⊕ U ⊕ V`:
`‖s‖² = ⟪e,s⟫² + ‖π_U s‖² + ‖π_V s‖²`. -/
theorem norm_sq_split (he : ‖e‖ = 1) (s : E) :
    ‖s‖ ^ 2 = ⟪e, s⟫ ^ 2 + ‖F.projU s‖ ^ 2 + ‖F.projV s‖ ^ 2 := by
  have hU : ⟪s, F.projU s⟫ = ‖F.projU s‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [Frame.projU, Submodule.inner_starProjection_left_eq_right, ← Frame.projU,
      F.projU_of_mem_U (F.projU_mem s)]
  have hV : ⟪s, F.projV s⟫ = ‖F.projV s‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [Frame.projV, Submodule.inner_starProjection_left_eq_right, ← Frame.projV,
      F.projV_of_mem_V (F.projV_mem s)]
  have h := congrArg (fun w => ⟪s, w⟫) (F.decomposition he s)
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h
  rw [h, hU, hV, real_inner_comm s e]
  ring

end Gradient

/-! ### The interval for `‖g(x)‖²` -/

section Interval

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : SymmetricCubic E} {δ : ℝ} {e : E} {F : Frame T e}

/-- Under the standing hypotheses the averaging bound `r_T` is one and
`|‖T(x,x)‖² − ‖x‖⁴| ≤ δ ‖x‖⁴`. -/
theorem abs_norm_squareMap_sq_sub_le_of_standing (hSt : Standing T δ) (x : E) :
    |‖T.squareMap x‖ ^ 2 - ‖x‖ ^ 4| ≤ δ * ‖x‖ ^ 4 := by
  obtain ⟨hn, hnorm, hdev, -⟩ := hSt
  have hN : 0 < N (finrank ℝ E) := N_pos (by omega)
  have hT : T ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
    exact hN.ne' hnorm.symm
  have href : reference T = 1 := by
    rw [reference, hnorm, div_self hN.ne']
  have h := abs_norm_squareMap_sq_sub_le hT x
  rw [href, one_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right hdev (by positivity))

/-- **The interval for the diagonal functional.** At a unit maximizer with a frame satisfying the
split and block specifications, `0.835 < ‖g(x)‖² < 1.205` for every unit `x ∈ U`. -/
theorem norm_grad_sq_mem_Ioo (hSt : Standing T δ) (hmax : UnitMax T e)
    (hsplit : SplitSpec T e F δ) (hblocks : BlockBounds T F δ) (x : F.U) (hx : ‖x‖ = 1) :
    835 / 1000 < ‖grad F x‖ ^ 2 ∧ ‖grad F x‖ ^ 2 < 1205 / 1000 := by
  obtain ⟨hsq, hapos, -, -, -, -, hAU, -, -, -, -⟩ := hsplit
  obtain ⟨hUUU, -, -⟩ := hblocks
  have hδ0 : 0 ≤ δ := (deviation_nonneg T).trans hSt.2.2.1
  have hδ1 : δ ≤ 1 / 14 := hSt.2.2.2
  have he : ‖e‖ = 1 := hmax.1
  have hxE : ‖(x : E)‖ = 1 := hx
  set a := cubicForm T e with ha_def
  set s := T.squareMap (x : E) with hs_def
  set l := ⟪T.L e x, (x : E)⟫ with hl_def
  -- `a² ≤ 1 + δ`.
  have ha2 : a ^ 2 ≤ 1 + δ := by
    have h := abs_norm_squareMap_sq_sub_le_of_standing hSt e
    rw [hsq, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs] at h
    have := (abs_le.mp h).2
    linarith
  -- `‖T(x,x)‖² ∈ [1 − δ, 1 + δ]`.
  have hs := abs_norm_squareMap_sq_sub_le_of_standing hSt (x : E)
  rw [hxE] at hs
  have hs1 := abs_le.mp hs
  -- `⟪e, T(x,x)⟫ = l`.
  have hes : ⟪e, s⟫ = l := by
    rw [hs_def, real_inner_comm]
    show T.apply x x e = T.apply e x x
    rw [T.apply_swap₂₃, T.apply_swap₁₂]
  -- `l ≥ 0.41` from the eigenvalue bound on `U`.
  have hl_low : 41 / 100 ≤ l := by
    have h := hAU x
    have hin : ⟪(F.AU - (1 / 2 : ℝ) • 1) x, x⟫ = l - 1 / 2 := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, inner_sub_left,
        inner_smul_left, real_inner_self_eq_norm_sq, hx, Submodule.coe_inner, F.AU_apply]
      simp [hl_def]
    have hab := abs_real_inner_le_norm ((F.AU - (1 / 2 : ℝ) • 1) x) x
    rw [hin, hx, mul_one] at hab
    have := (abs_le.mp (hab.trans (h.trans (by rw [hx, mul_one])))).1
    nlinarith
  -- `l ≤ 0.502 a`.
  have hl_up : l ≤ 502 / 1000 * a := by
    have h := inner_slice_le_of_unitMax hmax hsq hapos.le (F.inner_e_of_mem_U x.2)
    rwa [hxE, one_pow, mul_one] at h
  -- `‖π_U T(x,x)‖ ≤ 2.5 δ`.
  have hpU : ‖F.projU s‖ ^ 2 ≤ (5 / 2 * δ) ^ 2 := by
    set p := F.projU s with hp_def
    have hp2 : ‖p‖ ^ 2 = T.apply x x p := by
      rw [← real_inner_self_eq_norm_sq]
      show ⟪p, p⟫ = ⟪T.squareMap (x : E), p⟫
      rw [← hs_def, hp_def, Frame.projU, Submodule.inner_starProjection_left_eq_right,
        ← Frame.projU, F.projU_of_mem_U (F.projU_mem s), real_inner_comm]
    have hb := hUUU x x.2 x x.2 p (F.projU_mem s)
    rw [← hp2, hxE, one_mul, one_mul, abs_of_nonneg (sq_nonneg _)] at hb
    have hp0 : 0 ≤ ‖p‖ := norm_nonneg _
    by_cases hpz : ‖p‖ = 0
    · rw [hpz, sq, zero_mul]; positivity
    have hle : ‖p‖ ≤ 5 / 2 * δ := by
      have hpp : 0 < ‖p‖ := lt_of_le_of_ne hp0 (Ne.symm hpz)
      nlinarith
    exact pow_le_pow_left₀ hp0 hle 2
  have hsplitn := norm_sq_split F he s
  rw [hes] at hsplitn
  rw [norm_grad_sq]
  have hpV : ‖F.projV s‖ ^ 2 = ‖s‖ ^ 2 - l ^ 2 - ‖F.projU s‖ ^ 2 := by linarith
  rw [← hs_def, hpV]
  have hl2 : l ^ 2 ≤ (502 / 1000) ^ 2 * (1 + δ) := by
    have h0 : 0 ≤ l := by linarith
    have h1 : l ^ 2 ≤ (502 / 1000 * a) ^ 2 := pow_le_pow_left₀ h0 hl_up 2
    nlinarith
  have hl2' : (41 / 100) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) hl_low 2
  have hδ2 : δ ^ 2 ≤ δ / 14 := by nlinarith
  have hpU0 : 0 ≤ ‖F.projU s‖ ^ 2 := sq_nonneg _
  constructor <;> nlinarith

end Interval

end SharpPencil

open SharpPencil in
/-- **The sharp pencil bounds** (`SharpPencilRule`) for the dimension step of Lemma 5.5.
At a unit maximizer `e` of `f_T` under
the standing hypotheses, for every frame satisfying the split, block and pencil specifications:
`⟪Ax,x⟫ ≤ 0.502 a ‖x‖²` on `U`; `0.835 < Σᵢ ⟪P(vᵢ)x,x⟫² < 1.205` for unit `x ∈ U` and every
orthonormal basis of `V`; and `0.69·1.205 ‖v‖²‖x‖² ≤ ‖P(v)x‖² ≤ 1.205 ‖v‖²‖x‖²`. -/
theorem sharpPencilRule : SharpPencilRule := by
  intro E _ _ _ T δ e F hSt hmax hsplit hblocks hpencil
  have hsplit' := hsplit
  obtain ⟨hsq, hapos, -, -, -, -, -, -, -, -, -⟩ := hsplit'
  have hδ1 : δ ≤ 1 / 14 := hSt.2.2.2
  obtain ⟨-, hP5, -⟩ := hpencil
  -- The interval for `‖g(x)‖²` on unit vectors, and its homogeneous upper half.
  have hgrad := fun x hx => norm_grad_sq_mem_Ioo hSt hmax hsplit hblocks x hx
  have hgrad_up : ∀ x : F.U, ‖grad F x‖ ^ 2 ≤ 1205 / 1000 * ‖x‖ ^ 4 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have : grad F (0 : F.U) = 0 := by simpa using grad_smul F 0 (0 : F.U)
      simp [this]
    obtain ⟨u, hu, hxu⟩ := exists_unit_eq_norm_smul hx
    have h := (hgrad u hu).2
    conv_lhs => rw [hxu]
    rw [grad_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc (‖x‖ ^ 2) ^ 2 * ‖grad F u‖ ^ 2 ≤ (‖x‖ ^ 2) ^ 2 * (1205 / 1000) :=
          mul_le_mul_of_nonneg_left h.le (by positivity)
      _ = 1205 / 1000 * ‖x‖ ^ 4 := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- The tangential bound.
    intro x hx
    exact inner_slice_le_of_unitMax hmax hsq hapos.le (F.inner_e_of_mem_U hx)
  · -- The sum over an orthonormal basis is `‖g(x)‖²` (Parseval).
    intro ι _ b x hx
    have hsum : ∑ i, ⟪F.pencil (b i) x, x⟫ ^ 2 = ‖grad F x‖ ^ 2 := by
      rw [norm_sq_eq_sum_inner_sq b (grad F x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_pencil_self, real_inner_comm]
    rw [hsum]
    exact hgrad x hx
  · intro v x
    constructor
    · -- Lower bound: the compact-minimum lemma with `κ = 0.835`.
      have hnz : ∀ (v : F.V) (x : F.U), ‖v‖ = 1 → ‖x‖ = 1 → F.pencil v x ≠ 0 := by
        intro v x hv hx h
        have := (abs_le.mp (hP5 v x)).1
        rw [h, norm_zero, hv, hx] at this
        linarith
      have hκ : ∀ (v : F.V) (x : F.U), ‖v‖ = 1 → ‖x‖ = 1 →
          (∀ z, ⟪v, z⟫ = 0 → ⟪F.pencil z x, x⟫ = 0) →
          835 / 1000 ≤ ⟪F.pencil v x, x⟫ ^ 2 := by
        intro v x hv hx hz
        set g := grad F x with hg
        -- `g(x)` is orthogonal to `v⊥`, hence `g(x) = ⟪v, g(x)⟫ v`.
        have hr : ⟪v, g - ⟪v, g⟫ • v⟫ = 0 := by
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]
          ring
        have hgr : ⟪g, g - ⟪v, g⟫ • v⟫ = 0 := by
          rw [← inner_pencil_self]
          exact hz _ hr
        have hg2 : ‖g‖ ^ 2 = ⟪v, g⟫ ^ 2 := by
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm g v,
            sub_eq_zero] at hgr
          rw [hgr, real_inner_comm g v]; ring
        rw [inner_pencil_self, real_inner_comm, ← hg2]
        exact (hgrad x hx).1.le
      have h := le_norm_sq_of_min F.pencil F.pencil_isSymmetric hnz hκ v x
      have h0 : 0 ≤ ‖v‖ ^ 2 * ‖x‖ ^ 2 := by positivity
      nlinarith
    · -- Upper bound: test the eigenvectors of the symmetric `P(v)`.
      have h := norm_sq_apply_le_of_eigen (F.pencil_isSymmetric v)
        (K := 1205 / 1000 * ‖v‖ ^ 2) (fun w l hw hwl => by
          have hw4 : 0 < ‖w‖ ^ 4 := by positivity
          have hin : ⟪F.pencil v w, w⟫ = l * ‖w‖ ^ 2 := by
            rw [hwl, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
          have hcs := abs_real_inner_le_norm (grad F w) v
          rw [← inner_pencil_self, hin] at hcs
          have hsq' : (l * ‖w‖ ^ 2) ^ 2 ≤ ‖grad F w‖ ^ 2 * ‖v‖ ^ 2 := by
            rw [← mul_pow]
            exact sq_le_sq' (abs_le.mp hcs).1 (abs_le.mp hcs).2
          have hg := hgrad_up w
          have : l ^ 2 * ‖w‖ ^ 4 ≤ (1205 / 1000 * ‖v‖ ^ 2) * ‖w‖ ^ 4 := by
            calc l ^ 2 * ‖w‖ ^ 4 = (l * ‖w‖ ^ 2) ^ 2 := by ring
              _ ≤ ‖grad F w‖ ^ 2 * ‖v‖ ^ 2 := hsq'
              _ ≤ 1205 / 1000 * ‖w‖ ^ 4 * ‖v‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hg (by positivity)
              _ = (1205 / 1000 * ‖v‖ ^ 2) * ‖w‖ ^ 4 := by ring
          exact le_of_mul_le_mul_right this hw4) x
      linarith [h]

end

end CubicRigidity
