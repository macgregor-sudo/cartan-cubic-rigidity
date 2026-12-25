module

public import ThirteenPlanes.Cubic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Banach's theorem for symmetric trilinear forms

For a symmetric trilinear form `T` on a finite-dimensional real inner product space, the
supremum of `|T(x, y, z)|` over unit vectors equals the supremum of `|T(u, u, u)|` over unit
vectors: the polarization constant is exactly one. This is Banach's theorem (S. Banach, *Über
homogene Polynome in (L²)*, Studia Math. 7 (1938), §3, Hilfssatz 2), stated in the paper as
Theorem 5.3.

## Main results

* `CubicRigidity.abs_apply_le_of_abs_diag_le`: if `|T(u,u,u)| ≤ m‖u‖³` for all `u` then
  `|T(x,y,z)| ≤ m‖x‖‖y‖‖z‖`, with the vector-valued consequences
  `norm_L_le_of_abs_diag_le` and `norm_squareMap_le_of_abs_diag_le`.
* `CubicRigidity.diagSup` is `⨆_{‖u‖=1} |T(u,u,u)|`; `abs_apply_le_diagSup`,
  `exists_unit_apply_eq_diagSup` (attainment with sign `+`) and
  `iSup_norm_squareMap_eq_diagSup` (the first claim of the paper's Remark 3.4).
* `CubicRigidity.squareMap_eq_of_isMaxOn`: at a unit maximizer `e` of `x ↦ T(x,x,x)` on the
  sphere, `T(e,e) = T(e,e,e) • e`.
* `CubicRigidity.abs_trilinear_le_of_abs_diag_le`: the same bound for a symmetric trilinear
  form given as an iterated linear map.

## Method

No calculus is used. Let `M` be the maximum of `‖T(x,x)‖` on the unit sphere. Polarization
and the parallelogram law give `‖T(x,y)‖ ≤ M` for unit `x, y`. Among the unit pairs with
`T(x,x,y) = M` (a nonempty compact set) choose one maximizing `⟪x,y⟫ = c`. Equality in
Cauchy–Schwarz gives `T(x,x) = M y` and `T(x,y) = M x`; if `-1 < c < 1`, the pair
`((x+y)/‖x+y‖, x)` again attains `M` with a larger inner product. Hence `y = ±x`, and `M` is
attained on the diagonal.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace CubicRigidity

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Elementary inequalities -/

/-- Numerical radius of a symmetric real bilinear form: if `|B(u,u)| ≤ s‖u‖²` for all `u`
then `|B(x,y)| ≤ s‖x‖‖y‖` (polarization and the parallelogram law). -/
theorem abs_bilin_le_of_abs_diag_le (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    {s : ℝ} (h : ∀ u, |B u u| ≤ s * ‖u‖ ^ 2) (x y : V) :
    |B x y| ≤ s * ‖x‖ * ‖y‖ := by
  -- `4 B(a,b) = B(a+b,a+b) - B(a-b,a-b) ≤ s(‖a+b‖² + ‖a-b‖²) = 2s(‖a‖² + ‖b‖²)`
  have key : ∀ a b : V, 4 * B a b ≤ 2 * s * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    intro a b
    have e : B (a + b) (a + b) - B (a - b) (a - b) = 4 * B a b := by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      rw [hB b a]; ring
    have par : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have h1 := (abs_le.mp (h (a + b))).2
    have h2 := (abs_le.mp (h (a - b))).1
    have : s * ‖a + b‖ ^ 2 + s * ‖a - b‖ ^ 2 = 2 * s * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [← mul_add, par]; ring
    linarith
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  -- reduce to unit vectors
  have ha : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  have hb : ‖‖y‖⁻¹ • y‖ = 1 := norm_smul_inv_norm hy
  have hab : B x y = ‖x‖ * ‖y‖ * B (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  have k1 := key (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
  have k2 := key (‖x‖⁻¹ • x) (-(‖y‖⁻¹ • y))
  rw [ha, hb] at k1
  rw [ha, norm_neg, hb, map_neg] at k2
  have hu : |B (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)| ≤ s := abs_le.2 ⟨by linarith, by linarith⟩
  rw [hab, abs_mul, abs_of_pos (mul_pos hx' hy')]
  nlinarith [mul_pos hx' hy']

/-- If `‖a‖ ≤ M`, `‖b‖ = 1` and `⟪a, b⟫ = M`, then `a = M • b` (equality in Cauchy–Schwarz). -/
theorem eq_smul_of_inner_eq_of_norm_le {a b : V} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = M) : a = M • b := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  have h1 : ‖a - M • b‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hab, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hM, hb]
    nlinarith [norm_nonneg a]
  have h2 : ‖a - M • b‖ = 0 := by nlinarith [norm_nonneg (a - M • b)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

/-- The cube of a scalar comes out of the diagonal of a symmetric cubic. -/
theorem apply_smul_diag (T : SymmetricCubic V) (c : ℝ) (x : V) :
    T.apply (c • x) (c • x) (c • x) = c ^ 3 * T.apply x x x := by
  simp only [apply_smul₁, apply_smul₂, apply_smul₃]; ring

/-- A bound for `|T(u,u,u)|` on the unit sphere is a homogeneous bound everywhere. -/
theorem abs_apply_diag_le_of_unit (T : SymmetricCubic V) {m : ℝ}
    (h : ∀ x, ‖x‖ = 1 → |T.apply x x x| ≤ m) (u : V) :
    |T.apply u u u| ≤ m * ‖u‖ ^ 3 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [SymmetricCubic.apply]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have e : u = ‖u‖ • (‖u‖⁻¹ • u) := (smul_inv_smul₀ hn.ne' u).symm
  have hun : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 := h _ hun
  rw [e, apply_smul_diag, abs_mul, abs_of_pos (by positivity), norm_smul, Real.norm_eq_abs,
    abs_of_pos hn, hun, mul_one]
  nlinarith [pow_pos hn 3]

/-- A bound for `‖T(u,u)‖` on the unit sphere is a homogeneous bound everywhere. -/
theorem norm_squareMap_le_of_unit (T : SymmetricCubic V) {M : ℝ}
    (h : ∀ x, ‖x‖ = 1 → ‖T.squareMap x‖ ≤ M) (u : V) :
    ‖T.squareMap u‖ ≤ M * ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [SymmetricCubic.squareMap]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have e : T.squareMap u = ‖u‖ ^ 2 • T.squareMap (‖u‖⁻¹ • u) := by
    simp only [SymmetricCubic.squareMap, map_smul, LinearMap.smul_apply, smul_smul]
    rw [show ‖u‖ ^ 2 * (‖u‖⁻¹ * ‖u‖⁻¹) = 1 by field_simp, one_smul]
  have hun : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 := h _ hun
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  nlinarith [pow_pos hn 2]

/-! ### Bounds from the vector square -/

/-- Vector polarization: if `‖T(u,u)‖ ≤ M‖u‖²` for all `u`, then `‖T(x,y)‖ ≤ M‖x‖‖y‖`. -/
theorem norm_L_le_of_norm_squareMap_le (T : SymmetricCubic V) {M : ℝ}
    (h : ∀ u, ‖T.squareMap u‖ ≤ M * ‖u‖ ^ 2) (x y : V) :
    ‖T.L x y‖ ≤ M * ‖x‖ * ‖y‖ := by
  -- for each `w`, `(a, b) ↦ ⟪w, T(a,b)⟫` is a symmetric bilinear form bounded by `M‖w‖`
  have hB : ∀ w : V, |⟪w, T.L x y⟫| ≤ (M * ‖w‖) * ‖x‖ * ‖y‖ := fun w =>
    abs_bilin_le_of_abs_diag_le ((T.L).compr₂ (innerₛₗ ℝ w))
      (fun a b => by simp [T.L_comm a b])
      (fun u => by
        simp only [LinearMap.compr₂_apply, innerₛₗ_apply_apply]
        calc |⟪w, T.L u u⟫| ≤ ‖w‖ * ‖T.L u u‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖w‖ * (M * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left (h u) (norm_nonneg _)
          _ = M * ‖w‖ * ‖u‖ ^ 2 := by ring) x y
  have hw := hB (T.L x y)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hw
  rcases eq_or_lt_of_le (norm_nonneg (T.L x y)) with h0 | hpos
  · rw [← h0]
    rcases le_or_gt 0 M with hM | hM
    · positivity
    · have hx := (norm_nonneg _).trans (h x)
      have h2 : ‖x‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      rw [pow_eq_zero_iff two_ne_zero |>.1 h2]; simp
  · nlinarith

/-- If `‖T(u,u)‖ ≤ M‖u‖²` for all `u`, then `|T(x,y,z)| ≤ M‖x‖‖y‖‖z‖`. -/
theorem abs_apply_le_of_norm_squareMap_le (T : SymmetricCubic V) {M : ℝ}
    (h : ∀ u, ‖T.squareMap u‖ ≤ M * ‖u‖ ^ 2) (x y z : V) :
    |T.apply x y z| ≤ M * ‖x‖ * ‖y‖ * ‖z‖ :=
  calc |T.apply x y z| = |⟪T.L x y, z⟫| := rfl
    _ ≤ ‖T.L x y‖ * ‖z‖ := abs_real_inner_le_norm _ _
    _ ≤ M * ‖x‖ * ‖y‖ * ‖z‖ :=
      mul_le_mul_of_nonneg_right (norm_L_le_of_norm_squareMap_le T h x y) (norm_nonneg _)

variable [FiniteDimensional ℝ V]

/-- The bilinear vector square `(x, y) ↦ T(x,y)` is jointly continuous. -/
theorem continuous_L₂ (T : SymmetricCubic V) : Continuous fun p : V × V => T.L p.1 p.2 := by
  let A : V →L[ℝ] V →L[ℝ] V :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ T.L)
  have hA : ∀ p : V × V, T.L p.1 p.2 = A p.1 p.2 := fun _ => rfl
  simp only [hA]
  exact (A.continuous.comp continuous_fst).clm_apply continuous_snd

/-- The diagonal `u ↦ T(u,u,u)` is continuous. -/
theorem continuous_apply_diag (T : SymmetricCubic V) : Continuous fun u : V => T.apply u u u :=
  ((continuous_L₂ T).comp (continuous_id.prodMk continuous_id)).inner continuous_id

/-- On a nonzero space some unit vector maximizes `‖T(x,x)‖` on the unit sphere. -/
theorem exists_unit_isMax_norm_squareMap [Nontrivial V] (T : SymmetricCubic V) :
    ∃ x₀ : V, ‖x₀‖ = 1 ∧ ∀ x, ‖x‖ = 1 → ‖T.squareMap x‖ ≤ ‖T.squareMap x₀‖ := by
  obtain ⟨x₀, hx₀s, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (((continuous_L₂ T).comp (continuous_id.prodMk continuous_id)).norm.continuousOn)
  exact ⟨x₀, mem_sphere_zero_iff_norm.1 hx₀s,
    fun x hx => isMaxOn_iff.1 hmax x (mem_sphere_zero_iff_norm.2 hx)⟩

/-- Diagonal attainment (the core of Banach's theorem): if a unit vector `x₀` maximizes
`‖T(x,x)‖` on the unit sphere, then the maximum value is attained by `T(z,z,z)` at some
unit `z`. -/
theorem exists_unit_apply_eq_of_isMaxOn (T : SymmetricCubic V) {x₀ : V} (hx₀ : ‖x₀‖ = 1)
    (hmax : ∀ x, ‖x‖ = 1 → ‖T.squareMap x‖ ≤ ‖T.squareMap x₀‖) :
    ∃ z : V, ‖z‖ = 1 ∧ T.apply z z z = ‖T.squareMap x₀‖ := by
  obtain ⟨M, hMdef⟩ : ∃ M, ‖T.squareMap x₀‖ = M := ⟨_, rfl⟩
  rw [hMdef] at hmax ⊢
  have hsq := norm_squareMap_le_of_unit T hmax
  have hL := norm_L_le_of_norm_squareMap_le T hsq
  rcases eq_or_lt_of_le (hMdef ▸ norm_nonneg (T.squareMap x₀) : 0 ≤ M) with hM0 | hMpos
  · -- `M = 0`: then `T(x₀,x₀) = 0`
    refine ⟨x₀, hx₀, ?_⟩
    have h0 : T.squareMap x₀ = 0 := norm_eq_zero.1 (hMdef.trans hM0.symm)
    show ⟪T.squareMap x₀, x₀⟫ = M
    rw [h0, inner_zero_left, ← hM0]
  -- the compact set of unit pairs `(x, y)` with `T(x,x,y) = M`
  let S : Set (V × V) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ T.apply p.1 p.1 p.2 = M}
  have hcont : Continuous fun p : V × V => T.apply p.1 p.1 p.2 :=
    ((continuous_L₂ T).comp (continuous_fst.prodMk continuous_fst)).inner continuous_snd
  have hSc : IsCompact S := by
    refine ((isCompact_sphere (0 : V) 1).prod (isCompact_sphere (0 : V) 1)).of_isClosed_subset
      ((isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isClosed_eq (continuous_norm.comp continuous_snd) continuous_const).inter
          (isClosed_eq hcont continuous_const))) ?_
    intro p hp
    exact ⟨mem_sphere_zero_iff_norm.2 hp.1, mem_sphere_zero_iff_norm.2 hp.2.1⟩
  have hne : S.Nonempty := by
    refine ⟨(x₀, M⁻¹ • T.squareMap x₀), hx₀, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hMpos, hMdef, inv_mul_cancel₀ hMpos.ne']
    · show ⟪T.squareMap x₀, M⁻¹ • T.squareMap x₀⟫ = M
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hMdef]
      field_simp
  -- maximize `⟪x, y⟫` on `S`
  obtain ⟨⟨x, y⟩, hS, hmaxS⟩ := hSc.exists_isMaxOn hne
    (continuous_inner (𝕜 := ℝ) (E := V)).continuousOn
  obtain ⟨hx, hy, hxy⟩ := hS
  have hx : ‖x‖ = 1 := hx
  have hy : ‖y‖ = 1 := hy
  have hxy : T.apply x x y = M := hxy
  have hmaxS' : ∀ a b : V, ‖a‖ = 1 → ‖b‖ = 1 → T.apply a a b = M → ⟪a, b⟫ ≤ ⟪x, y⟫ :=
    fun a b ha hb hab => isMaxOn_iff.1 hmaxS (a, b) ⟨ha, hb, hab⟩
  -- equality in Cauchy–Schwarz: `T(x,x) = M y` and `T(x,y) = M x`
  have hTxx : T.squareMap x = M • y :=
    eq_smul_of_inner_eq_of_norm_le (by simpa [hx] using hsq x) hy hxy
  have hTxy : T.L x y = M • x :=
    eq_smul_of_inner_eq_of_norm_le (by simpa [hx, hy] using hL x y) hx
      ((T.apply_swap₂₃ x y x).trans hxy)
  set c := ⟪x, y⟫ with hc
  have hc1 : |c| ≤ 1 := by simpa [hx, hy] using abs_real_inner_le_norm x y
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  rcases (abs_le.1 hc1).1.eq_or_lt with hcm | hcm
  · -- `c = -1`: `y = -x`, and `-x` attains `M` on the diagonal
    have hyx : y = -x := by
      have : ‖x + y‖ ^ 2 = 0 := by rw [norm_add_sq_real, hx, hy, ← hc, ← hcm]; norm_num
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    refine ⟨-x, by rw [norm_neg, hx], ?_⟩
    rw [← neg_one_smul ℝ x, apply_smul_diag]
    rw [hyx, ← neg_one_smul ℝ x, apply_smul₃] at hxy
    linarith
  rcases (abs_le.1 hc1).2.eq_or_lt with hcp | hcp
  · -- `c = 1`: `y = x`
    have hyx : x = y := by
      have : ‖x - y‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hx, hy, ← hc, hcp]; norm_num
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
    exact ⟨x, hx, by rw [← hyx] at hxy; exact hxy⟩
  -- `-1 < c < 1`: the pair `((x+y)/‖x+y‖, x)` lies in `S` with larger inner product
  exfalso
  have hs2 : ‖x + y‖ ^ 2 = 2 + 2 * c := by rw [norm_add_sq_real, hx, hy, ← hc]; ring
  have hs : 0 < ‖x + y‖ := by
    rcases (norm_nonneg (x + y)).eq_or_lt with h | h
    · rw [← h] at hs2; linarith
    · exact h
  have hxy0 : x + y ≠ 0 := norm_pos_iff.1 hs
  have hexp : T.apply (x + y) (x + y) x = M * (2 + 2 * c) := by
    have e1 : T.apply x x x = M * c := by
      show ⟪T.squareMap x, x⟫ = _; rw [hTxx, real_inner_smul_left, real_inner_comm, ← hc]
    have e2 : T.apply x y x = M := by
      show ⟪T.L x y, x⟫ = _; rw [hTxy, real_inner_smul_left, hxx, mul_one]
    have e3 : T.apply y x x = M := by rw [T.apply_swap₁₂, e2]
    have e4 : T.apply y y x = M * c := by
      rw [T.apply_swap₂₃, T.apply_swap₁₂]
      show ⟪T.L x y, y⟫ = _; rw [hTxy, real_inner_smul_left, ← hc]
    simp only [apply_add₁, apply_add₂, e1, e2, e3, e4]; ring
  have hz := hmaxS' (‖x + y‖⁻¹ • (x + y)) x
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne']) hx (by
    rw [apply_smul₁, apply_smul₂, hexp, ← hs2]; field_simp)
  rw [real_inner_smul_left, inner_add_left, hxx, real_inner_comm, ← hc] at hz
  -- `(1 + c)/‖x+y‖ ≤ c` is impossible for `-1 < c < 1`
  have h1 : 1 + c ≤ c * ‖x + y‖ := by
    rw [inv_mul_le_iff₀ hs] at hz; linarith
  rcases le_or_gt c 0 with hc0 | hc0
  · nlinarith
  · have h2 : (1 + c) ^ 2 ≤ c ^ 2 * (2 + 2 * c) := by
      rw [← hs2]; nlinarith
    nlinarith

/-! ### Banach's theorem -/

/-- Square form of Banach's theorem (Theorem 5.3; Banach 1938, §3, Hilfssatz 2): if
`|T(u,u,u)| ≤ m‖u‖³` for every `u`, then `‖T(x,x)‖ ≤ m‖x‖²`. -/
theorem norm_squareMap_le_of_abs_diag_le (T : SymmetricCubic V) {m : ℝ}
    (h : ∀ u, |T.apply u u u| ≤ m * ‖u‖ ^ 3) (x : V) :
    ‖T.squareMap x‖ ≤ m * ‖x‖ ^ 2 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp [Subsingleton.elim x 0, SymmetricCubic.squareMap]
  obtain ⟨x₀, hx₀, hmax⟩ := exists_unit_isMax_norm_squareMap T
  obtain ⟨z, hz, hzM⟩ := exists_unit_apply_eq_of_isMaxOn T hx₀ hmax
  -- the maximum of `‖T(x,x)‖` is a diagonal value, hence at most `m`
  have hMm : ‖T.squareMap x₀‖ ≤ m := by
    have := h z
    rw [hz, hzM] at this
    simpa using (le_abs_self _).trans this
  exact norm_squareMap_le_of_unit T (fun u hu => (hmax u hu).trans hMm) x

/-- Banach's theorem (Theorem 5.3; Banach 1938, §3, Hilfssatz 2) in homogeneous form: if
`|T(u,u,u)| ≤ m‖u‖³` for every `u`, then `|T(x,y,z)| ≤ m‖x‖‖y‖‖z‖`. -/
theorem abs_apply_le_of_abs_diag_le (T : SymmetricCubic V) {m : ℝ}
    (h : ∀ u, |T.apply u u u| ≤ m * ‖u‖ ^ 3) (x y z : V) :
    |T.apply x y z| ≤ m * ‖x‖ * ‖y‖ * ‖z‖ :=
  abs_apply_le_of_norm_squareMap_le T (norm_squareMap_le_of_abs_diag_le T h) x y z

/-- Vector form of Banach's theorem: `‖T(x,y)‖ ≤ m‖x‖‖y‖` under the diagonal bound. -/
theorem norm_L_le_of_abs_diag_le (T : SymmetricCubic V) {m : ℝ}
    (h : ∀ u, |T.apply u u u| ≤ m * ‖u‖ ^ 3) (x y : V) :
    ‖T.L x y‖ ≤ m * ‖x‖ * ‖y‖ :=
  norm_L_le_of_norm_squareMap_le T (norm_squareMap_le_of_abs_diag_le T h) x y

/-- Banach's theorem (Theorem 5.3) for a symmetric trilinear form given as an iterated linear
map: if `|f(u,u,u)| ≤ m‖u‖³` for all `u` then `|f(x,y,z)| ≤ m‖x‖‖y‖‖z‖`. -/
theorem abs_trilinear_le_of_abs_diag_le (f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (comm : ∀ x y z, f x y z = f y x z) (assoc : ∀ x y z, f x y z = f x z y) {m : ℝ}
    (h : ∀ u, |f u u u| ≤ m * ‖u‖ ^ 3) (x y z : V) :
    |f x y z| ≤ m * ‖x‖ * ‖y‖ * ‖z‖ := by
  simpa using abs_apply_le_of_abs_diag_le (ofPolarization f comm assoc) (by simpa using h) x y z

/-! ### The largest absolute value on equal unit arguments -/

/-- The supremum of `|T(u,u,u)|` over the unit sphere (zero on the zero space). -/
noncomputable def diagSup (T : SymmetricCubic V) : ℝ :=
  ⨆ u : Metric.sphere (0 : V) 1, |T.apply u u u|

/-- The values `|T(u,u,u)|` on the unit sphere are bounded above. -/
theorem bddAbove_abs_apply_diag (T : SymmetricCubic V) :
    BddAbove (Set.range fun u : Metric.sphere (0 : V) 1 => |T.apply u u u|) := by
  have : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  exact (isCompact_range (((continuous_apply_diag T).comp continuous_subtype_val).abs)).bddAbove

omit [FiniteDimensional ℝ V] in
/-- The supremum of `|T(u,u,u)|` over the unit sphere is nonnegative. -/
theorem diagSup_nonneg (T : SymmetricCubic V) : 0 ≤ diagSup T :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- The diagonal bound with constant `diagSup T`, in homogeneous form. -/
theorem abs_apply_diag_le_diagSup (T : SymmetricCubic V) (u : V) :
    |T.apply u u u| ≤ diagSup T * ‖u‖ ^ 3 :=
  abs_apply_diag_le_of_unit T (fun x hx =>
    le_ciSup (f := fun u : Metric.sphere (0 : V) 1 => |T.apply u u u|)
      (bddAbove_abs_apply_diag T) ⟨x, mem_sphere_zero_iff_norm.2 hx⟩) u

/-- Banach's theorem (Theorem 5.3): `|T(x,y,z)| ≤ (⨆_{‖u‖=1} |T(u,u,u)|)‖x‖‖y‖‖z‖`. -/
theorem abs_apply_le_diagSup (T : SymmetricCubic V) (x y z : V) :
    |T.apply x y z| ≤ diagSup T * ‖x‖ * ‖y‖ * ‖z‖ :=
  abs_apply_le_of_abs_diag_le T (abs_apply_diag_le_diagSup T) x y z

/-- `‖T(x,y)‖ ≤ (⨆_{‖u‖=1} |T(u,u,u)|)‖x‖‖y‖`. -/
theorem norm_L_le_diagSup (T : SymmetricCubic V) (x y : V) :
    ‖T.L x y‖ ≤ diagSup T * ‖x‖ * ‖y‖ :=
  norm_L_le_of_abs_diag_le T (abs_apply_diag_le_diagSup T) x y

/-- `‖T(x,x)‖ ≤ (⨆_{‖u‖=1} |T(u,u,u)|)‖x‖²`. -/
theorem norm_squareMap_le_diagSup (T : SymmetricCubic V) (x : V) :
    ‖T.squareMap x‖ ≤ diagSup T * ‖x‖ ^ 2 :=
  norm_squareMap_le_of_abs_diag_le T (abs_apply_diag_le_diagSup T) x

/-- Attainment in Banach's theorem (Theorem 5.3): on a nonzero space some unit `e` has
`T(e,e,e) = ⨆_{‖u‖=1} |T(u,u,u)|` (with the sign `+`). -/
theorem exists_unit_apply_eq_diagSup [Nontrivial V] (T : SymmetricCubic V) :
    ∃ e : V, ‖e‖ = 1 ∧ T.apply e e e = diagSup T := by
  obtain ⟨x₀, hx₀, hmax⟩ := exists_unit_isMax_norm_squareMap T
  obtain ⟨z, hz, hzM⟩ := exists_unit_apply_eq_of_isMaxOn T hx₀ hmax
  refine ⟨z, hz, le_antisymm ((le_abs_self _).trans (le_ciSup (bddAbove_abs_apply_diag T)
    (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Metric.sphere (0 : V) 1))) ?_⟩
  have : Nonempty (Metric.sphere (0 : V) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  -- each diagonal value is at most the maximum of `‖T(x,x)‖`
  refine ciSup_le fun u => ?_
  have hu : ‖(u : V)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  calc |T.apply u u u| = |⟪T.squareMap u, u⟫| := rfl
    _ ≤ ‖T.squareMap u‖ * ‖(u : V)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖T.squareMap x₀‖ := by rw [hu, mul_one]; exact hmax u hu
    _ = T.apply z z z := hzM.symm

/-- First claim of the paper's Remark 3.4: the suprema of `‖T(u,u)‖` and of `|T(u,u,u)|`
over the unit sphere agree. -/
theorem iSup_norm_squareMap_eq_diagSup (T : SymmetricCubic V) :
    (⨆ u : Metric.sphere (0 : V) 1, ‖T.squareMap u‖) = diagSup T := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : IsEmpty (Metric.sphere (0 : V) 1) :=
      ⟨fun u => by have := mem_sphere_zero_iff_norm.1 u.2; simp [Subsingleton.elim (u : V) 0] at this⟩
    simp [diagSup]
  have : Nonempty (Metric.sphere (0 : V) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hb : ∀ u : Metric.sphere (0 : V) 1, ‖T.squareMap u‖ ≤ diagSup T := fun u => by
    simpa [mem_sphere_zero_iff_norm.1 u.2] using norm_squareMap_le_diagSup T u
  refine le_antisymm (ciSup_le hb) ?_
  obtain ⟨e, he, hTe⟩ := exists_unit_apply_eq_diagSup T
  calc diagSup T = T.apply e e e := hTe.symm
    _ ≤ |⟪T.squareMap e, e⟫| := le_abs_self _
    _ ≤ ‖T.squareMap e‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ = ‖T.squareMap e‖ := by rw [he, mul_one]
    _ ≤ ⨆ u : Metric.sphere (0 : V) 1, ‖T.squareMap u‖ :=
      le_ciSup (f := fun u : Metric.sphere (0 : V) 1 => ‖T.squareMap u‖)
        ⟨diagSup T, by rintro _ ⟨u, rfl⟩; exact hb u⟩ ⟨e, mem_sphere_zero_iff_norm.2 he⟩

/-- At any unit maximizer `e` of `x ↦ T(x,x,x)` on the unit sphere, `T(e,e) = T(e,e,e) • e`.
This replaces a Lagrange-multiplier step: it follows from Banach's theorem and equality in
Cauchy–Schwarz. -/
theorem squareMap_eq_of_isMaxOn (T : SymmetricCubic V) {e : V} (he : ‖e‖ = 1)
    (hmax : ∀ x, ‖x‖ = 1 → T.apply x x x ≤ T.apply e e e) :
    T.squareMap e = T.apply e e e • e := by
  -- by oddness the maximum of `T(x,x,x)` also bounds `|T(x,x,x)|`
  have hunit : ∀ x : V, ‖x‖ = 1 → |T.apply x x x| ≤ T.apply e e e := fun x hx => by
    have h1 := hmax x hx
    have h2 := hmax (-x) (by rw [norm_neg, hx])
    rw [← neg_one_smul ℝ x, apply_smul_diag] at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  have hsq := norm_squareMap_le_of_abs_diag_le T (abs_apply_diag_le_of_unit T hunit) e
  rw [he, one_pow, mul_one] at hsq
  exact eq_smul_of_inner_eq_of_norm_le hsq he rfl

end CubicRigidity
