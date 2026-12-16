module

public import ThirteenPlanes.CubicMetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Basic.Real.Pointwise

/-!
# The averaging bound and the uniform relative deviation

For a real symmetric cubic `T` on a finite-dimensional real inner product space `V` of dimension
`n`, write `T(x,x)` for its vector square (`ThirteenPlanes.SymmetricCubic.squareMap`) and `‖T‖`
for the Frobenius norm of its coefficients (the inner product of `ThirteenPlanes.CubicMetric`).

* `N n = n(n+2)/2`, the squared Frobenius norm of a normalized Cartan cubic in dimension `n`;
* `reference T = r_T = ‖T‖²/N`, the averaging lower bound for the peak of `‖T(x,x)‖²` on the
  unit sphere;
* `peak T = sup_{‖x‖=1} ‖T(x,x)‖²`;
* `deviation T = δ(T) = sup_{‖x‖=1} |‖T(x,x)‖²/r_T − 1|` (paper, Definition 2.1);
* `energy T x = V_T(x) = ‖T(x,x)‖²/8`;
* `cubicForm T x = f_T(x) = ⟪T(x,x), x⟫` and `UnitMax T e`, a unit maximizer of `f_T` on the
  sphere.

Main results: attainment of the suprema on the sphere (for `0 < n`), the homogeneous bounds
`‖T(x,x)‖² ≤ peak T · ‖x‖⁴` and `|‖T(x,x)‖² − r_T‖x‖⁴| ≤ δ(T) r_T ‖x‖⁴`, invariance of `δ` under
nonzero scaling and under pullback by linear isometry equivalences, `peak (c • T) = c² peak T`,
existence of a unit maximizer of the cubic form, and continuity of `δ` on nonzero cubics.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Metric Set

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-- The squared Frobenius norm `N = n(n+2)/2` of a normalized Cartan cubic in dimension `n`. -/
def N (n : ℕ) : ℝ := n * ((n : ℝ) + 2) / 2

theorem N_nonneg (n : ℕ) : 0 ≤ N n := by
  unfold N; positivity

theorem N_pos {n : ℕ} (hn : 0 < n) : 0 < N n := by
  unfold N
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Suprema of continuous functions over the unit sphere -/

section SphereSup

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem mem_unitSphere_iff {x : V} : x ∈ sphere (0 : V) 1 ↔ ‖x‖ = 1 := mem_sphere_zero_iff_norm

/-- A continuous function is bounded above on the unit sphere (a compact set). -/
theorem bddAbove_sphere {f : V → ℝ} (hf : Continuous f) :
    BddAbove (range fun x : sphere (0 : V) 1 => f x) := by
  rw [← Set.image_eq_range]
  exact (isCompact_sphere (0 : V) 1).bddAbove_image hf.continuousOn

/-- Each value on the unit sphere is at most the supremum over the sphere. -/
theorem le_sphereSup {f : V → ℝ} (hf : Continuous f) {x : V} (hx : ‖x‖ = 1) :
    f x ≤ ⨆ y : sphere (0 : V) 1, f y :=
  le_ciSup (f := fun y : sphere (0 : V) 1 => f y) (bddAbove_sphere hf)
    ⟨x, mem_unitSphere_iff.mpr hx⟩

/-- In positive dimension the supremum of a continuous function over the unit sphere is
attained. -/
theorem exists_sphereSup_eq {f : V → ℝ} (hf : Continuous f) (hn : 0 < Module.finrank ℝ V) :
    ∃ x : V, ‖x‖ = 1 ∧ f x = ⨆ y : sphere (0 : V) 1, f y := by
  have : Nontrivial V := Module.finrank_pos_iff.mp hn
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hf.continuousOn
  have : Nonempty (sphere (0 : V) 1) := ⟨⟨x, hx⟩⟩
  refine ⟨x, mem_unitSphere_iff.mp hx, le_antisymm (le_sphereSup hf (mem_unitSphere_iff.mp hx)) ?_⟩
  exact ciSup_le fun y => hmax y.2

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- An upper bound on the sphere bounds the supremum (a nonnegative bound also covers the empty
sphere of the zero space, where the supremum is `0`). -/
theorem sphereSup_le {f : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : V, ‖x‖ = 1 → f x ≤ c) :
    (⨆ y : sphere (0 : V) 1, f y) ≤ c :=
  Real.iSup_le (fun y => h y (mem_unitSphere_iff.mp y.2)) hc

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The supremum over the sphere of a nonnegative function is nonnegative. -/
theorem sphereSup_nonneg {f : V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ ⨆ y : sphere (0 : V) 1, f y :=
  Real.iSup_nonneg fun y => h y

omit [FiniteDimensional ℝ V] in
/-- Every nonzero vector is its norm times a unit vector. -/
theorem exists_unit_eq_norm_smul {x : V} (hx : x ≠ 0) : ∃ u : V, ‖u‖ = 1 ∧ x = ‖x‖ • u := by
  refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

end SphereSup

/-! ### Definitions -/

/-- The averaging lower bound `r_T = ‖T‖²_F / N` for the peak of `‖T(x,x)‖²` on the unit sphere
(paper, Definition 2.1). -/
def reference (T : SymmetricCubic V) : ℝ := ‖T‖ ^ 2 / N (Module.finrank ℝ V)

/-- The peak squared response `sup_{‖x‖=1} ‖T(x,x)‖²` (paper, Definition 2.1). -/
def peak (T : SymmetricCubic V) : ℝ := ⨆ x : sphere (0 : V) 1, ‖T.squareMap x‖ ^ 2

/-- The uniform relative deviation `δ(T) = sup_{‖x‖=1} |‖T(x,x)‖²/r_T − 1|` of the squared
response from the averaging bound (paper, Definition 2.1). Meaningful for `T ≠ 0`. -/
def deviation (T : SymmetricCubic V) : ℝ :=
  ⨆ x : sphere (0 : V) 1, |‖T.squareMap x‖ ^ 2 / reference T - 1|

/-- The energy `V_T(x) = ‖T(x,x)‖²/8` (paper, Definition 2.1). -/
def energy (T : SymmetricCubic V) (x : V) : ℝ := ‖T.squareMap x‖ ^ 2 / 8

/-- The cubic form `f_T(x) = ⟪T(x,x), x⟫ = T(x,x,x)`. -/
def cubicForm (T : SymmetricCubic V) (x : V) : ℝ := T.apply x x x

/-- `e` is a unit vector maximizing the cubic form `f_T` on the unit sphere. -/
def UnitMax (T : SymmetricCubic V) (e : V) : Prop :=
  ‖e‖ = 1 ∧ ∀ x : V, ‖x‖ = 1 → cubicForm T x ≤ cubicForm T e

/-! ### Elementary identities -/

omit [FiniteDimensional ℝ V] in
theorem cubicForm_eq_inner (T : SymmetricCubic V) (x : V) :
    cubicForm T x = ⟪T.squareMap x, x⟫ := rfl

omit [FiniteDimensional ℝ V] in
/-- The vector square is quadratic: `T(cx,cx) = c² T(x,x)`. -/
theorem squareMap_smul_vector (T : SymmetricCubic V) (c : ℝ) (x : V) :
    T.squareMap (c • x) = c ^ 2 • T.squareMap x := by
  simp only [squareMap, map_smul, LinearMap.smul_apply, smul_smul, pow_two]

omit [FiniteDimensional ℝ V] in
theorem norm_squareMap_sq_smul_vector (T : SymmetricCubic V) (c : ℝ) (x : V) :
    ‖T.squareMap (c • x)‖ ^ 2 = c ^ 4 * ‖T.squareMap x‖ ^ 2 := by
  rw [squareMap_smul_vector, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
  ring

omit [FiniteDimensional ℝ V] in
theorem norm_squareMap_sq_smul (c : ℝ) (T : SymmetricCubic V) (x : V) :
    ‖(c • T).squareMap x‖ ^ 2 = c ^ 2 * ‖T.squareMap x‖ ^ 2 := by
  rw [squareMap_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

omit [FiniteDimensional ℝ V] in
theorem squareMap_zero_vector (T : SymmetricCubic V) : T.squareMap 0 = 0 := by
  simp [squareMap]

omit [FiniteDimensional ℝ V] in
/-- For `x ≠ 0`, `‖T(x,x)‖² = ‖x‖⁴ ‖T(u,u)‖²` with `u = x/‖x‖` a unit vector. -/
theorem exists_unit_norm_squareMap_sq (T : SymmetricCubic V) {x : V} (hx : x ≠ 0) :
    ∃ u : V, ‖u‖ = 1 ∧ ‖T.squareMap x‖ ^ 2 = ‖x‖ ^ 4 * ‖T.squareMap u‖ ^ 2 := by
  obtain ⟨u, hu, hxu⟩ := exists_unit_eq_norm_smul hx
  refine ⟨u, hu, ?_⟩
  conv_lhs => rw [hxu]
  rw [norm_squareMap_sq_smul_vector]

/-- A nonzero cubic lives on a space of positive dimension. -/
theorem finrank_pos_of_ne_zero {T : SymmetricCubic V} (hT : T ≠ 0) :
    0 < Module.finrank ℝ V := by
  by_contra h
  have h0 : Module.finrank ℝ V = 0 := by omega
  have : Subsingleton V := Module.finrank_zero_iff.mp h0
  apply hT
  apply SymmetricCubic.ext
  intro x y z
  rw [Subsingleton.elim x 0]
  simp [apply]

theorem reference_nonneg (T : SymmetricCubic V) : 0 ≤ reference T :=
  div_nonneg (sq_nonneg _) (N_nonneg _)

theorem reference_pos {T : SymmetricCubic V} (hT : T ≠ 0) : 0 < reference T :=
  div_pos (pow_pos (norm_pos_iff.mpr hT) 2) (N_pos (finrank_pos_of_ne_zero hT))

theorem reference_smul (c : ℝ) (T : SymmetricCubic V) :
    reference (c • T) = c ^ 2 * reference T := by
  rw [reference, reference, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]

/-! ### Continuity -/

/-- The vector square `x ↦ T(x,x)` is continuous. -/
theorem continuous_squareMap (T : SymmetricCubic V) : Continuous T.squareMap := by
  let B : V →L[ℝ] V →L[ℝ] V := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] V) ≃ₗ[ℝ] V →L[ℝ] V).toLinearMap ∘ₗ T.L)
  have hB : T.squareMap = fun x => B x x := rfl
  rw [hB]
  exact B.continuous.clm_apply continuous_id

/-- The squared response `x ↦ ‖T(x,x)‖²` is continuous. -/
theorem continuous_norm_squareMap_sq (T : SymmetricCubic V) :
    Continuous fun x => ‖T.squareMap x‖ ^ 2 :=
  (continuous_squareMap T).norm.pow 2

/-- The cubic form `f_T` is continuous. -/
theorem continuous_cubicForm (T : SymmetricCubic V) : Continuous (cubicForm T) :=
  (continuous_squareMap T).inner continuous_id

theorem continuous_deviationIntegrand (T : SymmetricCubic V) :
    Continuous fun x => |‖T.squareMap x‖ ^ 2 / reference T - 1| :=
  (((continuous_norm_squareMap_sq T).div_const _).sub continuous_const).abs

/-! ### The peak -/

omit [FiniteDimensional ℝ V] in
theorem peak_nonneg (T : SymmetricCubic V) : 0 ≤ peak T :=
  sphereSup_nonneg (f := fun x => ‖T.squareMap x‖ ^ 2) fun _ => sq_nonneg _

theorem norm_squareMap_sq_le_peak_of_unit (T : SymmetricCubic V) {x : V} (hx : ‖x‖ = 1) :
    ‖T.squareMap x‖ ^ 2 ≤ peak T :=
  le_sphereSup (continuous_norm_squareMap_sq T) hx

/-- The homogeneous peak bound `‖T(x,x)‖² ≤ peak T · ‖x‖⁴`. -/
theorem norm_squareMap_sq_le_peak (T : SymmetricCubic V) (x : V) :
    ‖T.squareMap x‖ ^ 2 ≤ peak T * ‖x‖ ^ 4 := by
  by_cases hx : x = 0
  · subst hx
    simp [squareMap_zero_vector]
  obtain ⟨u, hu, hxu⟩ := exists_unit_norm_squareMap_sq T hx
  rw [hxu, mul_comm (peak T)]
  exact mul_le_mul_of_nonneg_left (norm_squareMap_sq_le_peak_of_unit T hu) (by positivity)

/-- In positive dimension the peak is attained on the unit sphere. -/
theorem exists_peak_eq (T : SymmetricCubic V) (hn : 0 < Module.finrank ℝ V) :
    ∃ x : V, ‖x‖ = 1 ∧ ‖T.squareMap x‖ ^ 2 = peak T :=
  exists_sphereSup_eq (continuous_norm_squareMap_sq T) hn

omit [FiniteDimensional ℝ V] in
/-- `peak (c • T) = c² peak T`. -/
theorem peak_smul (c : ℝ) (T : SymmetricCubic V) : peak (c • T) = c ^ 2 * peak T := by
  simp only [peak, norm_squareMap_sq_smul]
  rw [Real.mul_iSup_of_nonneg (sq_nonneg c)]

/-! ### The deviation -/

theorem deviation_nonneg (T : SymmetricCubic V) : 0 ≤ deviation T :=
  sphereSup_nonneg (f := fun x => |‖T.squareMap x‖ ^ 2 / reference T - 1|) fun _ => abs_nonneg _

theorem abs_div_reference_sub_one_le_deviation (T : SymmetricCubic V) {x : V} (hx : ‖x‖ = 1) :
    |‖T.squareMap x‖ ^ 2 / reference T - 1| ≤ deviation T :=
  le_sphereSup (continuous_deviationIntegrand T) hx

/-- In positive dimension the deviation is attained on the unit sphere. -/
theorem exists_deviation_eq (T : SymmetricCubic V) (hn : 0 < Module.finrank ℝ V) :
    ∃ x : V, ‖x‖ = 1 ∧ |‖T.squareMap x‖ ^ 2 / reference T - 1| = deviation T :=
  exists_sphereSup_eq (continuous_deviationIntegrand T) hn

/-- The two-sided homogeneous bound `|‖T(x,x)‖² − r_T ‖x‖⁴| ≤ δ(T) r_T ‖x‖⁴` for `T ≠ 0`. -/
theorem abs_norm_squareMap_sq_sub_le {T : SymmetricCubic V} (hT : T ≠ 0) (x : V) :
    |‖T.squareMap x‖ ^ 2 - reference T * ‖x‖ ^ 4| ≤ deviation T * reference T * ‖x‖ ^ 4 := by
  by_cases hx : x = 0
  · subst hx
    simp [squareMap_zero_vector]
  have hr := reference_pos hT
  obtain ⟨u, hu, hxu⟩ := exists_unit_norm_squareMap_sq T hx
  have hdev := abs_div_reference_sub_one_le_deviation T hu
  have key : ‖x‖ ^ 4 * ‖T.squareMap u‖ ^ 2 - reference T * ‖x‖ ^ 4 =
      (‖x‖ ^ 4 * reference T) * (‖T.squareMap u‖ ^ 2 / reference T - 1) := by
    field_simp
  rw [hxu, key, abs_mul, abs_of_nonneg (by positivity)]
  calc ‖x‖ ^ 4 * reference T * |‖T.squareMap u‖ ^ 2 / reference T - 1|
      ≤ ‖x‖ ^ 4 * reference T * deviation T :=
        mul_le_mul_of_nonneg_left hdev (by positivity)
    _ = deviation T * reference T * ‖x‖ ^ 4 := by ring

/-- The deviation is invariant under nonzero scaling of the cubic. -/
theorem deviation_smul {c : ℝ} (hc : c ≠ 0) (T : SymmetricCubic V) :
    deviation (c • T) = deviation T := by
  unfold deviation
  refine iSup_congr fun x => ?_
  rw [norm_squareMap_sq_smul, reference_smul, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-! ### Pullback by linear isometry equivalences -/

section Pullback

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] in
/-- The vector square of a pulled-back cubic: `(I^*T)(x,x) = I⁻¹ T(Ix, Ix)`. -/
theorem squareMap_pullback (T : SymmetricCubic V) (I : W ≃ₗᵢ[ℝ] V) (x : W) :
    (T.pullback I.toLinearMap).squareMap x = I.symm (T.squareMap (I x)) := by
  apply ext_inner_right ℝ
  intro z
  have h1 : ⟪(T.pullback I.toLinearMap).squareMap x, z⟫ =
      (T.pullback I.toLinearMap).apply x x z := rfl
  rw [h1, pullback_apply]
  rw [← I.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rfl

omit [FiniteDimensional ℝ V] in
theorem norm_squareMap_pullback (T : SymmetricCubic V) (I : W ≃ₗᵢ[ℝ] V) (x : W) :
    ‖(T.pullback I.toLinearMap).squareMap x‖ = ‖T.squareMap (I x)‖ := by
  rw [squareMap_pullback, LinearIsometryEquiv.norm_map]

/-- Pullback by a linear isometry equivalence preserves the Frobenius norm. -/
theorem norm_pullback (T : SymmetricCubic V) (I : W ≃ₗᵢ[ℝ] V) :
    ‖T.pullback I.toLinearMap‖ = ‖T‖ := by
  let b := stdOrthonormalBasis ℝ W
  have h : (T.pullback I.toLinearMap).tensorPairing (T.pullback I.toLinearMap) =
      T.tensorPairing T := by
    rw [tensorPairing_eq_sum b, tensorPairing_eq_sum (b.map I)]
    simp [coefficient, pullback_apply, OrthonormalBasis.map_apply]
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_eq_tensorPairing,
    inner_eq_tensorPairing, h]

theorem reference_pullback (T : SymmetricCubic V) (I : W ≃ₗᵢ[ℝ] V) :
    reference (T.pullback I.toLinearMap) = reference T := by
  rw [reference, reference, norm_pullback, I.toLinearEquiv.finrank_eq]

/-- The equivalence of unit spheres induced by a linear isometry equivalence. -/
def sphereEquiv (I : W ≃ₗᵢ[ℝ] V) : sphere (0 : W) 1 ≃ sphere (0 : V) 1 where
  toFun x := ⟨I x, by simp⟩
  invFun y := ⟨I.symm y, by simp⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp

/-- The deviation is invariant under pullback by a linear isometry equivalence. -/
theorem deviation_pullback (T : SymmetricCubic V) (I : W ≃ₗᵢ[ℝ] V) :
    deviation (T.pullback I.toLinearMap) = deviation T := by
  unfold deviation
  rw [reference_pullback]
  simp_rw [norm_squareMap_pullback]
  exact (sphereEquiv I).iSup_comp
    (g := fun y : sphere (0 : V) 1 => |‖T.squareMap y‖ ^ 2 / reference T - 1|)

omit [FiniteDimensional ℝ V] in
/-- The peak is invariant under pullback by a linear isometry equivalence. -/
theorem peak_pullback (T : SymmetricCubic V) (I : W ≃ₗᵢ[ℝ] V) :
    peak (T.pullback I.toLinearMap) = peak T := by
  unfold peak
  simp_rw [norm_squareMap_pullback]
  exact (sphereEquiv I).iSup_comp (g := fun y : sphere (0 : V) 1 => ‖T.squareMap y‖ ^ 2)

end Pullback

/-! ### Maximizers of the cubic form -/

/-- In positive dimension the cubic form has a unit maximizer on the sphere. -/
theorem exists_unitMax (T : SymmetricCubic V) (hn : 0 < Module.finrank ℝ V) :
    ∃ e : V, UnitMax T e := by
  have : Nontrivial V := Module.finrank_pos_iff.mp hn
  obtain ⟨e, he, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (continuous_cubicForm T).continuousOn
  exact ⟨e, mem_unitSphere_iff.mp he, fun x hx => hmax (mem_unitSphere_iff.mpr hx)⟩

end

end CubicRigidity
