module

public import CubicRigidity.Flow.Hessian
public import CubicRigidity.Flow.Shape
public import CubicRigidity.Floor.Classification
public import ThirteenPlanes.PencilFlow.Hessian.PointSpectrum

/-!
# The shape flow near a Cartan cubic, to second order

Let `C` lie on the Cartan orbit, put `k = √(2/(n+10))`, `B = kC` and let `H` be the Hessian of
the one-loop potential at the minimum point `B` (`hessianOperator` of cartan-cubic-planes). On the sphere
`‖T‖² = N` write `T = C + Z`. This file proves the two expansions used in Corollary 6.13:

* the sphere gradient of the excess is linear in `Z` to second order,
  `‖∇_S X(C + Z) − (4/(3k²)) H Z‖ ≤ K ‖Z‖²`;
* the excess is quadratic in `Z` to third order, `|X(C + Z) − (2/(3k²)) ⟪HZ, Z⟫| ≤ K ‖Z‖³`.

It also records that `H` is symmetric and fixes the radial direction, `H C = C`.

## Route

The gradient of `A` is `−rescaledField`, a polynomial map, so a second-order Taylor bound on a
ball (`exists_norm_sub_sub_fderiv_le`, from the mean value inequality applied twice) controls
`−rescaledField(B + kZ) − H(kZ)`; `rescaledField B = 0` at the floor. The cubic homogeneity
of `∇A₄` transports the bound to the sphere, where the radial part `½T` is removed by the
tangential projection and `⟪HZ, T⟫ = ⟪Z, C⟫ + ⟪HZ, Z⟫ = −‖Z‖²/2 + ⟪HZ, Z⟫` is quadratic.
For `X`, the sum of squares `X = ‖E(T)‖²`, the expansion `E(C + Z) = D_C Z + Q(Z)` and the
identity `⟪Z, HZ⟫ = (3k²/2)‖D_C Z‖²` give the cubic remainder.

## Main results

* `exists_norm_sub_sub_fderiv_le`: second-order Taylor bound on a ball.
* `hessianOperator_isSymmetric`, `hessianOperator_apply_self`.
* `exists_norm_sphereGradX_sub_le`, `exists_abs_X_sub_le`.

## References

* Earlier AI-generated work of the author: the companion to
  *On the planes of Cartan's cubics and the missing seven*,
  Proposition A.5(a). The Hessian formula at the floor is `hessianOperator_formula` in
  cartan-cubic-planes.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set Metric

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements
  ThirteenPlanes.PencilFlow.HessianBridge

/-! ### A second-order Taylor bound -/

/-- **Second-order Taylor bound on a ball.** For a `C²` map `f` between finite-dimensional real
normed spaces, there is `K ≥ 0` with `‖f(x + h) − f(x) − Df(x)h‖ ≤ K‖h‖²` for `‖h‖ ≤ R`. -/
theorem Rates.exists_norm_sub_sub_fderiv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ h, ‖h‖ ≤ R → ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ K * ‖h‖ ^ 2 := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨L, hL⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    (hf1.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max L 0, le_max_right _ _, fun h hh => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg h).trans hh
  -- the derivative is Lipschitz on the ball
  have hlip : ∀ y ∈ closedBall x R, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ max L 0 * ‖y - x‖ :=
    fun y hy => (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf1.differentiable one_ne_zero z)
      (fun z hz => (hL z hz).trans (le_max_left _ _)) (mem_closedBall_self hR) hy
  -- the remainder map
  set g : E → F := fun y => f y - fderiv ℝ f x y
  have hg : ∀ y, HasFDerivAt g (fderiv ℝ f y - fderiv ℝ f x) y := fun y =>
    ((hf.differentiable (by norm_num) y).hasFDerivAt).sub (fderiv ℝ f x).hasFDerivAt
  have hbound : ∀ y ∈ closedBall x ‖h‖, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ max L 0 * ‖h‖ :=
    fun y hy => (hlip y (closedBall_subset_closedBall hh hy)).trans
      (mul_le_mul_of_nonneg_left (by rwa [mem_closedBall, dist_eq_norm] at hy)
        (le_max_right _ _))
  have hmem : x + h ∈ closedBall x ‖h‖ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have h1 := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hg y).hasFDerivWithinAt) hbound (mem_closedBall_self (norm_nonneg h)) hmem
  have h2 : g (x + h) - g x = f (x + h) - f x - fderiv ℝ f x h := by
    simp only [g, map_add]; abel
  rw [h2, add_sub_cancel_left] at h1
  calc _ ≤ max L 0 * ‖h‖ * ‖h‖ := h1
    _ = max L 0 * ‖h‖ ^ 2 := by ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The Hessian at the floor -/

/-- `⟪τ*v, Z⟫ = ⟪v, h(Z)⟫`: the trace adjoint is the adjoint of the trace. -/
theorem inner_traceAdjoint_left (v : V) (Z : SymmetricCubic V) :
    ⟪traceAdjoint v, Z⟫ = ⟪v, cubicTrace Z⟫ := by
  rw [inner_cubicTrace]; rfl

/-- The Hessian of the potential at a minimum point `kC` is symmetric. -/
theorem hessianOperator_isSymmetric {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    (hessianOperator (Real.sqrt (kSq (Module.finrank ℝ V)) • C)).IsSymmetric := by
  have hfl := aFunction_floor_of_mem_orbit hC
  have hn := finrank_pos_of_mem_orbit hC
  intro Y Z
  rw [hessianOperator_formula hn hfl Y, hessianOperator_formula hn hfl Z,
    rotationAdjoint_projection hn hfl, rotationAdjoint_projection hn hfl]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_traceAdjoint_left,
    Submodule.inner_starProjection_left_eq_right]
  rw [real_inner_comm (traceAdjoint (cubicTrace Z)) Y, inner_traceAdjoint_left,
    real_inner_comm (cubicTrace Y) (cubicTrace Z)]

/-- The derivative of the gradient field `−rescaledField` at `B` is the Hessian operator. -/
theorem fderiv_neg_rescaledField_apply (B Y : SymmetricCubic V) :
    fderiv ℝ (fun κ => -rescaledField κ) B Y = hessianOperator B Y := by
  rw [hessianOperator, gradient_aFunction]; rfl

/-- The radial direction is an eigenvector with eigenvalue one: `H C = C` at the minimum point
`kC`. It follows from the homogeneity `−rescaledField(sB) = s³ ∇A₄(B) − (s/2) B`. -/
theorem hessianOperator_apply_self {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    hessianOperator (Real.sqrt (kSq (Module.finrank ℝ V)) • C) C = C := by
  set k := Real.sqrt (kSq (Module.finrank ℝ V))
  set B := k • C
  have hk : k ≠ 0 := (sqrt_kSq_pos _).ne'
  have hfl := aFunction_floor_of_mem_orbit hC
  have hn := finrank_pos_of_mem_orbit hC
  have hB0 : rescaledField B = 0 := rescaledField_floor hn hfl
  have hgB : gradA4 B = (1 / 2 : ℝ) • B := by rw [gradA4, hB0, sub_zero]
  -- derivative along the ray through the chain rule
  have hd : DifferentiableAt ℝ (fun κ : SymmetricCubic V => -rescaledField κ) B :=
    ((rescaledField_contDiff 1).differentiable one_ne_zero B).neg
  have hline : HasDerivAt (fun s : ℝ => s • B) B 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const B
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hline (by rw [one_smul])
  -- the same function in closed form
  have hform : ((fun κ : SymmetricCubic V => -rescaledField κ) ∘ fun s : ℝ => s • B) =
      fun s : ℝ => (s ^ 3) • gradA4 B - (s / 2) • B := by
    funext s
    simp only [Function.comp_apply]
    rw [← gradA4_smul, gradA4]
    module
  have h2 : HasDerivAt (fun s : ℝ => (s ^ 3) • gradA4 B - (s / 2) • B)
      ((3 * (1 : ℝ) ^ 2) • gradA4 B - (1 / 2 : ℝ) • B) 1 := by
    have ha := ((hasDerivAt_pow 3 (1 : ℝ)).smul_const (gradA4 B))
    have hb := ((hasDerivAt_id (1 : ℝ)).div_const 2).smul_const B
    have := ha.sub hb
    convert this using 1
    funext s; simp
  rw [hform] at h1
  have heq := h1.unique h2
  rw [fderiv_neg_rescaledField_apply, hgB, smul_smul] at heq
  have hHB : hessianOperator B B = B := by
    rw [heq]; module
  rw [show B = k • C from rfl, map_smul] at hHB
  exact smul_right_injective _ hk hHB

/-- The squared radius `N = n(n+2)/2` is positive when the orbit is nonempty. -/
theorem N_pos_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    0 < N (Module.finrank ℝ V) := by
  have hn : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast finrank_pos_of_mem_orbit hC
  unfold N; positivity

/-- `‖(c/‖T‖²) T‖ = |c|/‖T‖`. -/
theorem norm_div_norm_sq_smul {T : SymmetricCubic V} (hT : T ≠ 0) (c : ℝ) :
    ‖(c / ‖T‖ ^ 2) • T‖ = |c| / ‖T‖ := by
  have h := norm_pos_iff.mpr hT
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖T‖ ^ 2)]
  field_simp

/-- **The linearized sphere gradient.** Let `C` be on the Cartan orbit and `H` the Hessian of
the potential at `kC`. For every `R` there is `K ≥ 0` such that, for `T = C + Z` on the sphere
`‖T‖² = N` with `‖Z‖ ≤ R`, `‖∇_S X(C + Z) − (4/(3k²)) H Z‖ ≤ K ‖Z‖²`. -/
theorem exists_norm_sphereGradX_sub_le {C : SymmetricCubic V} (hC : C ∈ orbit V) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ Z : SymmetricCubic V, ‖C + Z‖ ^ 2 = N (Module.finrank ℝ V) → ‖Z‖ ≤ R →
      ‖sphereGradX (C + Z) - (4 / (3 * kSq (Module.finrank ℝ V))) •
          hessianOperator (Real.sqrt (kSq (Module.finrank ℝ V)) • C) Z‖ ≤ K * ‖Z‖ ^ 2 := by
  set k := Real.sqrt (kSq (Module.finrank ℝ V))
  set H := hessianOperator (k • C)
  have hk : 0 < k := sqrt_kSq_pos _
  have hk2 : k ^ 2 = kSq (Module.finrank ℝ V) := Real.sq_sqrt (kSq_pos _).le
  have hfl := aFunction_floor_of_mem_orbit hC
  have hn := finrank_pos_of_mem_orbit hC
  have hB0 : rescaledField (k • C) = 0 := rescaledField_floor hn hfl
  have hNpos := N_pos_of_mem_orbit hC
  have hCN := norm_sq_of_mem_orbit hC
  have hHsymm := hessianOperator_isSymmetric hC
  have hHC := hessianOperator_apply_self hC
  -- Taylor bound for the gradient field at the minimum point
  have hF : ContDiff ℝ 2 (fun κ : SymmetricCubic V => -rescaledField κ) :=
    (rescaledField_contDiff (V := V) (2 : ℕ∞)).neg
  obtain ⟨K₀, hK₀, hTay⟩ := Rates.exists_norm_sub_sub_fderiv_le hF (k • C) (k * R)
  set HL : SymmetricCubic V →L[ℝ] SymmetricCubic V := LinearMap.toContinuousLinearMap H
  set Mop := ‖HL‖
  have hM0 : 0 ≤ Mop := norm_nonneg HL
  have hM : ∀ x, ‖H x‖ ≤ Mop * ‖x‖ := fun x => HL.le_opNorm x
  refine ⟨4 / 3 * ((k ^ 3)⁻¹ * (2 * (K₀ * k ^ 2)) +
    (k ^ 2)⁻¹ * ((1 / 2 + Mop) / Real.sqrt (N (Module.finrank ℝ V)))), by positivity, ?_⟩
  intro Z hT hZ
  set T := C + Z
  have hT0 : T ≠ 0 := by
    intro h; rw [h, norm_zero] at hT; nlinarith
  have hTn : ‖T‖ = Real.sqrt (N (Module.finrank ℝ V)) := by
    rw [← hT, Real.sqrt_sq (norm_nonneg _)]
  have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  -- the Taylor remainder `e`
  set e := -rescaledField (k • T) - k • H Z
  have he : ‖e‖ ≤ K₀ * k ^ 2 * ‖Z‖ ^ 2 := by
    have h := hTay (k • Z) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      exact mul_le_mul_of_nonneg_left hZ hk.le)
    rw [hB0, neg_zero, sub_zero, fderiv_neg_rescaledField_apply, ← smul_add] at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk, mul_pow] at h
    simpa only [e, map_smul, mul_assoc] using h
  -- the gradient of `A₄` on the sphere
  have hv : gradA4 T = (k ^ 3)⁻¹ • ((1 / 2 : ℝ) • (k • T) + k • H Z + e) := by
    have h1 : gradA4 (k • T) = (1 / 2 : ℝ) • (k • T) + k • H Z + e := by
      simp only [gradA4, e]; abel
    rw [gradA4_smul] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  -- the quadratic radial pairing
  have ha : |⟪H Z, T⟫| ≤ (1 / 2 + Mop) * ‖Z‖ ^ 2 := by
    have h1 : ⟪H Z, C⟫ = ⟪Z, C⟫ := by rw [hHsymm, hHC]
    have h2 : 2 * ⟪Z, C⟫ = -‖Z‖ ^ 2 := by
      have := norm_add_sq_real C Z
      rw [real_inner_comm] at this
      simp only [T] at hT
      linarith
    have h3 : |⟪H Z, Z⟫| ≤ Mop * ‖Z‖ ^ 2 := by
      calc |⟪H Z, Z⟫| ≤ ‖H Z‖ * ‖Z‖ := abs_real_inner_le_norm _ _
        _ ≤ Mop * ‖Z‖ * ‖Z‖ := mul_le_mul_of_nonneg_right (hM Z) (norm_nonneg _)
        _ = Mop * ‖Z‖ ^ 2 := by ring
    have h4 : ⟪H Z, T⟫ = ⟪Z, C⟫ + ⟪H Z, Z⟫ := by
      simp only [T, inner_add_right, h1]
    rw [h4]
    calc |⟪Z, C⟫ + ⟪H Z, Z⟫| ≤ |⟪Z, C⟫| + |⟪H Z, Z⟫| := abs_add_le _ _
      _ ≤ 1 / 2 * ‖Z‖ ^ 2 + Mop * ‖Z‖ ^ 2 := by
          refine add_le_add ?_ h3
          rw [show ⟪Z, C⟫ = -(1 / 2 * ‖Z‖ ^ 2) by linarith, abs_neg,
            abs_of_nonneg (by positivity)]
      _ = (1 / 2 + Mop) * ‖Z‖ ^ 2 := by ring
  -- the exact identity for the difference
  have hid : sphereGradX T - (4 / (3 * kSq (Module.finrank ℝ V))) • H Z =
      (4 / 3 : ℝ) • ((k ^ 3)⁻¹ • (e - (⟪e, T⟫ / ‖T‖ ^ 2) • T) -
        (k ^ 2)⁻¹ • ((⟪H Z, T⟫ / ‖T‖ ^ 2) • T)) := by
    have hTT : ⟪T, T⟫ = ‖T‖ ^ 2 := real_inner_self_eq_norm_sq T
    rw [sphereGradX, hv, ← hk2]
    simp only [inner_smul_left, inner_add_left, inner_smul_left, hTT, RCLike.conj_to_real]
    have hν : ‖T‖ ^ 2 ≠ 0 := by positivity
    match_scalars <;> field_simp <;> ring
  rw [hid]
  -- bound each piece
  have hP : ‖e - (⟪e, T⟫ / ‖T‖ ^ 2) • T‖ ≤ 2 * ‖e‖ := by
    calc _ ≤ ‖e‖ + ‖(⟪e, T⟫ / ‖T‖ ^ 2) • T‖ := norm_sub_le _ _
      _ ≤ ‖e‖ + ‖e‖ := by
          rw [norm_div_norm_sq_smul hT0]
          gcongr
          rw [div_le_iff₀ hTpos]
          exact abs_real_inner_le_norm _ _
      _ = 2 * ‖e‖ := by ring
  have hQ : ‖(⟪H Z, T⟫ / ‖T‖ ^ 2) • T‖ ≤
      (1 / 2 + Mop) / Real.sqrt (N (Module.finrank ℝ V)) * ‖Z‖ ^ 2 := by
    rw [norm_div_norm_sq_smul hT0, hTn, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ha (Real.sqrt_nonneg _)
  calc ‖(4 / 3 : ℝ) • ((k ^ 3)⁻¹ • (e - (⟪e, T⟫ / ‖T‖ ^ 2) • T) -
        (k ^ 2)⁻¹ • ((⟪H Z, T⟫ / ‖T‖ ^ 2) • T))‖
      ≤ 4 / 3 * ((k ^ 3)⁻¹ * ‖e - (⟪e, T⟫ / ‖T‖ ^ 2) • T‖ +
          (k ^ 2)⁻¹ * ‖(⟪H Z, T⟫ / ‖T‖ ^ 2) • T‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (le_of_eq ?_)) (by norm_num)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity), abs_of_pos (by positivity)]
    _ ≤ 4 / 3 * ((k ^ 3)⁻¹ * (2 * (K₀ * k ^ 2 * ‖Z‖ ^ 2)) +
          (k ^ 2)⁻¹ * ((1 / 2 + Mop) / Real.sqrt (N (Module.finrank ℝ V)) * ‖Z‖ ^ 2)) := by
        gcongr
        exact hP.trans (by linarith)
    _ = _ := by ring

/-- **The excess to third order.** Let `C` be on the Cartan orbit and `H` the Hessian at `kC`.
For every `R` there is `K ≥ 0` such that, for `C + Z` on the sphere `‖C + Z‖² = N` with
`‖Z‖ ≤ R`, `|X(C + Z) − (2/(3k²)) ⟪HZ, Z⟫| ≤ K ‖Z‖³`. -/
theorem exists_abs_X_sub_le {C : SymmetricCubic V} (hC : C ∈ orbit V) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ Z : SymmetricCubic V, ‖C + Z‖ ^ 2 = N (Module.finrank ℝ V) → ‖Z‖ ≤ R →
      |X (C + Z) - 2 / (3 * kSq (Module.finrank ℝ V)) *
          ⟪hessianOperator (Real.sqrt (kSq (Module.finrank ℝ V)) • C) Z, Z⟫| ≤ K * ‖Z‖ ^ 3 := by
  set k := Real.sqrt (kSq (Module.finrank ℝ V))
  set H := hessianOperator (k • C)
  set e := stdOrthonormalBasis ℝ V
  have hkS := kSq_pos (Module.finrank ℝ V)
  have hn3 := three_le_finrank_of_mem_orbit hC
  set HL : SymmetricCubic V →L[ℝ] SymmetricCubic V := LinearMap.toContinuousLinearMap H
  set Mop := ‖HL‖
  have hM0 : 0 ≤ Mop := norm_nonneg HL
  have hM : ∀ x, ‖H x‖ ≤ Mop * ‖x‖ := fun x => HL.le_opNorm x
  set A := Real.sqrt (2 / (3 * kSq (Module.finrank ℝ V)) * Mop)
  refine ⟨2 * A * Real.sqrt (7 / 6) + 7 / 6 * max R 0, by positivity, ?_⟩
  intro Z hT hZ
  have hR : 0 ≤ R := (norm_nonneg Z).trans hZ
  -- the residual expansion
  have hX : X (C + Z) = ‖residualDeriv e C Z + residualQuad e Z‖ ^ 2 := by
    rw [← norm_residual_sq_eq_X e hT, residual_add, (residual_eq_zero_iff_mem_orbit e hn3 C).mpr hC,
      zero_add]
  have hD : ‖residualDeriv e C Z‖ ^ 2 = 2 / (3 * kSq (Module.finrank ℝ V)) * ⟪H Z, Z⟫ := by
    have h := inner_hessianOperator_eq_norm_residualDeriv_sq e hC Z
    rw [real_inner_comm] at h
    rw [h]; field_simp
  set a := residualDeriv e C Z
  set q := residualQuad e Z
  have hq : ‖q‖ ≤ Real.sqrt (7 / 6) * ‖Z‖ ^ 2 := norm_residualQuad_le e Z
  have ha : ‖a‖ ≤ A * ‖Z‖ := by
    have h1 : ‖a‖ ^ 2 ≤ (A * ‖Z‖) ^ 2 := by
      rw [hD, mul_pow, Real.sq_sqrt (by positivity)]
      have : ⟪H Z, Z⟫ ≤ Mop * ‖Z‖ ^ 2 := by
        calc ⟪H Z, Z⟫ ≤ ‖H Z‖ * ‖Z‖ := real_inner_le_norm _ _
          _ ≤ Mop * ‖Z‖ * ‖Z‖ := mul_le_mul_of_nonneg_right (hM Z) (norm_nonneg _)
          _ = Mop * ‖Z‖ ^ 2 := by ring
      have hc : 0 ≤ 2 / (3 * kSq (Module.finrank ℝ V)) := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
  rw [hX, ← hD, norm_add_sq_real]
  have h1 : |2 * ⟪a, q⟫ + ‖q‖ ^ 2| ≤ 2 * ‖a‖ * ‖q‖ + ‖q‖ ^ 2 := by
    calc |2 * ⟪a, q⟫ + ‖q‖ ^ 2| ≤ |2 * ⟪a, q⟫| + |‖q‖ ^ 2| := abs_add_le _ _
      _ ≤ 2 * ‖a‖ * ‖q‖ + ‖q‖ ^ 2 := by
          rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖q‖), mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
            (by norm_num)) le_rfl
  have hZR : ‖Z‖ ≤ max R 0 := hZ.trans (le_max_left _ _)
  have h2 : 2 * ‖a‖ * ‖q‖ ≤ 2 * A * Real.sqrt (7 / 6) * ‖Z‖ ^ 3 := by
    calc 2 * ‖a‖ * ‖q‖ ≤ 2 * (A * ‖Z‖) * (Real.sqrt (7 / 6) * ‖Z‖ ^ 2) := by gcongr
      _ = _ := by ring
  have h3 : ‖q‖ ^ 2 ≤ 7 / 6 * max R 0 * ‖Z‖ ^ 3 := by
    have hq2 := norm_residualQuad_sq_le e Z
    have : ‖Z‖ ^ 4 ≤ max R 0 * ‖Z‖ ^ 3 := by
      rw [show ‖Z‖ ^ 4 = ‖Z‖ * ‖Z‖ ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right hZR (by positivity)
    nlinarith
  have h4 : ‖a‖ ^ 2 + 2 * ⟪a, q⟫ + ‖q‖ ^ 2 - ‖a‖ ^ 2 = 2 * ⟪a, q⟫ + ‖q‖ ^ 2 := by ring
  rw [h4]
  nlinarith

end

end CubicRigidity
