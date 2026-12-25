module

public import CubicRigidity.Flow.Squares
public import ThirteenPlanes.PencilFlow.Hessian.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The normal Hessian at the Cartan floor

Let `C` lie on the Cartan orbit `𝒪` and put `B = kC` with `k = √(2/(n+10))`, so that
`A(B) = A*` is the floor of the one-loop potential. This file proves the normal Hessian formula of
the paper (Lemma 6.7): for every `Y` orthogonal to the infinitesimal rotations of `C`,

`D²A_B[Y,Y] = ‖Y‖² + 3k² ‖h(Y)‖²`,

where `h` is the trace vector. It also proves, for every direction `Y`, the identity used in the
proof of Lemma 6.8, which comes from differentiating the sum of squares
`‖E(Y)‖² = (4/(3k⁴))(A(kY) − A*)` twice at `C`:

`D²A_B[Y,Y] = (3k²/2) ‖D_C Y‖²`,

with `D_C` the linearized residual. Together they give `‖D_C Y‖² ≥ ((n+10)/3)‖Y‖²` on the normal
space.

The Hessian is `hessianOperator` of cartan-cubic-planes (the derivative of the gradient of `A`); the second
derivative of `A` along a line is identified with it in `hasDerivAt_deriv_aFunction_along_line`. The
normal space is the orthogonal complement of `rotationSpace C` (cartan-cubic-planes), the cubics `C.insert A`
with `A` skew, i.e. the tangent space of the orbit (paper: "normal to the orbit").

## Main results

* `hasDerivAt_deriv_aFunction_along_line`: `d²/dt² A(B + tY)` at `0` equals `⟪Y, H_B Y⟫`.
* `aFunction_floor_of_mem_orbit`: `A(kC) = A*` for `C ∈ 𝒪`.
* `hessianOperator_apply_of_normal`, `inner_hessianOperator_normal` (Lemma 6.7).
* `hasDerivAt_deriv_aFunction_along_line_normal`: Lemma 6.7 as a second derivative along a line.
* `inner_hessianOperator_eq_norm_residualDeriv_sq`: `⟪Y, H_B Y⟫ = (3k²/2)‖D_C Y‖²` for all `Y`.
* `norm_residualDeriv_sq_of_normal`, `norm_residualDeriv_sq_ge_of_normal`.

## References

* Earlier AI-generated work of the author: the companion to
  *On the planes of Cartan's cubics and the missing seven*,
  Proposition A.5(a), computes the ambient Hessian at the floor. Its formula is
  `hessianOperator_formula` in cartan-cubic-planes.
-/

@[expose] public section

open scoped RealInnerProductSpace Pointwise

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements
  ThirteenPlanes.PencilFlow.HessianBridge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)

/-! ### The trace vector and the normal space -/

/-- The coordinate trace `cubicTrace` (a sum over the standard basis) is the trace vector `h(Y)`,
i.e. the basis-free `trVector`. -/
theorem cubicTrace_eq_trVector (Y : SymmetricCubic V) : cubicTrace Y = Y.trVector := by
  let b := stdOrthonormalBasis ℝ V
  apply ext_inner_right ℝ
  intro x
  rw [SymmetricCubic.trVector, inner_riesz, LinearMap.comp_apply,
    LinearMap.trace_eq_sum_inner _ b]
  simp only [cubicTrace, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Y.apply (b i) (b i) x = ⟪b i, Y.L x (b i)⟫
  rw [real_inner_comm]
  change Y.apply (b i) (b i) x = Y.apply x (b i) (b i)
  rw [Y.apply_swap₂₃, Y.apply_swap₁₂]

/-- Scaling the base cubic scales its infinitesimal action: `(cC).insert A = c (C.insert A)`. -/
theorem smul_insert (c : ℝ) (C : SymmetricCubic V) (A : V →ₗ[ℝ] V) :
    (c • C).insert A = c • C.insert A := by
  apply SymmetricCubic.ext
  intro x y z
  simp only [apply_insert, apply_smul]
  ring

/-- The tangent space of the rotation orbit is unchanged by a nonzero scaling of the base
point: `rotationSpace (cC) = rotationSpace C` for `c ≠ 0`. -/
theorem rotationSpace_smul {c : ℝ} (hc : c ≠ 0) (C : SymmetricCubic V) :
    rotationSpace (c • C) = rotationSpace C := by
  have h : insertLin (c • C) = c • insertLin C := LinearMap.ext fun A => smul_insert c C A
  rw [rotationSpace, rotationSpace, h, Submodule.map_smul _ _ _ hc]

/-- The scale `k = √(2/(n+10))` of the floor is positive. -/
theorem sqrt_kSq_pos (n : ℕ) : 0 < Real.sqrt (kSq n) := by
  apply Real.sqrt_pos.mpr
  unfold kSq
  positivity

/-- The Cartan orbit lives in dimension at least three. -/
theorem three_le_finrank_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    3 ≤ Module.finrank ℝ V := by
  rcases allowed_of_mem_orbit hC with h | h | h | h <;> omega

/-- The minimum point `kC`: `A(kC) = A*` for `C` on the Cartan orbit (paper, Lemma 6.3). -/
theorem aFunction_floor_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    aFunction (Real.sqrt (kSq (Module.finrank ℝ V)) • C) =
      floorValue (Module.finrank ℝ V) := by
  rw [← floorA_eq_floorValue, aFunction_eq_floorA_iff (three_le_finrank_of_mem_orbit hC)]
  exact Set.smul_mem_smul_set hC

/-! ### The second derivative along a line -/

/-- The Hessian operator is the second derivative along lines: for every base point `B` and
direction `Y`, the derivative at `0` of `s ↦ d/dt A(B + tY)|_{t=s}` is `⟪Y, H_B Y⟫`. -/
theorem hasDerivAt_deriv_aFunction_along_line (B Y : SymmetricCubic V) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => aFunction (B + t • Y)) s)
      ⟪Y, hessianOperator B Y⟫ 0 := by
  -- the first derivative along the line is `⟪Y, ∇A(B + sY)⟫`
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ => B + t • Y) Y s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const Y).const_add B
  have hfirst : ∀ s : ℝ, deriv (fun t : ℝ => aFunction (B + t • Y)) s =
      ⟪Y, gradient aFunction (B + s • Y)⟫ := fun s => by
    have h := (aFunction_hasFDerivAt (B + s • Y)).comp_hasDerivAt s (hline s)
    rw [show (fun t : ℝ => aFunction (B + t • Y)) = aFunction ∘ fun t => B + t • Y from rfl,
      h.deriv, InnerProductSpace.toDual_apply_apply, gradient_aFunction, real_inner_comm]
  simp_rw [hfirst]
  -- differentiate the gradient along the line
  have hd : DifferentiableAt ℝ (gradient (aFunction (V := V))) B := by
    rw [gradient_aFunction]
    exact ((rescaledField_contDiff 1).differentiable one_ne_zero B).neg
  have hg := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)
  have hi := (innerSL ℝ Y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  exact hi

/-! ### Lemma 6.7 -/

/-- Lemma 6.7, operator form. For `C` on the Cartan orbit and `Y` normal to the orbit at `C`
(orthogonal to every infinitesimal rotation `C.insert A`, `A` skew), the Hessian of the potential
at the minimum point `B = kC` acts as `H_B Y = Y + 3k² τ*(h(Y))`, where `τ*` is the adjoint of the
trace. -/
theorem hessianOperator_apply_of_normal {C Y : SymmetricCubic V} (hC : C ∈ orbit V)
    (hY : Y ∈ (rotationSpace C)ᗮ) :
    hessianOperator (Real.sqrt (kSq (Module.finrank ℝ V)) • C) Y =
      Y + (3 * kSq (Module.finrank ℝ V)) • traceAdjoint (cubicTrace Y) := by
  have hn : 0 < Module.finrank ℝ V := by
    have := three_le_finrank_of_mem_orbit hC; omega
  have hfl := aFunction_floor_of_mem_orbit hC
  rw [hessianOperator_formula hn hfl, rotationAdjoint_projection hn hfl,
    rotationSpace_smul (sqrt_kSq_pos _).ne',
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hY, sub_zero, kSq]

/-- Lemma 6.7. For `C` on the Cartan orbit, `B = kC` with `k² = 2/(n+10)`, and `Y` normal to
the orbit at `C`, `D²A_B[Y,Y] = ‖Y‖² + 3k²‖h(Y)‖²`, with `h` the trace vector. -/
theorem inner_hessianOperator_normal {C Y : SymmetricCubic V} (hC : C ∈ orbit V)
    (hY : Y ∈ (rotationSpace C)ᗮ) :
    ⟪Y, hessianOperator (Real.sqrt (kSq (Module.finrank ℝ V)) • C) Y⟫ =
      ‖Y‖ ^ 2 + 3 * kSq (Module.finrank ℝ V) * ‖Y.trVector‖ ^ 2 := by
  rw [hessianOperator_apply_of_normal hC hY, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm, inner_eq_tensorPairing, ← inner_cubicTrace,
    real_inner_self_eq_norm_sq, cubicTrace_eq_trVector]

/-- Lemma 6.7, stated as a second derivative along a line: for `C` on the Cartan orbit and
`Y` normal to the orbit at `C`, `d²/dt² A(kC + tY)|_{t=0} = ‖Y‖² + 3k²‖h(Y)‖²`. -/
theorem hasDerivAt_deriv_aFunction_along_line_normal {C Y : SymmetricCubic V} (hC : C ∈ orbit V)
    (hY : Y ∈ (rotationSpace C)ᗮ) :
    HasDerivAt
      (fun s : ℝ => deriv (fun t : ℝ =>
        aFunction (Real.sqrt (kSq (Module.finrank ℝ V)) • C + t • Y)) s)
      (‖Y‖ ^ 2 + 3 * kSq (Module.finrank ℝ V) * ‖Y.trVector‖ ^ 2) 0 := by
  rw [← inner_hessianOperator_normal hC hY]
  exact hasDerivAt_deriv_aFunction_along_line _ _

/-! ### The Hessian and the linearized residual -/

/-- The derivative of a quartic polynomial without constant and linear terms. -/
theorem hasDerivAt_quartic_poly (p q r s : ℝ) :
    HasDerivAt (fun t : ℝ => p * t ^ 2 + q * t ^ 3 + r * t ^ 4)
      (2 * p * s + 3 * q * s ^ 2 + 4 * r * s ^ 3) s := by
  have h := (((hasDerivAt_pow 2 s).const_mul p).add ((hasDerivAt_pow 3 s).const_mul q)).add
    ((hasDerivAt_pow 4 s).const_mul r)
  convert h using 1
  push_cast
  ring

/-- The derivative at `0` of the derivative of the quartic polynomial above. -/
theorem hasDerivAt_quartic_poly_deriv (p q r : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * p * t + 3 * q * t ^ 2 + 4 * r * t ^ 3) (2 * p) 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * p)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * q))).add
    ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * r)))
  convert h using 1
  · funext t; simp
  · simp

/-- Along the line `B + s(kY)` with `B = kC`, `C` on the orbit, the potential is an explicit
quartic polynomial in `s`, read off from the sum of squares and the expansion
`E(C + sY) = s D_C Y + s² Q(Y)`. -/
theorem aFunction_line_eq {C : SymmetricCubic V} (hC : C ∈ orbit V) (Y : SymmetricCubic V)
    (s : ℝ) :
    aFunction (Real.sqrt (kSq (Module.finrank ℝ V)) • C +
        s • (Real.sqrt (kSq (Module.finrank ℝ V)) • Y)) =
      floorA (Module.finrank ℝ V) +
        (3 * Real.sqrt (kSq (Module.finrank ℝ V)) ^ 4 / 4 * ‖residualDeriv e C Y‖ ^ 2 * s ^ 2 +
          3 * Real.sqrt (kSq (Module.finrank ℝ V)) ^ 4 / 2 *
            ⟪residualDeriv e C Y, residualQuad e Y⟫ * s ^ 3 +
          3 * Real.sqrt (kSq (Module.finrank ℝ V)) ^ 4 / 4 * ‖residualQuad e Y‖ ^ 2 * s ^ 4) := by
  set k := Real.sqrt (kSq (Module.finrank ℝ V)) with hk
  have hk0 : 0 < k := sqrt_kSq_pos _
  have hsq := norm_residual_sq_eq_aFunction e (C + s • Y)
  have hE0 : residual e C = 0 :=
    (residual_eq_zero_iff_mem_orbit e (three_le_finrank_of_mem_orbit hC) C).mpr hC
  rw [residual_add, hE0, zero_add, map_smul, residualQuad_smul, smul_add, smul_comm k s Y] at hsq
  have hexp : ‖s • residualDeriv e C Y + s ^ 2 • residualQuad e Y‖ ^ 2 =
      s ^ 2 * ‖residualDeriv e C Y‖ ^ 2 + 2 * s ^ 3 * ⟪residualDeriv e C Y, residualQuad e Y⟫ +
        s ^ 4 * ‖residualQuad e Y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, abs_pow, sq_abs]
    ring
  simp only [← hk] at hsq
  have hk4 : 0 < k ^ 4 := by positivity
  have hA : aFunction (k • C + s • k • Y) - floorA (Module.finrank ℝ V) =
      3 * k ^ 4 / 4 * ‖s • residualDeriv e C Y + s ^ 2 • residualQuad e Y‖ ^ 2 := by
    rw [hsq]; field_simp
  rw [hexp] at hA
  linear_combination hA

/-- The Hessian at the minimum point `kC` and the linearized residual at `C`: for every direction
`Y`, `D²A_{kC}[Y,Y] = (3k²/2) ‖D_C Y‖²`. This is the sum of squares (Lemma 6.3) differentiated
twice at `C`, where `E(C) = 0` (paper, proof of Lemma 6.8). -/
theorem inner_hessianOperator_eq_norm_residualDeriv_sq {C : SymmetricCubic V}
    (hC : C ∈ orbit V) (Y : SymmetricCubic V) :
    ⟪Y, hessianOperator (Real.sqrt (kSq (Module.finrank ℝ V)) • C) Y⟫ =
      3 * kSq (Module.finrank ℝ V) / 2 * ‖residualDeriv e C Y‖ ^ 2 := by
  set k := Real.sqrt (kSq (Module.finrank ℝ V)) with hk
  have hk0 : 0 < k := sqrt_kSq_pos _
  have hkk : k ^ 2 = kSq (Module.finrank ℝ V) := by
    rw [hk, Real.sq_sqrt]; unfold kSq; positivity
  set a := ‖residualDeriv e C Y‖ ^ 2
  set b := ⟪residualDeriv e C Y, residualQuad e Y⟫
  set c := ‖residualQuad e Y‖ ^ 2
  set K := 3 * k ^ 4 / 4
  -- the first derivative along `kC + s(kY)` is the derivative of an explicit polynomial
  have hfun : (fun s : ℝ => aFunction (k • C + s • (k • Y))) =
      fun s => floorA (Module.finrank ℝ V) + ((K * a) * s ^ 2 + (2 * K * b) * s ^ 3 +
        (K * c) * s ^ 4) := by
    funext s
    rw [aFunction_line_eq e hC Y s]
    simp only [K, a, b, c]
    ring
  have hderiv : ∀ s : ℝ, deriv (fun t : ℝ => aFunction (k • C + t • (k • Y))) s =
      2 * (K * a) * s + 3 * (2 * K * b) * s ^ 2 + 4 * (K * c) * s ^ 3 := fun s => by
    rw [hfun]
    exact ((hasDerivAt_quartic_poly (K * a) (2 * K * b) (K * c) s).const_add _).deriv
  have h1 := hasDerivAt_deriv_aFunction_along_line (k • C) (k • Y)
  simp_rw [hderiv] at h1
  have h2 := hasDerivAt_quartic_poly_deriv (K * a) (2 * K * b) (K * c)
  have heq := h1.unique h2
  rw [map_smul, inner_smul_left, inner_smul_right] at heq
  simp only [RCLike.conj_to_real] at heq
  have hk2 : 0 < k ^ 2 := by positivity
  rw [← hkk]
  simp only [K] at heq
  apply mul_left_cancel₀ hk2.ne'
  linear_combination heq

/-- The linearized residual on the normal space: for `C` on the Cartan orbit and `Y` normal to
the orbit at `C`, `‖D_C Y‖² = (2/(3k²)) (‖Y‖² + 3k²‖h(Y)‖²)` (paper, proof of Lemma 6.8). -/
theorem norm_residualDeriv_sq_of_normal {C Y : SymmetricCubic V} (hC : C ∈ orbit V)
    (hY : Y ∈ (rotationSpace C)ᗮ) :
    ‖residualDeriv e C Y‖ ^ 2 =
      2 / (3 * kSq (Module.finrank ℝ V)) *
        (‖Y‖ ^ 2 + 3 * kSq (Module.finrank ℝ V) * ‖Y.trVector‖ ^ 2) := by
  have h := inner_hessianOperator_eq_norm_residualDeriv_sq e hC Y
  rw [inner_hessianOperator_normal hC hY] at h
  have hk : 0 < kSq (Module.finrank ℝ V) := by unfold kSq; positivity
  rw [h]
  field_simp

/-- The lower bound used in Lemma 6.8: for `C` on the Cartan orbit and `Y` normal to the
orbit at `C`, `‖D_C Y‖² ≥ ((n+10)/3) ‖Y‖²`. -/
theorem norm_residualDeriv_sq_ge_of_normal {C Y : SymmetricCubic V} (hC : C ∈ orbit V)
    (hY : Y ∈ (rotationSpace C)ᗮ) :
    ((Module.finrank ℝ V : ℝ) + 10) / 3 * ‖Y‖ ^ 2 ≤ ‖residualDeriv e C Y‖ ^ 2 := by
  rw [norm_residualDeriv_sq_of_normal e hC hY]
  have hk : 0 < kSq (Module.finrank ℝ V) := by unfold kSq; positivity
  have hn : (0 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ ‖Y.trVector‖ ^ 2 := sq_nonneg _
  rw [mul_add, show 2 / (3 * kSq (Module.finrank ℝ V)) * ‖Y‖ ^ 2 =
      ((Module.finrank ℝ V : ℝ) + 10) / 3 * ‖Y‖ ^ 2 by unfold kSq; field_simp]
  have : 0 ≤ 2 / (3 * kSq (Module.finrank ℝ V)) *
      (3 * kSq (Module.finrank ℝ V) * ‖Y.trVector‖ ^ 2) := by positivity
  linarith

end

end CubicRigidity
