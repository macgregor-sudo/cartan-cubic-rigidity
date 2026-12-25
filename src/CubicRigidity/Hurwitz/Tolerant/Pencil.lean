module

public import CubicRigidity.Hurwitz.Tolerant.Doubling
public import CubicRigidity.Tools.Round

/-!
# The doubled pencil of a nearly length-multiplying product

Let `μ : W →ₗ W →ₗ W` be bilinear on a finite-dimensional real inner product space with
`|‖μ x y‖² - ‖x‖² ‖y‖²| ≤ ε ‖x‖² ‖y‖²`. Doubling each slice `L_x = μ x` gives the symmetric
pencil `P x = [[0, L_x*], [L_x, 0]]` on `W ⊕₂ W`, with the same relative error and
anticommuting with the grading `diag(I, -I)`. Adjoining the grading as one more coefficient gives
a pencil on `W ⊕₂ ℝ` with squared norms in `[1 - ε, 1 + ε]`.

## Main results

* `CubicRigidity.doubledPencil`, `CubicRigidity.gradedPencil`: the two pencils, with symmetry
  and bounds (`doubledPencil_defect`, `gradedPencil_bounds`).
* `CubicRigidity.exists_exact_product_near`: rounding the doubled pencil (Lemma 4.1) and taking
  the lower-left block gives an exact length-multiplying `ν` with the Frobenius bound
  `∑ᵢⱼ ‖(μ - ν)(eᵢ, eⱼ)‖² ≤ d · ∑_{j<d} (r_j² + (d-1-j) b_j²)` and the operator bound
  `‖(μ - ν)(x, y)‖ ≤ (r_{d-1} + ∑_{j<d-1} √(r_j² + b_j²)) ‖x‖ ‖y‖`, `d = dim W`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace
open Module

namespace CubicRigidity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The doubled pencil `x ↦ [[0, (μ x)*], [μ x, 0]]` on `W ⊕₂ W`. -/
def doubledPencil (μ : W →ₗ[ℝ] W →ₗ[ℝ] W) : W →ₗ[ℝ] Module.End ℝ (WithLp 2 (W × W)) where
  toFun x := dblOp (LinearMap.adjoint (μ x)) (μ x)
  map_add' x x' := LinearMap.ext fun u => ext_fst_snd (by simp [WithLp.add_fst])
    (by simp [WithLp.add_snd])
  map_smul' c x := LinearMap.ext fun u => ext_fst_snd (by simp [WithLp.smul_fst])
    (by simp [WithLp.smul_snd])

/-- The doubled slice at `x` is `[[0, (μ x)*], [μ x, 0]]`. -/
theorem doubledPencil_apply (μ : W →ₗ[ℝ] W →ₗ[ℝ] W) (x : W) :
    doubledPencil μ x = dblOp (LinearMap.adjoint (μ x)) (μ x) := rfl

/-- Every doubled slice is symmetric. -/
theorem doubledPencil_isSymmetric (μ : W →ₗ[ℝ] W →ₗ[ℝ] W) (x : W) :
    (doubledPencil μ x).IsSymmetric :=
  dblOp_adjoint_isSymmetric (μ x)

/-- Every doubled slice anticommutes with the grading `diag(I, -I)`. -/
theorem grading_mul_doubledPencil (μ : W →ₗ[ℝ] W →ₗ[ℝ] W) (x : W) :
    grading * doubledPencil μ x = -(doubledPencil μ x * grading) :=
  grading_mul_dblOp _ _

/-- On the first summand the doubled pencil acts by `μ`: `P x (y, 0) = (0, μ x y)`. -/
theorem doubledPencil_inlL (μ : W →ₗ[ℝ] W →ₗ[ℝ] W) (x y : W) :
    (doubledPencil μ x (inlL y)).fst = 0 ∧ (doubledPencil μ x (inlL y)).snd = μ x y := by
  simp [doubledPencil_apply]

omit [FiniteDimensional ℝ W] in
/-- The two-sided squared bounds of `μ` in multiplicative form. -/
theorem slice_bounds {μ : W →ₗ[ℝ] W →ₗ[ℝ] W} {ε : ℝ}
    (h : ∀ x y, |‖μ x y‖ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖y‖ ^ 2) (x : W) :
    ∀ y, (1 - ε) * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖μ x y‖ ^ 2 ∧
      ‖μ x y‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  intro y
  have := abs_le.mp (h x y)
  constructor <;> nlinarith [this.1, this.2]

/-- The doubled pencil, like `μ`, has relative error at most `ε`. -/
theorem doubledPencil_bounds {μ : W →ₗ[ℝ] W →ₗ[ℝ] W} {ε : ℝ}
    (h : ∀ x y, |‖μ x y‖ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖y‖ ^ 2) (x : W)
    (u : WithLp 2 (W × W)) :
    (1 - ε) * ‖x‖ ^ 2 * ‖u‖ ^ 2 ≤ ‖doubledPencil μ x u‖ ^ 2 ∧
      ‖doubledPencil μ x u‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
  have := dblOp_adjoint_bounds (μ x) (c := (1 - ε) * ‖x‖ ^ 2) (C := (1 + ε) * ‖x‖ ^ 2)
    (fun w => by
      have := slice_bounds h x w
      exact ⟨by linarith [this.1], by linarith [this.2]⟩) u
  exact this

/-- The doubled pencil satisfies the hypothesis of Lemma 4.1 with `t = ε`. -/
theorem doubledPencil_defect {μ : W →ₗ[ℝ] W →ₗ[ℝ] W} {ε : ℝ}
    (h : ∀ x y, |‖μ x y‖ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖y‖ ^ 2) (x : W)
    (u : WithLp 2 (W × W)) :
    |‖doubledPencil μ x u‖ ^ 2 - ‖x‖ ^ 2 * ‖u‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
  have := doubledPencil_bounds h x u
  rw [abs_le]; constructor <;> nlinarith [this.1, this.2]

/-- The graded pencil `(x, s) ↦ P x + s · diag(I, -I)` on the coefficient space `W ⊕₂ ℝ`. -/
def gradedPencil (μ : W →ₗ[ℝ] W →ₗ[ℝ] W) :
    WithLp 2 (W × ℝ) →ₗ[ℝ] Module.End ℝ (WithLp 2 (W × W)) :=
  doubledPencil μ ∘ₗ WithLp.fstₗ 2 ℝ W ℝ + (WithLp.sndₗ 2 ℝ W ℝ).smulRight grading

/-- The graded slice at `(x, s)` is `P x + s · diag(I, -I)`. -/
theorem gradedPencil_apply (μ : W →ₗ[ℝ] W →ₗ[ℝ] W) (v : WithLp 2 (W × ℝ)) :
    gradedPencil μ v = doubledPencil μ v.fst + v.snd • grading := rfl

theorem gradedPencil_isSymmetric (μ : W →ₗ[ℝ] W →ₗ[ℝ] W) (v : WithLp 2 (W × ℝ)) :
    (gradedPencil μ v).IsSymmetric := by
  rw [gradedPencil_apply]
  exact (doubledPencil_isSymmetric μ _).add
    (LinearMap.IsSymmetric.smul (c := v.snd) (by simp) grading_isSymmetric)

/-- The graded pencil has squared norms in `[1 - ε, 1 + ε]`: the grading is orthogonal to every
doubled slice pointwise, so the squares add. -/
theorem gradedPencil_bounds {μ : W →ₗ[ℝ] W →ₗ[ℝ] W} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x y, |‖μ x y‖ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖y‖ ^ 2)
    (v : WithLp 2 (W × ℝ)) (u : WithLp 2 (W × W)) :
    (1 - ε) * ‖v‖ ^ 2 * ‖u‖ ^ 2 ≤ ‖gradedPencil μ v u‖ ^ 2 ∧
      ‖gradedPencil μ v u‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  have hsq : ‖gradedPencil μ v u‖ ^ 2 =
      ‖doubledPencil μ v.fst u‖ ^ 2 + v.snd ^ 2 * ‖u‖ ^ 2 := by
    rw [gradedPencil_apply, LinearMap.add_apply, LinearMap.smul_apply, norm_add_sq_real,
      inner_smul_right, doubledPencil_apply, inner_dblOp_grading, norm_smul, norm_grading,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hv : ‖v‖ ^ 2 = ‖v.fst‖ ^ 2 + v.snd ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hb := doubledPencil_bounds h v.fst u
  have hu : 0 ≤ ‖u‖ ^ 2 := by positivity
  have hs : 0 ≤ v.snd ^ 2 * ‖u‖ ^ 2 := by positivity
  rw [hsq, hv]
  constructor <;> nlinarith [hb.1, hb.2, mul_nonneg hε hs]

/-- `W ⊕₂ W` has dimension `2 dim W`. -/
theorem finrank_dbl : finrank ℝ (WithLp 2 (W × W)) = 2 * finrank ℝ W := by
  rw [(WithLp.linearEquiv 2 ℝ (W × W)).finrank_eq, Module.finrank_prod]; ring

/-- `W ⊕₂ ℝ` has dimension `dim W + 1`. -/
theorem finrank_graded : finrank ℝ (WithLp 2 (W × ℝ)) = finrank ℝ W + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (W × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- **Rounding the doubled pencil.** If `μ` has relative error at most `ε` with `0 ≤ ε` and
`(dim W) ε < 1`, there is an exact length-multiplying bilinear `ν` with the Frobenius bound
(in any orthonormal basis `e` of `W`) and the operator bound of Lemma 4.1, with `q = dim W`.
The doubling has `p = 2 dim W`; its squared Frobenius norms are twice those of the blocks,
and its operator norms equal those of the blocks. -/
theorem exists_exact_product_near (μ : W →ₗ[ℝ] W →ₗ[ℝ] W) {ε : ℝ} (hε : 0 ≤ ε)
    (hεd : (finrank ℝ W : ℝ) * ε < 1)
    (h : ∀ x y, |‖μ x y‖ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖y‖ ^ 2)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W) :
    ∃ ν : W →ₗ[ℝ] W →ₗ[ℝ] W, (∀ x y, ‖ν x y‖ = ‖x‖ * ‖y‖) ∧
      (∑ i, ∑ j, ‖(μ - ν) (e i) (e j)‖ ^ 2 ≤
        finrank ℝ W * costBound ε (finrank ℝ W)) ∧
      (∀ x y, ‖(μ - ν) x y‖ ≤ opBound ε (finrank ℝ W) * ‖x‖ * ‖y‖) := by
  obtain ⟨Q, hQs, hQsq, hcost, hop, hanti⟩ :=
    exists_round_pencil (doubledPencil μ) (doubledPencil_isSymmetric μ) hε hεd
      (doubledPencil_defect h) e
  have hGQ : ∀ x, grading * Q x = -(Q x * grading) :=
    hanti grading (grading_mul_doubledPencil μ)
  -- The lower-left block of the rounded pencil.
  let ν : W →ₗ[ℝ] W →ₗ[ℝ] W := LinearMap.mk₂ ℝ (fun x y => (Q x (inlL y)).snd)
    (fun x x' y => by simp [WithLp.add_snd])
    (fun c x y => by simp [WithLp.smul_snd])
    (fun x y y' => by simp [WithLp.add_snd])
    (fun c x y => by simp [WithLp.smul_snd])
  have hν : ∀ x y, ν x y = (Q x (inlL y)).snd := fun _ _ => rfl
  have hQfst : ∀ x y, (Q x (inlL y)).fst = 0 := fun x y =>
    fst_apply_inlL_of_anticommute (hGQ x) y
  -- `ν` multiplies lengths exactly.
  have hνnorm : ∀ x y, ‖ν x y‖ = ‖x‖ * ‖y‖ := by
    intro x y
    have h1 : ‖Q x (inlL y)‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hQs x, ← mul_apply_eq_comp (Q x) (Q x), hQsq x,
        LinearMap.smul_apply, one_apply_eq_self, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_inlL]
    rw [norm_sq_eq_fst_snd, hQfst, norm_zero, ← hν] at h1
    have h2 : ‖ν x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by rw [mul_pow]; linarith
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  -- The error of `ν` is the error of the rounded pencil on the first summand.
  have hdiff : ∀ x y, ‖(doubledPencil μ x - Q x) (inlL y)‖ = ‖(μ - ν) x y‖ := by
    intro x y
    have h1 : ‖(doubledPencil μ x - Q x) (inlL y)‖ ^ 2 = ‖(μ - ν) x y‖ ^ 2 := by
      rw [norm_sq_eq_fst_snd]
      simp only [LinearMap.sub_apply, WithLp.sub_fst, WithLp.sub_snd,
        (doubledPencil_inlL μ x y).1, (doubledPencil_inlL μ x y).2, hQfst, hν, sub_zero,
        norm_zero]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  refine ⟨ν, hνnorm, ?_, ?_⟩
  · -- The squared Frobenius norm of each doubled difference is twice the block's.
    have hhs : ∀ i, hsSq (e.prod e) (doubledPencil μ (e i) - Q (e i)) =
        2 * ∑ j, ‖(μ - ν) (e i) (e j)‖ ^ 2 := by
      intro i
      set S := doubledPencil μ (e i) - Q (e i)
      have hS : S.IsSymmetric := (doubledPencil_isSymmetric μ _).sub (hQs _)
      have hGS : grading * S = -(S * grading) := by
        simp only [S, mul_sub, sub_mul, grading_mul_doubledPencil, hGQ]; abel
      have hsplit := hs_half_of_anticommute e S hS hGS
      unfold hsSq
      rw [Fintype.sum_sum_type]
      have hl : ∀ j, (e.prod e) (Sum.inl j) = inlL (e j) := fun j => by
        simp [OrthonormalBasis.prod_apply]; rfl
      have hr : ∀ j, (e.prod e) (Sum.inr j) = inrL (e j) := fun j => by
        simp [OrthonormalBasis.prod_apply]; rfl
      simp only [hl, hr, hsplit, S, hdiff]
      ring
    have := hcost (e.prod e)
    simp only [hhs, ← Finset.mul_sum, finrank_dbl] at this
    push_cast at this
    nlinarith
  · intro x y
    rw [← hdiff]
    simpa using hop x (inlL y)

end CubicRigidity
