module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Doubling a linear map to a symmetric operator

For a linear map `L : W →ₗ[ℝ] W` on a finite-dimensional real inner product space, the operator
`(u₁, u₂) ↦ (L* u₂, L u₁)` on the Hilbert sum `W ⊕₂ W` (the type `WithLp 2 (W × W)`, whose norm
is the Euclidean one) is symmetric and anticommutes with the grading `(u₁, u₂) ↦ (u₁, -u₂)`.
Squared-norm bounds for `L` pass to the adjoint and hence to the doubled operator.

## Main results

* `CubicRigidity.dblOp`, `CubicRigidity.grading`, `CubicRigidity.inlL`, `CubicRigidity.inrL`:
  the block operators and the inclusions of the two summands.
* `CubicRigidity.dblOp_adjoint_isSymmetric`: the doubled operator is symmetric.
* `CubicRigidity.grading_mul_dblOp`: it anticommutes with the grading.
* `CubicRigidity.le_norm_sq_adjoint` and `CubicRigidity.norm_sq_adjoint_le`: the bounds
  `c ‖w‖² ≤ ‖L w‖² ≤ C ‖w‖²` also hold for the adjoint.
* `CubicRigidity.hs_half_of_anticommute`: for a symmetric operator anticommuting with the
  grading, the squared Frobenius sum over the second summand equals that over the first.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace
open Module

namespace CubicRigidity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The block operator `(u₁, u₂) ↦ (A u₂, B u₁)` on `W ⊕₂ W`. -/
def dblOp (A B : W →ₗ[ℝ] W) : Module.End ℝ (WithLp 2 (W × W)) :=
  (WithLp.linearEquiv 2 ℝ (W × W)).symm.toLinearMap ∘ₗ
    LinearMap.prod (A ∘ₗ WithLp.sndₗ 2 ℝ W W) (B ∘ₗ WithLp.fstₗ 2 ℝ W W)

/-- The operator `(u₁, u₂) ↦ (u₁, -u₂)` on `W ⊕₂ W`, called the grading in this file. -/
def grading : Module.End ℝ (WithLp 2 (W × W)) :=
  (WithLp.linearEquiv 2 ℝ (W × W)).symm.toLinearMap ∘ₗ
    LinearMap.prod (WithLp.fstₗ 2 ℝ W W) (-WithLp.sndₗ 2 ℝ W W)

/-- The inclusion of the first summand, `y ↦ (y, 0)`. -/
def inlL : W →ₗ[ℝ] WithLp 2 (W × W) :=
  (WithLp.linearEquiv 2 ℝ (W × W)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ W W

/-- The inclusion of the second summand, `y ↦ (0, y)`. -/
def inrL : W →ₗ[ℝ] WithLp 2 (W × W) :=
  (WithLp.linearEquiv 2 ℝ (W × W)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ W W

/-- First component of the block operator. -/
@[simp] theorem dblOp_fst (A B : W →ₗ[ℝ] W) (u : WithLp 2 (W × W)) :
    (dblOp A B u).fst = A u.snd := rfl

/-- Second component of the block operator. -/
@[simp] theorem dblOp_snd (A B : W →ₗ[ℝ] W) (u : WithLp 2 (W × W)) :
    (dblOp A B u).snd = B u.fst := rfl

/-- The grading fixes the first component. -/
@[simp] theorem grading_fst (u : WithLp 2 (W × W)) : (grading u).fst = u.fst := rfl

/-- The grading negates the second component. -/
@[simp] theorem grading_snd (u : WithLp 2 (W × W)) : (grading u).snd = -u.snd := rfl

/-- First component of `(y, 0)`. -/
@[simp] theorem inlL_fst (y : W) : (inlL y).fst = y := rfl

/-- Second component of `(y, 0)`. -/
@[simp] theorem inlL_snd (y : W) : (inlL y).snd = 0 := rfl

/-- First component of `(0, y)`. -/
@[simp] theorem inrL_fst (y : W) : (inrL y).fst = 0 := rfl

/-- Second component of `(0, y)`. -/
@[simp] theorem inrL_snd (y : W) : (inrL y).snd = y := rfl

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
/-- Two vectors of `W ⊕₂ W` with the same components are equal. -/
theorem ext_fst_snd {u v : WithLp 2 (W × W)} (h₁ : u.fst = v.fst) (h₂ : u.snd = v.snd) :
    u = v := by
  have : WithLp.ofLp u = WithLp.ofLp v := Prod.ext h₁ h₂
  simpa using congrArg (WithLp.toLp 2) this

/-- The inner product on `W ⊕₂ W` is the sum of the inner products in the two summands. -/
theorem inner_eq_fst_snd (u v : WithLp 2 (W × W)) :
    ⟪u, v⟫_ℝ = ⟪u.fst, v.fst⟫_ℝ + ⟪u.snd, v.snd⟫_ℝ := rfl

omit [InnerProductSpace ℝ W] in
/-- The squared norm on `W ⊕₂ W` is the sum of the squared norms in the two summands. -/
theorem norm_sq_eq_fst_snd (u : WithLp 2 (W × W)) : ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

/-- The inclusion of the first summand is isometric. -/
@[simp] theorem norm_inlL (y : W) : ‖inlL y‖ = ‖y‖ := WithLp.norm_toLp_fst 2 W W y

/-- The inclusion of the second summand is isometric. -/
@[simp] theorem norm_inrL (y : W) : ‖inrL y‖ = ‖y‖ := WithLp.norm_toLp_snd 2 W W y

/-- The doubled operator anticommutes with the grading. -/
theorem grading_mul_dblOp (A B : W →ₗ[ℝ] W) :
    grading * dblOp A B = -(dblOp A B * grading) := by
  refine LinearMap.ext fun u => ext_fst_snd ?_ ?_ <;>
    simp [WithLp.neg_fst, WithLp.neg_snd]

/-- The grading is symmetric. -/
theorem grading_isSymmetric : (grading : Module.End ℝ (WithLp 2 (W × W))).IsSymmetric := by
  intro u v
  simp only [inner_eq_fst_snd, grading_fst, grading_snd, inner_neg_left, inner_neg_right]

/-- The grading preserves norms. -/
theorem norm_grading (u : WithLp 2 (W × W)) : ‖grading u‖ = ‖u‖ := by
  have h : ‖grading u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_fst_snd, norm_sq_eq_fst_snd]; simp
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

variable [FiniteDimensional ℝ W]

/-- The doubled operator `(u₁, u₂) ↦ (L* u₂, L u₁)` is symmetric. -/
theorem dblOp_adjoint_isSymmetric (L : W →ₗ[ℝ] W) :
    (dblOp (LinearMap.adjoint L) L).IsSymmetric := by
  intro u v
  simp only [inner_eq_fst_snd, dblOp_fst, dblOp_snd, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]
  ring

omit [FiniteDimensional ℝ W] in
/-- The doubled operator has squared norm `‖L* u₂‖² + ‖L u₁‖²`. -/
theorem norm_sq_dblOp (A B : W →ₗ[ℝ] W) (u : WithLp 2 (W × W)) :
    ‖dblOp A B u‖ ^ 2 = ‖A u.snd‖ ^ 2 + ‖B u.fst‖ ^ 2 := by
  rw [norm_sq_eq_fst_snd]; rfl

/-- The doubled operator is orthogonal to the grading pointwise: `⟪P u, G u⟫ = 0`. -/
theorem inner_dblOp_grading (L : W →ₗ[ℝ] W) (u : WithLp 2 (W × W)) :
    ⟪dblOp (LinearMap.adjoint L) L u, grading u⟫_ℝ = 0 := by
  simp only [inner_eq_fst_snd, dblOp_fst, dblOp_snd, grading_fst, grading_snd,
    inner_neg_right, LinearMap.adjoint_inner_left]
  rw [real_inner_comm]; ring

/-- Upper squared bounds pass to the adjoint: if `‖L w‖² ≤ C ‖w‖²` for all `w`, then
`‖L* w‖² ≤ C ‖w‖²`. (From `‖L* w‖² = ⟪w, L L* w⟫` and Cauchy–Schwarz.) -/
theorem norm_sq_adjoint_le (L : W →ₗ[ℝ] W) {C : ℝ}
    (hC : ∀ w, ‖L w‖ ^ 2 ≤ C * ‖w‖ ^ 2) (w : W) :
    ‖LinearMap.adjoint L w‖ ^ 2 ≤ C * ‖w‖ ^ 2 := by
  set a := ‖LinearMap.adjoint L w‖
  have h1 : a ^ 2 = ⟪w, L (LinearMap.adjoint L w)⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have h2 : a ^ 2 ≤ ‖w‖ * ‖L (LinearMap.adjoint L w)‖ :=
    h1 ▸ real_inner_le_norm _ _
  have h3 := hC (LinearMap.adjoint L w)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ ‖L (LinearMap.adjoint L w)‖ := norm_nonneg _
  have hw : 0 ≤ ‖w‖ := norm_nonneg _
  -- `a⁴ ≤ ‖w‖² ‖L L* w‖² ≤ C ‖w‖² a²`
  have h4 : a ^ 4 ≤ ‖w‖ ^ 2 * (C * a ^ 2) := by
    have : a ^ 4 ≤ (‖w‖ * ‖L (LinearMap.adjoint L w)‖) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      nlinarith
    calc a ^ 4 ≤ (‖w‖ * ‖L (LinearMap.adjoint L w)‖) ^ 2 := this
      _ = ‖w‖ ^ 2 * ‖L (LinearMap.adjoint L w)‖ ^ 2 := by ring
      _ ≤ ‖w‖ ^ 2 * (C * a ^ 2) := by gcongr
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0]
    have : 0 ≤ C * ‖w‖ ^ 2 := by
      by_cases hw0 : w = 0
      · simp [hw0]
      · -- `C ≥ 0` follows from the bound at `w ≠ 0`
        have := hC w
        have hpos : 0 < ‖w‖ ^ 2 := by positivity
        nlinarith [sq_nonneg ‖L w‖]
    simpa using this
  · have ha2 : 0 < a ^ 2 := by positivity
    nlinarith

/-- Lower squared bounds pass to the adjoint: if `c ‖w‖² ≤ ‖L w‖²` for all `w`, then
`c ‖w‖² ≤ ‖L* w‖²`. (For `c > 0`, `L` is onto; write `w = L u` and use
`‖w‖² = ⟪L* w, u⟫`.) -/
theorem le_norm_sq_adjoint (L : W →ₗ[ℝ] W) {c : ℝ}
    (hc : ∀ w, c * ‖w‖ ^ 2 ≤ ‖L w‖ ^ 2) (w : W) :
    c * ‖w‖ ^ 2 ≤ ‖LinearMap.adjoint L w‖ ^ 2 := by
  rcases le_or_gt c 0 with hc0 | hc0
  · have : c * ‖w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 (by positivity)
    exact this.trans (by positivity)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have := hc u
    rw [hu, norm_zero] at this
    have : ‖u‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
  obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective.mp hinj) w
  set a := ‖LinearMap.adjoint L (L u)‖
  have h1 : ‖L u‖ ^ 2 = ⟪LinearMap.adjoint L (L u), u⟫_ℝ := by
    rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have h2 : ‖L u‖ ^ 2 ≤ a * ‖u‖ := h1 ▸ real_inner_le_norm _ _
  have h3 := hc u
  have hu : 0 ≤ ‖u‖ := norm_nonneg _
  have ha : 0 ≤ a := norm_nonneg _
  -- `c ‖Lu‖⁴ ≤ c a² ‖u‖² ≤ a² ‖Lu‖²`
  have h4 : ‖L u‖ ^ 4 ≤ a ^ 2 * ‖u‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith
  rcases (norm_nonneg (L u)).eq_or_lt with h0 | hpos
  · rw [← h0]; simp; positivity
  · have hL2 : 0 < ‖L u‖ ^ 2 := by positivity
    have : c * ‖L u‖ ^ 4 ≤ a ^ 2 * ‖L u‖ ^ 2 := by
      calc c * ‖L u‖ ^ 4 ≤ c * (a ^ 2 * ‖u‖ ^ 2) := by gcongr
        _ = a ^ 2 * (c * ‖u‖ ^ 2) := by ring
        _ ≤ a ^ 2 * ‖L u‖ ^ 2 := by gcongr
    nlinarith

/-- Two-sided squared bounds for `L` give the same two-sided bounds for its doubling. -/
theorem dblOp_adjoint_bounds (L : W →ₗ[ℝ] W) {c C : ℝ}
    (hb : ∀ w, c * ‖w‖ ^ 2 ≤ ‖L w‖ ^ 2 ∧ ‖L w‖ ^ 2 ≤ C * ‖w‖ ^ 2)
    (u : WithLp 2 (W × W)) :
    c * ‖u‖ ^ 2 ≤ ‖dblOp (LinearMap.adjoint L) L u‖ ^ 2 ∧
      ‖dblOp (LinearMap.adjoint L) L u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
  rw [norm_sq_dblOp, norm_sq_eq_fst_snd]
  have l1 := le_norm_sq_adjoint L (fun w => (hb w).1) u.snd
  have u1 := norm_sq_adjoint_le L (fun w => (hb w).2) u.snd
  have l2 := (hb u.fst).1
  have u2 := (hb u.fst).2
  constructor <;> nlinarith

omit [FiniteDimensional ℝ W] in
/-- Parseval for an orthonormal basis: `∑ₖ ⟪eₖ, a⟫² = ‖a‖²`. -/
theorem sum_inner_sq_eq_norm_sq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W) (a : W) :
    ∑ k, ⟪e k, a⟫_ℝ ^ 2 = ‖a‖ ^ 2 := by
  have := e.sum_inner_mul_inner a a
  rw [real_inner_self_eq_norm_sq] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm a (e k)]; ring

omit [FiniteDimensional ℝ W] in
/-- An operator anticommuting with the grading maps the second summand into the first:
`(S (0, y))₂ = 0`. -/
theorem snd_apply_inrL_of_anticommute {S : Module.End ℝ (WithLp 2 (W × W))}
    (hG : grading * S = -(S * grading)) (y : W) : (S (inrL y)).snd = 0 := by
  have h := congrArg (fun T : Module.End ℝ (WithLp 2 (W × W)) => (T (inrL y)).snd) hG
  have hg : grading (inrL y) = -inrL y := ext_fst_snd (by simp [WithLp.neg_fst])
    (by simp [WithLp.neg_snd])
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, hg, map_neg,
    grading_snd, neg_neg] at h
  -- `h : -a = a`
  have h2 : (2 : ℝ) • (S (inrL y)).snd = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

omit [FiniteDimensional ℝ W] in
/-- An operator anticommuting with the grading maps the first summand into the second:
`(S (y, 0))₁ = 0`. -/
theorem fst_apply_inlL_of_anticommute {S : Module.End ℝ (WithLp 2 (W × W))}
    (hG : grading * S = -(S * grading)) (y : W) : (S (inlL y)).fst = 0 := by
  have h := congrArg (fun T : Module.End ℝ (WithLp 2 (W × W)) => (T (inlL y)).fst) hG
  have hg : grading (inlL y) = inlL y := ext_fst_snd (by simp) (by simp)
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, hg, WithLp.neg_fst, grading_fst] at h
  -- `h : a = -a`
  have h2 : (2 : ℝ) • (S (inlL y)).fst = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

omit [FiniteDimensional ℝ W] in
/-- A symmetric operator `S` on `W ⊕₂ W` anticommuting with the grading: the squared images of
the basis vectors of the second summand have the same total as those of the first. -/
theorem hs_half_of_anticommute {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W)
    (S : Module.End ℝ (WithLp 2 (W × W))) (hS : S.IsSymmetric)
    (hG : grading * S = -(S * grading)) :
    ∑ j, ‖S (inrL (e j))‖ ^ 2 = ∑ j, ‖S (inlL (e j))‖ ^ 2 := by
  -- `S` maps each summand into the other one.
  have hr := snd_apply_inrL_of_anticommute hG
  have hl := fst_apply_inlL_of_anticommute hG
  -- Expand both sides in the basis and exchange the order of summation.
  have hR : ∀ j, ‖S (inrL (e j))‖ ^ 2 = ∑ k, ⟪e j, (S (inlL (e k))).snd⟫_ℝ ^ 2 := by
    intro j
    rw [norm_sq_eq_fst_snd, hr, norm_zero, ← sum_inner_sq_eq_norm_sq e]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ⟪e k, (S (inrL (e j))).fst⟫_ℝ = ⟪inlL (e k), S (inrL (e j))⟫_ℝ := by
      rw [inner_eq_fst_snd]; simp
    have h2 : ⟪S (inlL (e k)), inrL (e j)⟫_ℝ = ⟪e j, (S (inlL (e k))).snd⟫_ℝ := by
      rw [inner_eq_fst_snd]; simp [real_inner_comm]
    rw [h1, ← hS, h2]
  have hL : ∀ k, ‖S (inlL (e k))‖ ^ 2 = ∑ j, ⟪e j, (S (inlL (e k))).snd⟫_ℝ ^ 2 := by
    intro k
    simp only [norm_sq_eq_fst_snd, hl, norm_zero, ← sum_inner_sq_eq_norm_sq e]; simp
  simp_rw [hR, hL]
  exact Finset.sum_comm

end CubicRigidity
