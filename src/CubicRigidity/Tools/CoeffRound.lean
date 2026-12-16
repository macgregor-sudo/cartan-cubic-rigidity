module

public import CubicRigidity.Tools.SignStep
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Rounding a symmetric family to exact Clifford generators in Frobenius norm

This file proves the coefficient-norm rounding lemma of the paper (Lemma 6.5). For symmetric
operators `P₁, …, P_q` on a finite-dimensional real inner product space `U`, the Clifford defect
is `𝒟ᵢⱼ = ½(PᵢPⱼ + PⱼPᵢ) − δᵢⱼ I` and `d² = ∑ᵢⱼ ‖𝒟ᵢⱼ‖_F²`. If `d ≤ 1/5`, the sign rounding
procedure produces exact Clifford generators `Qᵢ` with `∑ᵢ ‖Pᵢ − Qᵢ‖_F² ≤ d² / (2(1 − 2d))`.

## Main definitions

* `CubicRigidity.frobInner`, `CubicRigidity.frobSq`: the Frobenius (Hilbert–Schmidt) inner
  product and squared norm of operators, as basis sums; `frobInner_eq_sum` shows that every
  orthonormal basis gives the same value.
* `CubicRigidity.cliffordDefect`, `CubicRigidity.defectSq`: the defect array `𝒟ᵢⱼ` and `d²`.
* `CubicRigidity.IsCliffordFamily`: symmetric `Qᵢ` with `Qᵢ² = I` and `QᵢQⱼ = −QⱼQᵢ` (`i ≠ j`).

## Main results

* `CubicRigidity.coeffround`: Lemma 6.5 for a finite family; every operator
  anticommuting with all `Pᵢ` also anticommutes with all `Qᵢ`.
* `CubicRigidity.exists_cliffordFamily_of_defect_lt`: the same bound under the weaker hypothesis
  `d < 1/2`, which is all the proof uses.
* `CubicRigidity.coeffround_five_sixths`: the consequence `∑ᵢ ‖Pᵢ − Qᵢ‖_F² ≤ (5/6) d²`.
* `CubicRigidity.coeffround_pencil`: the pencil form, an exact Clifford pencil `Q` with
  `Q(x)² = ‖x‖² I`, close to a symmetric pencil `P` on an orthonormal basis.

## Method

Induction on `q`, following the printed proof. With `B = P₁` and `J = sign B`, an eigenbasis of
`B` shows `μ² ≥ 1 − d` for every eigenvalue, `2(1 − d)‖B − J‖_F² ≤ ‖𝒟₁₁‖_F²` and
`(1 − d)‖Lᵢ‖_F² ≤ ‖𝒟₁ᵢ‖_F²`, where `Lᵢ` is the part of `Pᵢ` commuting with `J`. The remaining
generators are replaced by their parts `Hᵢ` anticommuting with `J`. Their defect is the part of
`𝒟ᵢⱼ` commuting with `J` minus `½(LᵢLⱼ + LⱼLᵢ)`, so the new error `d'` obeys
`d' ≤ √(d² − λ) + λ/(2(1 − d))` and `d'² ≤ d² − λ(1 − 2d)/(1 − d)`. Changes made at different
steps are Frobenius-orthogonal (one side commutes and the other anticommutes with a sign), so the
costs add. The sign of a symmetric operator and the split relative to an involution come from
`CubicRigidity.Tools.SignStep`; the spectral theorem is Mathlib's.
-/

@[expose] public section

namespace CubicRigidity

open Module RealInnerProductSpace

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-! ### The Frobenius inner product on operators -/

section Frobenius

/-- The Frobenius (Hilbert–Schmidt) inner product `∑ᵢ ⟪A bᵢ, B bᵢ⟫` of two operators, computed in
the standard orthonormal basis; `frobInner_eq_sum` shows that any orthonormal basis gives the
same value. -/
noncomputable def frobInner (A B : Module.End ℝ U) : ℝ :=
  ∑ i, ⟪A (stdOrthonormalBasis ℝ U i), B (stdOrthonormalBasis ℝ U i)⟫

/-- The squared Frobenius norm `‖A‖_F² = ∑ᵢ ‖A bᵢ‖²`. -/
noncomputable def frobSq (A : Module.End ℝ U) : ℝ := frobInner A A

/-- The Frobenius inner product is the trace of `A* B`. -/
theorem frobInner_eq_trace (A B : Module.End ℝ U) :
    frobInner A B = LinearMap.trace ℝ U (LinearMap.adjoint A * B) := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ U)]
  simp [frobInner, LinearMap.adjoint_inner_right]

/-- The Frobenius inner product may be computed in any orthonormal basis. -/
theorem frobInner_eq_sum {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ U)
    (A B : Module.End ℝ U) : frobInner A B = ∑ i, ⟪A (c i), B (c i)⟫ := by
  rw [frobInner_eq_trace, LinearMap.trace_eq_sum_inner _ c]
  simp [LinearMap.adjoint_inner_right]

/-- The squared Frobenius norm in any orthonormal basis. -/
theorem frobSq_eq_sum {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ U)
    (A : Module.End ℝ U) : frobSq A = ∑ i, ‖A (c i)‖ ^ 2 := by
  simp [frobSq, frobInner_eq_sum c]

/-- The squared Frobenius norm as the sum of the squared matrix entries in any orthonormal
basis. -/
theorem frobSq_eq_sum_entries {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ U)
    (A : Module.End ℝ U) : frobSq A = ∑ j, ∑ i, ⟪c i, A (c j)⟫ ^ 2 := by
  rw [frobSq_eq_sum c]
  exact Finset.sum_congr rfl fun j _ => norm_sq_eq_sum_inner_sq c _

/-- The squared Frobenius norm is nonnegative. -/
theorem frobSq_nonneg (A : Module.End ℝ U) : 0 ≤ frobSq A := by
  rw [frobSq_eq_sum (stdOrthonormalBasis ℝ U)]; positivity

/-- The Frobenius inner product is symmetric. -/
theorem frobInner_comm (A B : Module.End ℝ U) : frobInner A B = frobInner B A := by
  simp only [frobInner, real_inner_comm]

/-- The squared Frobenius norm of a sum. -/
theorem frobSq_add (A B : Module.End ℝ U) :
    frobSq (A + B) = frobSq A + 2 * frobInner A B + frobSq B := by
  simp only [frobSq, frobInner, LinearMap.add_apply, inner_add_left, inner_add_right,
    Finset.sum_add_distrib, real_inner_comm (A _) (B _)]
  ring

/-- Negation preserves the Frobenius norm. -/
theorem frobSq_neg (A : Module.End ℝ U) : frobSq (-A) = frobSq A := by
  simp [frobSq, frobInner]

/-- The Frobenius inner product is odd in its second argument. -/
theorem frobInner_neg_right (A B : Module.End ℝ U) : frobInner A (-B) = -frobInner A B := by
  simp [frobInner]

/-- `‖c A‖_F² = c² ‖A‖_F²`. -/
theorem frobSq_smul (c : ℝ) (A : Module.End ℝ U) : frobSq (c • A) = c ^ 2 * frobSq A := by
  simp only [frobSq, frobInner, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp; ring

/-- Cauchy–Schwarz for the Frobenius inner product. -/
theorem frobInner_le (A B : Module.End ℝ U) :
    frobInner A B ≤ √(frobSq A) * √(frobSq B) := by
  rw [frobSq_eq_sum (stdOrthonormalBasis ℝ U) A, frobSq_eq_sum (stdOrthonormalBasis ℝ U) B]
  calc frobInner A B ≤ ∑ i, ‖A (stdOrthonormalBasis ℝ U i)‖ * ‖B (stdOrthonormalBasis ℝ U i)‖ :=
        Finset.sum_le_sum fun i _ => real_inner_le_norm _ _
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Triangle inequality for the Frobenius norm, squared. -/
theorem frobSq_add_le (A B : Module.End ℝ U) :
    frobSq (A + B) ≤ (√(frobSq A) + √(frobSq B)) ^ 2 := by
  rw [frobSq_add, add_sq, Real.sq_sqrt (frobSq_nonneg A), Real.sq_sqrt (frobSq_nonneg B)]
  nlinarith [frobInner_le A B]

/-- The norm of an image is bounded by the Frobenius norm: `‖A x‖² ≤ ‖A‖_F² ‖x‖²`. -/
theorem norm_apply_sq_le_frobSq (A : Module.End ℝ U) (x : U) :
    ‖A x‖ ^ 2 ≤ frobSq A * ‖x‖ ^ 2 := by
  set b := stdOrthonormalBasis ℝ U
  have hx : A x = ∑ i, ⟪b i, x⟫ • A (b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp [map_sum, map_smul]
  have h1 : ‖A x‖ ≤ ∑ i, |⟪b i, x⟫| * ‖A (b i)‖ := by
    rw [hx]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_smul]
  have h2 : ∑ i, |⟪b i, x⟫| * ‖A (b i)‖ ≤ √(∑ i, |⟪b i, x⟫| ^ 2) * √(∑ i, ‖A (b i)‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h3 : ∑ i, |⟪b i, x⟫| ^ 2 = ‖x‖ ^ 2 := by
    simp only [sq_abs]; exact (norm_sq_eq_sum_inner_sq b x).symm
  rw [h3, Real.sqrt_sq (norm_nonneg _), ← frobSq_eq_sum b] at h2
  have h4 := h1.trans h2
  have h5 : 0 ≤ ‖A x‖ := norm_nonneg _
  calc ‖A x‖ ^ 2 ≤ (‖x‖ * √(frobSq A)) ^ 2 := pow_le_pow_left₀ h5 h4 2
    _ = frobSq A * ‖x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (frobSq_nonneg A)]; ring

/-- The Frobenius norm is submultiplicative. -/
theorem frobSq_mul_le (A B : Module.End ℝ U) : frobSq (A * B) ≤ frobSq A * frobSq B := by
  rw [frobSq_eq_sum (stdOrthonormalBasis ℝ U) (A * B), frobSq_eq_sum (stdOrthonormalBasis ℝ U) B,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => norm_apply_sq_le_frobSq A _

/-- The symmetrized product obeys `‖(A B + B A)/2‖_F² ≤ ‖A‖_F² ‖B‖_F²`. -/
theorem frobSq_symmProd_le (A B : Module.End ℝ U) :
    frobSq ((1 / 2 : ℝ) • (A * B + B * A)) ≤ frobSq A * frobSq B := by
  rw [frobSq_smul]
  have h := frobSq_add_le (A * B) (B * A)
  have hab : √(frobSq (A * B)) ≤ √(frobSq A * frobSq B) := Real.sqrt_le_sqrt (frobSq_mul_le A B)
  have hba : √(frobSq (B * A)) ≤ √(frobSq A * frobSq B) := by
    rw [mul_comm (frobSq A)]; exact Real.sqrt_le_sqrt (frobSq_mul_le B A)
  have hs : (√(frobSq (A * B)) + √(frobSq (B * A))) ^ 2 ≤ (2 * √(frobSq A * frobSq B)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (frobSq_nonneg A) (frobSq_nonneg B))] at hs
  nlinarith

/-- Minkowski's inequality for a finite family of operators in the Frobenius norm. -/
theorem sum_frobSq_sub_le {κ : Type*} [Fintype κ] (X Y : κ → Module.End ℝ U) :
    ∑ k, frobSq (X k - Y k) ≤ (√(∑ k, frobSq (X k)) + √(∑ k, frobSq (Y k))) ^ 2 := by
  have hk : ∀ k, frobSq (X k - Y k) ≤
      frobSq (X k) + 2 * (√(frobSq (X k)) * √(frobSq (Y k))) + frobSq (Y k) := by
    intro k
    have := frobSq_add_le (X k) (-Y k)
    rw [← sub_eq_add_neg, frobSq_neg, add_sq, Real.sq_sqrt (frobSq_nonneg _),
      Real.sq_sqrt (frobSq_nonneg _)] at this
    linarith
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun k => frobSq_nonneg (X k))
    (fun k => frobSq_nonneg (Y k))
  calc ∑ k, frobSq (X k - Y k)
      ≤ ∑ k, (frobSq (X k) + 2 * (√(frobSq (X k)) * √(frobSq (Y k))) + frobSq (Y k)) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = ∑ k, frobSq (X k) + 2 * ∑ k, √(frobSq (X k)) * √(frobSq (Y k)) + ∑ k, frobSq (Y k) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => frobSq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun k _ => frobSq_nonneg _)]
        linarith

/-- An operator commuting with a symmetric involution `J` is Frobenius-orthogonal to one
anticommuting with `J`. -/
theorem frobInner_eq_zero_of_commute_of_anticommute {J A C : Module.End ℝ U}
    (hJs : J.IsSymmetric) (hJ : J * J = 1) (hA : J * A = A * J) (hC : J * C = -(C * J)) :
    frobInner A C = 0 := by
  have hinv : Function.Involutive J := fun x => by
    have := LinearMap.congr_fun hJ x
    simpa [mul_apply_eq_comp] using this
  let Je : U ≃ₗᵢ[ℝ] U :=
    (LinearEquiv.ofInvolutive J hinv).isometryOfInner
      (fun x y => inner_map_map_of_involution hJs hJ x y)
  have hJe : ∀ x, Je x = J x := fun _ => rfl
  have h := frobInner_eq_sum ((stdOrthonormalBasis ℝ U).map Je) A C
  have hsum : ∑ i, ⟪A (((stdOrthonormalBasis ℝ U).map Je) i),
      C (((stdOrthonormalBasis ℝ U).map Je) i)⟫ = -frobInner A C := by
    rw [frobInner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [OrthonormalBasis.map_apply]
    have e1 : A (Je (stdOrthonormalBasis ℝ U i)) = J (A (stdOrthonormalBasis ℝ U i)) := by
      have := LinearMap.congr_fun hA (stdOrthonormalBasis ℝ U i)
      rw [hJe]; simpa [mul_apply_eq_comp] using this.symm
    have e2 : C (Je (stdOrthonormalBasis ℝ U i)) = -J (C (stdOrthonormalBasis ℝ U i)) := by
      have := LinearMap.congr_fun hC (stdOrthonormalBasis ℝ U i)
      simp only [mul_apply_eq_comp, LinearMap.neg_apply] at this
      rw [hJe, this, neg_neg]
    rw [e1, e2, inner_neg_right, inner_map_map_of_involution hJs hJ]
  linarith

end Frobenius

/-! ### The split relative to an involution, in Frobenius norm -/

section Split

variable {J A B : Module.End ℝ U}

omit [FiniteDimensional ℝ U] in
/-- The diagonal part of an operator commuting with the involution `J` is the operator itself. -/
theorem diagPart_eq_self_of_commute (hJ : J * J = 1) (h : J * A = A * J) : diagPart J A = A := by
  rw [diagPart_apply, h, mul_assoc, hJ, mul_one, ← two_smul ℝ A, smul_smul]
  norm_num

omit [FiniteDimensional ℝ U] in
/-- The diagonal part of an operator anticommuting with the involution `J` vanishes. -/
theorem diagPart_eq_zero_of_anticommute (hJ : J * J = 1) (h : J * A = -(A * J)) :
    diagPart J A = 0 := by
  rw [diagPart_apply, h, neg_mul, mul_assoc, hJ, mul_one, add_neg_cancel, smul_zero]

omit [FiniteDimensional ℝ U] in
/-- A product of two operators commuting with `J` commutes with `J`. -/
theorem commute_mul_of_commute (hA : J * A = A * J) (hB : J * B = B * J) :
    J * (A * B) = A * B * J := by
  rw [← mul_assoc, hA, mul_assoc, hB, mul_assoc]

omit [FiniteDimensional ℝ U] in
/-- A commuting operator times an anticommuting one anticommutes with `J`. -/
theorem anticommute_mul_of_commute_of_anticommute (hA : J * A = A * J) (hB : J * B = -(B * J)) :
    J * (A * B) = -(A * B * J) := by
  rw [← mul_assoc, hA, mul_assoc, hB, mul_neg, mul_assoc]

omit [FiniteDimensional ℝ U] in
/-- An anticommuting operator times a commuting one anticommutes with `J`. -/
theorem anticommute_mul_of_anticommute_of_commute (hA : J * A = -(A * J)) (hB : J * B = B * J) :
    J * (A * B) = -(A * B * J) := by
  rw [← mul_assoc, hA, neg_mul, mul_assoc, hB, mul_assoc]

omit [FiniteDimensional ℝ U] in
/-- A product of two operators anticommuting with `J` commutes with `J`. -/
theorem commute_mul_of_anticommute (hA : J * A = -(A * J)) (hB : J * B = -(B * J)) :
    J * (A * B) = A * B * J := by
  rw [← mul_assoc, hA, neg_mul, mul_assoc, hB, mul_neg, neg_neg, mul_assoc]

/-- Discarding the off-diagonal part does not increase the Frobenius norm: the two parts are
Frobenius-orthogonal. -/
theorem frobSq_diagPart_le (hJs : J.IsSymmetric) (hJ : J * J = 1) (X : Module.End ℝ U) :
    frobSq (diagPart J X) ≤ frobSq X := by
  have h := frobSq_add (diagPart J X) (offDiagPart J X)
  rw [diagPart_add_offDiagPart, frobInner_eq_zero_of_commute_of_anticommute hJs hJ
    (diagPart_commute hJ) (offDiagPart_anticommute hJ)] at h
  linarith [frobSq_nonneg (offDiagPart J X)]

end Split

/-! ### The Clifford defect of a family -/

section Defect

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Clifford defect `𝒟ᵢⱼ = ½(PᵢPⱼ + PⱼPᵢ) − δᵢⱼ I` of a family of operators. -/
noncomputable def cliffordDefect (P : ι → Module.End ℝ U) (i j : ι) : Module.End ℝ U :=
  (1 / 2 : ℝ) • (P i * P j + P j * P i) - if i = j then 1 else 0

/-- The squared total defect `d² = ∑ᵢⱼ ‖𝒟ᵢⱼ‖_F²`. -/
noncomputable def defectSq (P : ι → Module.End ℝ U) : ℝ :=
  ∑ i, ∑ j, frobSq (cliffordDefect P i j)

/-- Exact Clifford generators: symmetric operators `Qᵢ` with `Qᵢ² = I` and `QᵢQⱼ = −QⱼQᵢ` for
`i ≠ j`. -/
def IsCliffordFamily (Q : ι → Module.End ℝ U) : Prop :=
  (∀ i, (Q i).IsSymmetric) ∧ (∀ i, Q i * Q i = 1) ∧ ∀ i j, i ≠ j → Q i * Q j = -(Q j * Q i)

/-- The squared defect is nonnegative. -/
theorem defectSq_nonneg (P : ι → Module.End ℝ U) : 0 ≤ defectSq P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _

omit [FiniteDimensional ℝ U] [Fintype ι] in
/-- The defect array is symmetric: `𝒟ᵢⱼ = 𝒟ⱼᵢ`. -/
theorem cliffordDefect_comm (P : ι → Module.End ℝ U) (i j : ι) :
    cliffordDefect P i j = cliffordDefect P j i := by
  unfold cliffordDefect
  rw [add_comm (P i * P j)]
  simp only [eq_comm (a := i)]

omit [FiniteDimensional ℝ U] [Fintype ι] in
/-- The diagonal defect is `𝒟ᵢᵢ = Pᵢ² − I`. -/
theorem cliffordDefect_self (P : ι → Module.End ℝ U) (i : ι) :
    cliffordDefect P i i = P i * P i - 1 := by
  simp only [cliffordDefect, ↓reduceIte]
  rw [← two_smul ℝ (P i * P i), smul_smul]
  norm_num

omit [FiniteDimensional ℝ U] [Fintype ι] in
/-- Off the diagonal the defect is the symmetrized product `½(PᵢPⱼ + PⱼPᵢ)`. -/
theorem cliffordDefect_of_ne (P : ι → Module.End ℝ U) {i j : ι} (h : i ≠ j) :
    cliffordDefect P i j = (1 / 2 : ℝ) • (P i * P j + P j * P i) := by
  simp only [cliffordDefect, h, ↓reduceIte, sub_zero]

omit [FiniteDimensional ℝ U] in
/-- The defect entries of the later generators are those of the shortened family. -/
theorem cliffordDefect_succ {q : ℕ} (P : Fin (q + 1) → Module.End ℝ U) (i j : Fin q) :
    cliffordDefect P i.succ j.succ = cliffordDefect (fun k => P k.succ) i j := by
  simp [cliffordDefect, Fin.succ_inj]

/-- Splitting off the first generator: `d² = ‖𝒟₀₀‖² + 2 ∑ᵢ ‖𝒟₀ᵢ‖² + d_rest²`. -/
theorem defectSq_succ {q : ℕ} (P : Fin (q + 1) → Module.End ℝ U) :
    defectSq P = frobSq (cliffordDefect P 0 0) + 2 * ∑ i : Fin q, frobSq (cliffordDefect P 0 i.succ)
      + defectSq (fun k : Fin q => P k.succ) := by
  simp only [defectSq, Fin.sum_univ_succ, Finset.sum_add_distrib, cliffordDefect_succ]
  simp only [cliffordDefect_comm P _ 0]
  ring

/-- Re-indexing a family does not change its defect. -/
theorem defectSq_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (P : ι → Module.End ℝ U)
    (e : κ ≃ ι) : defectSq (P ∘ e) = defectSq P := by
  unfold defectSq
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [cliffordDefect, e.apply_eq_iff_eq]

end Defect

/-! ### One rounding step -/

section Step

omit [FiniteDimensional ℝ U] in
/-- The squared norm of a multiple of a unit vector. -/
theorem norm_smul_unit_sq {x : U} (hx : ‖x‖ = 1) (c : ℝ) : ‖c • x‖ ^ 2 = c ^ 2 := by
  rw [norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs]

/-- Scalar inequality behind the cost of replacing `B` by its sign: if `μ² ≥ 1 − d`, then
`2(1 − d)(μ − sign μ)² ≤ (μ² − 1)²`. -/
theorem two_mul_sub_sign_sq_le {μ d : ℝ} (hd : 0 ≤ d) (hμ : 1 - d ≤ μ ^ 2) (hne : μ ≠ 0) :
    2 * (1 - d) * (μ - Real.sign μ) ^ 2 ≤ (μ ^ 2 - 1) ^ 2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Real.sign_of_neg h]
    have h1 : 0 ≤ (μ - 1) ^ 2 - 2 * (1 - d) := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (μ + 1)) h1]
  · rw [Real.sign_of_pos h]
    have h1 : 0 ≤ (μ + 1) ^ 2 - 2 * (1 - d) := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (μ - 1)) h1]

/-- Scalar inequality behind the diagonal-block bound: if `μ², ν² ≥ 1 − d`, the entry
multiplier `(1 + sign μ sign ν)/2` of the diagonal part is controlled by the multiplier
`(μ + ν)/2` of the anticommutator. -/
theorem entry_multiplier_le {μ ν d : ℝ} (hμ : 1 - d ≤ μ ^ 2) (hν : 1 - d ≤ ν ^ 2)
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) :
    (1 - d) * ((1 + Real.sign μ * Real.sign ν) / 2) ^ 2 ≤ ((μ + ν) / 2) ^ 2 := by
  rcases lt_or_gt_of_ne hμ0 with h1 | h1 <;> rcases lt_or_gt_of_ne hν0 with h2 | h2
  · rw [Real.sign_of_neg h1, Real.sign_of_neg h2]
    rcases le_total μ ν with h | h <;> nlinarith
  · rw [Real.sign_of_neg h1, Real.sign_of_pos h2]; nlinarith
  · rw [Real.sign_of_pos h1, Real.sign_of_neg h2]; nlinarith
  · rw [Real.sign_of_pos h1, Real.sign_of_pos h2]
    rcases le_total μ ν with h | h <;> nlinarith

/-- One sign step in Frobenius norm. Let `B` be symmetric with `‖B² − I‖_F ≤ d < 1` and
`J = sign B`. Then `J² = I`, `2(1 − d)‖B − J‖_F² ≤ ‖B² − I‖_F²`, and for every `M` the part of
`M` commuting with `J` satisfies `(1 − d)‖M_diag‖_F² ≤ ‖½(BM + MB)‖_F²`. In an eigenbasis of `B`,
the anticommutator multiplies the entries of `M` in a same-sign block by averages of eigenvalues
of absolute value at least `√(1 − d)`. -/
theorem sign_step {B : Module.End ℝ U} (hB : B.IsSymmetric) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hD : frobSq (B * B - 1) ≤ d ^ 2) :
    signOp B * signOp B = 1 ∧ 2 * (1 - d) * frobSq (B - signOp B) ≤ frobSq (B * B - 1) ∧
      ∀ M : Module.End ℝ U,
        (1 - d) * frobSq (diagPart (signOp B) M) ≤ frobSq ((1 / 2 : ℝ) • (B * M + M * B)) := by
  obtain ⟨b, μ, -, hJd, hbi⟩ := exists_diag_signOp hB
  have hb1 : ∀ k, ‖b k‖ = 1 := fun k => b.orthonormal.1 k
  have hsq : ∀ k, (B * B - 1) (b k) = (μ k ^ 2 - 1) • b k := by
    intro k
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hbi, map_smul, smul_smul,
      one_apply_eq_self, sub_smul, one_smul]
    ring_nf
  -- every eigenvalue satisfies `μ² ≥ 1 − d`
  have hμ : ∀ k, 1 - d ≤ μ k ^ 2 := by
    intro k
    have h1 : (μ k ^ 2 - 1) ^ 2 ≤ d ^ 2 := by
      have := Finset.single_le_sum (f := fun j => ‖(B * B - 1) (b j)‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      rw [← frobSq_eq_sum b, hsq, norm_smul_unit_sq (hb1 k)] at this
      linarith
    nlinarith
  have hne : ∀ k, μ k ≠ 0 := by
    intro k h0; have := hμ k; rw [h0] at this; norm_num at this; linarith
  have hJs := signOp_isSymmetric hB
  have hs : ∀ k, signOp B (b k) = Real.sign (μ k) • b k := fun k =>
    signOp_apply_of_eigen hB (hbi k)
  refine ⟨?_, ?_, ?_⟩
  · rw [hJd, diagOp_mul, ← diagOp_one b]
    congr 1
    funext k
    simp only [Pi.mul_apply, Function.comp_apply, Pi.one_apply]
    rcases Real.sign_apply_eq_of_ne_zero _ (hne k) with h1 | h1 <;> rw [h1] <;> norm_num
  · rw [frobSq_eq_sum b, frobSq_eq_sum b, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hsq, norm_smul_unit_sq (hb1 k), LinearMap.sub_apply, hbi, hs, ← sub_smul,
      norm_smul_unit_sq (hb1 k)]
    exact two_mul_sub_sign_sq_le hd0 (hμ k) (hne k)
  · intro M
    rw [frobSq_eq_sum_entries b, frobSq_eq_sum_entries b, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have e1 : ⟪b a, ((1 / 2 : ℝ) • (B * M + M * B)) (b c)⟫ =
        (μ a + μ c) / 2 * ⟪b a, M (b c)⟫ := by
      simp only [LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, inner_smul_right,
        inner_add_right, hbi, map_smul]
      rw [← hB, hbi, inner_smul_left]
      simp only [conj_trivial]; ring
    have e2 : ⟪b a, (diagPart (signOp B) M) (b c)⟫ =
        (1 + Real.sign (μ a) * Real.sign (μ c)) / 2 * ⟪b a, M (b c)⟫ := by
      simp only [diagPart_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
        inner_smul_right, inner_add_right, hs, map_smul]
      rw [← hJs, hs, inner_smul_left]
      simp only [conj_trivial]; ring
    rw [e1, e2, mul_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (entry_multiplier_le (hμ a) (hμ c) (hne a) (hne c))
      (sq_nonneg _)

/-- After the step, the defect of the off-diagonal parts `Hᵢ` is the diagonal part of the old
defect minus the symmetrized products of the discarded diagonal parts `Lᵢ`, so
`d' ≤ ‖(𝒟ᵢⱼ)‖ + ∑ᵢ ‖Lᵢ‖_F²` in the array norm. -/
theorem defectSq_offDiagPart_le {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Module.End ℝ U}
    (hJs : J.IsSymmetric) (hJ : J * J = 1) (P : ι → Module.End ℝ U) :
    defectSq (fun i => offDiagPart J (P i)) ≤
      (√(defectSq P) + ∑ i, frobSq (diagPart J (P i))) ^ 2 := by
  set L : ι → Module.End ℝ U := fun i => diagPart J (P i)
  set H : ι → Module.End ℝ U := fun i => offDiagPart J (P i)
  have hL : ∀ i, J * L i = L i * J := fun i => diagPart_commute hJ
  have hH : ∀ i, J * H i = -(H i * J) := fun i => offDiagPart_anticommute hJ
  have hP : ∀ i, P i = L i + H i := fun i => diagPart_add_offDiagPart.symm
  have key : ∀ i j, cliffordDefect H i j =
      diagPart J (cliffordDefect P i j) - (1 / 2 : ℝ) • (L i * L j + L j * L i) := by
    intro i j
    have hδ : diagPart J (if i = j then (1 : Module.End ℝ U) else 0) =
        if i = j then (1 : Module.End ℝ U) else 0 := by
      apply diagPart_eq_self_of_commute hJ
      split_ifs <;> simp
    have expand : diagPart J (cliffordDefect P i j) =
        (1 / 2 : ℝ) • (L i * L j + L j * L i) + cliffordDefect H i j := by
      simp only [cliffordDefect, map_sub, map_smul, map_add, hδ, hP i, hP j, mul_add, add_mul]
      rw [diagPart_eq_self_of_commute hJ (commute_mul_of_commute (hL i) (hL j)),
        diagPart_eq_self_of_commute hJ (commute_mul_of_commute (hL j) (hL i)),
        diagPart_eq_self_of_commute hJ (commute_mul_of_anticommute (hH i) (hH j)),
        diagPart_eq_self_of_commute hJ (commute_mul_of_anticommute (hH j) (hH i)),
        diagPart_eq_zero_of_anticommute hJ
          (anticommute_mul_of_commute_of_anticommute (hL i) (hH j)),
        diagPart_eq_zero_of_anticommute hJ
          (anticommute_mul_of_commute_of_anticommute (hL j) (hH i)),
        diagPart_eq_zero_of_anticommute hJ
          (anticommute_mul_of_anticommute_of_commute (hH i) (hL j)),
        diagPart_eq_zero_of_anticommute hJ
          (anticommute_mul_of_anticommute_of_commute (hH j) (hL i))]
      module
    rw [expand]; abel
  -- pass to the Minkowski inequality over index pairs
  have hX : ∑ k : ι × ι, frobSq (diagPart J (cliffordDefect P k.1 k.2)) ≤ defectSq P := by
    rw [defectSq, ← Fintype.sum_prod_type']
    exact Finset.sum_le_sum fun k _ => frobSq_diagPart_le hJs hJ _
  have hY : ∑ k : ι × ι, frobSq ((1 / 2 : ℝ) • (L k.1 * L k.2 + L k.2 * L k.1)) ≤
      (∑ i, frobSq (L i)) ^ 2 := by
    calc _ ≤ ∑ k : ι × ι, frobSq (L k.1) * frobSq (L k.2) :=
          Finset.sum_le_sum fun k _ => frobSq_symmProd_le _ _
      _ = (∑ i, frobSq (L i)) ^ 2 := by
          rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  have hsum0 : 0 ≤ ∑ i, frobSq (L i) := Finset.sum_nonneg fun i _ => frobSq_nonneg _
  have hmink := sum_frobSq_sub_le (fun k : ι × ι => diagPart J (cliffordDefect P k.1 k.2))
    (fun k : ι × ι => (1 / 2 : ℝ) • (L k.1 * L k.2 + L k.2 * L k.1))
  have hdef : defectSq H = ∑ k : ι × ι, frobSq (diagPart J (cliffordDefect P k.1 k.2) -
      (1 / 2 : ℝ) • (L k.1 * L k.2 + L k.2 * L k.1)) := by
    rw [defectSq, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun k _ => by rw [key]
  rw [hdef]
  refine hmink.trans (pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt hX) ?_) 2)
  calc √(∑ k : ι × ι, frobSq ((1 / 2 : ℝ) • (L k.1 * L k.2 + L k.2 * L k.1)))
      ≤ √((∑ i, frobSq (L i)) ^ 2) := Real.sqrt_le_sqrt hY
    _ = ∑ i, frobSq (L i) := Real.sqrt_sq hsum0

/-- The scalar bookkeeping of one step. With `d² = a₀ + 2e + R`, step cost `c₀ + A` where
`2(1 − d)c₀ ≤ a₀` and `(1 − d)A ≤ e`, and new squared defect `D' ≤ (√R + A)²`, one has
`D' ≤ d²` and, for `d ≤ r < 1/2`, `c₀ + A + D'/(2(1 − 2r)) ≤ d²/(2(1 − 2r))`. -/
theorem step_arith {d r a₀ e R A c₀ D' : ℝ} (hd0 : 0 ≤ d) (hdr : d ≤ r) (hr : r < 1 / 2)
    (ha₀ : 0 ≤ a₀) (he : 0 ≤ e) (hR : 0 ≤ R) (hA0 : 0 ≤ A) (hd : d ^ 2 = a₀ + 2 * e + R)
    (hA : (1 - d) * A ≤ e) (hc₀ : 2 * (1 - d) * c₀ ≤ a₀) (hD : D' ≤ (√R + A) ^ 2) :
    D' ≤ d ^ 2 ∧ c₀ + A + D' / (2 * (1 - 2 * r)) ≤ d ^ 2 / (2 * (1 - 2 * r)) := by
  set s := √R with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = R := Real.sq_sqrt hR
  have hK : 0 < 1 - d := by linarith
  set lam := a₀ + 2 * e with hlam
  set c := lam / (2 * (1 - d)) with hc_def
  have hc : 2 * (1 - d) * c = lam := by rw [hc_def]; field_simp
  have hc0' : 0 ≤ c := by rw [hc_def]; positivity
  have hsum : c₀ + A ≤ c := by nlinarith
  have hsd : s ≤ d := by nlinarith
  -- `s + c ≤ d`, from `(d − s)(d + s) = λ` and `c (d + s) ≤ 2 d c ≤ λ`
  have hsc : s + c ≤ d := by
    have h1 : c * (d + s) ≤ (d - s) * (d + s) := by nlinarith
    rcases (add_nonneg hd0 hs0).eq_or_lt with h | h
    · have hd' : d = 0 := by linarith
      have : lam = 0 := by nlinarith
      have : c = 0 := by rw [hc_def, this, zero_div]
      linarith
    · nlinarith [le_of_mul_le_mul_right h1 h]
  have hAc : A ≤ c := by nlinarith
  have hD2 : D' ≤ s ^ 2 + 2 * d * c := by
    have h1 : (s + A) ^ 2 ≤ (s + c) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hgap : 2 * (1 - 2 * r) * c ≤ d ^ 2 - D' := by nlinarith
  have hpos : 0 < 2 * (1 - 2 * r) := by linarith
  refine ⟨by nlinarith, ?_⟩
  have hcd : c ≤ (d ^ 2 - D') / (2 * (1 - 2 * r)) := by
    rw [le_div_iff₀ hpos]; linarith
  calc c₀ + A + D' / (2 * (1 - 2 * r)) ≤ (d ^ 2 - D') / (2 * (1 - 2 * r)) +
        D' / (2 * (1 - 2 * r)) := by linarith
    _ = d ^ 2 / (2 * (1 - 2 * r)) := by rw [← add_div]; ring_nf

end Step

/-! ### The rounding procedure -/

section Round

/-- The rounding procedure for `q` generators, by induction on `q`, with a free threshold `r`.
If the defect `d = √(defectSq P)` satisfies `d ≤ r < 1/2`, replacing the first generator by its
sign, the others by their parts anticommuting with that sign, and recursing gives exact
generators `Q` with `∑ᵢ ‖Pᵢ − Qᵢ‖_F² ≤ d² / (2(1 − 2r))`. Every operator anticommuting with all
`Pᵢ` anticommutes with all `Qᵢ`. -/
theorem exists_cliffordFamily_fin (q : ℕ) :
    ∀ (P : Fin q → Module.End ℝ U), (∀ i, (P i).IsSymmetric) → ∀ r : ℝ,
      √(defectSq P) ≤ r → r < 1 / 2 →
      ∃ Q : Fin q → Module.End ℝ U, IsCliffordFamily Q ∧
        ∑ i, frobSq (P i - Q i) ≤ defectSq P / (2 * (1 - 2 * r)) ∧
        ∀ K : Module.End ℝ U, (∀ i, K * P i = -(P i * K)) → ∀ i, K * Q i = -(Q i * K) := by
  induction q with
  | zero =>
    intro P _ r _ _
    refine ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_,
      fun _ _ i => i.elim0⟩
    simp [defectSq]
  | succ q ih =>
    intro P hP r hdr hr
    set d := √(defectSq P) with hd_def
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hdsq : d ^ 2 = defectSq P := Real.sq_sqrt (defectSq_nonneg P)
    set B := P 0 with hB_def
    have hB : B.IsSymmetric := hP 0
    set J := signOp B with hJ_def
    set rest : Fin q → Module.End ℝ U := fun i => P i.succ with hrest
    set L : Fin q → Module.End ℝ U := fun i => diagPart J (rest i) with hL_def
    set H : Fin q → Module.End ℝ U := fun i => offDiagPart J (rest i) with hH_def
    have hsplit := defectSq_succ P
    have he0 : 0 ≤ ∑ i : Fin q, frobSq (cliffordDefect P 0 i.succ) :=
      Finset.sum_nonneg fun _ _ => frobSq_nonneg _
    have hR0 : 0 ≤ defectSq rest := defectSq_nonneg _
    have ha0 : frobSq (B * B - 1) ≤ d ^ 2 := by
      rw [← cliffordDefect_self, hdsq, hsplit]; linarith
    obtain ⟨hJ, hcost0, hdiag⟩ := sign_step hB hd0 (by linarith) ha0
    have hJs : J.IsSymmetric := signOp_isSymmetric hB
    have hA : (1 - d) * ∑ i, frobSq (L i) ≤ ∑ i : Fin q, frobSq (cliffordDefect P 0 i.succ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [cliffordDefect_of_ne P (Fin.succ_ne_zero i).symm]
      exact hdiag (rest i)
    have hHdef : defectSq H ≤ (√(defectSq rest) + ∑ i, frobSq (L i)) ^ 2 :=
      defectSq_offDiagPart_le hJs hJ rest
    obtain ⟨hD'le, hfin⟩ := step_arith hd0 hdr hr (frobSq_nonneg _) he0 hR0
      (Finset.sum_nonneg fun i _ => frobSq_nonneg (L i))
      (by rw [hdsq, hsplit, cliffordDefect_self]) hA
      (by rw [← cliffordDefect_self] at hcost0 ⊢; exact hcost0) hHdef
    have hHsym : ∀ i, (H i).IsSymmetric := fun i => offDiagPart_isSymmetric hJs (hP _)
    have hdH : √(defectSq H) ≤ r :=
      ((Real.sqrt_le_sqrt hD'le).trans_eq (Real.sqrt_sq hd0)).trans hdr
    obtain ⟨Q', ⟨hQs, hQsq, hQanti⟩, hQcost, hQK⟩ := ih H hHsym r hdH hr
    have hJQ : ∀ i, J * Q' i = -(Q' i * J) :=
      hQK J (fun i => offDiagPart_anticommute hJ)
    refine ⟨Fin.cons J Q', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJs
      · simpa using hQs i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJ
      · simpa using hQsq i
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using hJQ j
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [hJQ i, neg_neg]
        | succ j =>
          simpa using hQanti i j (fun h => hij (by rw [h]))
    · -- the cost: the first slot, plus orthogonal discarded and later changes
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have horth : ∀ i, frobSq (P i.succ - Q' i) = frobSq (L i) + frobSq (H i - Q' i) := by
        intro i
        have hPi : P i.succ - Q' i = L i + (H i - Q' i) := by
          rw [add_sub_assoc', diagPart_add_offDiagPart]
        have hHJ : J * H i = -(H i * J) := offDiagPart_anticommute hJ
        have hanti : J * (H i - Q' i) = -((H i - Q' i) * J) := by
          rw [mul_sub, sub_mul, hHJ, hJQ i]; abel
        rw [hPi, frobSq_add, frobInner_eq_zero_of_commute_of_anticommute hJs hJ
          (diagPart_commute hJ) hanti]
        ring
      simp only [horth, Finset.sum_add_distrib]
      rw [← hdsq]
      calc frobSq (B - J) + (∑ i, frobSq (L i) + ∑ i, frobSq (H i - Q' i))
          ≤ frobSq (B - J) + ∑ i, frobSq (L i) + defectSq H / (2 * (1 - 2 * r)) := by
            linarith
        _ ≤ d ^ 2 / (2 * (1 - 2 * r)) := hfin
    · intro K hK i
      have hKJ : K * J = -(J * K) := anticommute_signOp_of_anticommute hB (hK 0)
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hKJ
      · simpa using hQK K (fun j => offDiagPart_anticommute_of hKJ (hK j.succ)) i

/-- The rounding procedure for any finite index set: if `d = √(defectSq P) < 1/2`, there are
exact Clifford generators `Q` with `∑ᵢ ‖Pᵢ − Qᵢ‖_F² ≤ d² / (2(1 − 2d))`, and every operator
anticommuting with all `Pᵢ` anticommutes with all `Qᵢ`. -/
theorem exists_cliffordFamily_of_defect_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Module.End ℝ U) (hP : ∀ i, (P i).IsSymmetric) (hd : √(defectSq P) < 1 / 2) :
    ∃ Q : ι → Module.End ℝ U, IsCliffordFamily Q ∧
      ∑ i, frobSq (P i - Q i) ≤ defectSq P / (2 * (1 - 2 * √(defectSq P))) ∧
      ∀ K : Module.End ℝ U, (∀ i, K * P i = -(P i * K)) → ∀ i, K * Q i = -(Q i * K) := by
  let e := Fintype.equivFin ι
  obtain ⟨Q', ⟨hs, hsq, hanti⟩, hcost, hK⟩ := exists_cliffordFamily_fin _ (P ∘ e.symm)
    (fun i => hP _) (√(defectSq P)) (by rw [defectSq_comp_equiv]) hd
  rw [defectSq_comp_equiv] at hcost
  refine ⟨Q' ∘ e, ⟨fun i => hs _, fun i => hsq _, fun i j hij => hanti _ _ ?_⟩, ?_, ?_⟩
  · simpa using hij
  · calc ∑ i, frobSq (P i - (Q' ∘ e) i)
        = ∑ j, frobSq (P (e.symm j) - Q' (e (e.symm j))) := (e.symm.sum_comp _).symm
      _ = ∑ j, frobSq ((P ∘ e.symm) j - Q' j) := by simp
      _ ≤ _ := hcost
  · intro K hKP i
    simpa using hK K (fun j => hKP _) (e i)

/-- **Lemma 6.5.** For symmetric operators `P₁, …, P_q` on a finite-dimensional real
inner product space, put `𝒟ᵢⱼ = ½(PᵢPⱼ + PⱼPᵢ) − δᵢⱼ I` and `d² = ∑ᵢⱼ ‖𝒟ᵢⱼ‖_F²`. If `d ≤ 1/5`,
the sign rounding procedure produces exact generators `Qᵢ` (symmetric, `Qᵢ² = I`, pairwise
anticommuting) with `∑ᵢ ‖Pᵢ − Qᵢ‖_F² ≤ d² / (2(1 − 2d))`. Operators anticommuting with every
`Pᵢ` anticommute with every `Qᵢ`. -/
theorem coeffround {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Module.End ℝ U) (hP : ∀ i, (P i).IsSymmetric) (hd : √(defectSq P) ≤ 1 / 5) :
    ∃ Q : ι → Module.End ℝ U, IsCliffordFamily Q ∧
      ∑ i, frobSq (P i - Q i) ≤ defectSq P / (2 * (1 - 2 * √(defectSq P))) ∧
      ∀ K : Module.End ℝ U, (∀ i, K * P i = -(P i * K)) → ∀ i, K * Q i = -(Q i * K) :=
  exists_cliffordFamily_of_defect_lt P hP (by linarith)

/-- Under `d ≤ 1/5` the bound of `coeffround` gives `∑ᵢ ‖Pᵢ − Qᵢ‖_F² ≤ (5/6) d²`, the form used
in Lemma 6.6. -/
theorem coeffround_five_sixths {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Module.End ℝ U) (hP : ∀ i, (P i).IsSymmetric) (hd : √(defectSq P) ≤ 1 / 5) :
    ∃ Q : ι → Module.End ℝ U, IsCliffordFamily Q ∧
      ∑ i, frobSq (P i - Q i) ≤ 5 / 6 * defectSq P ∧
      ∀ K : Module.End ℝ U, (∀ i, K * P i = -(P i * K)) → ∀ i, K * Q i = -(Q i * K) := by
  obtain ⟨Q, hQ, hcost, hK⟩ := coeffround P hP hd
  refine ⟨Q, hQ, hcost.trans ?_, hK⟩
  have h0 := defectSq_nonneg P
  have hpos : 0 < 2 * (1 - 2 * √(defectSq P)) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

end Round

/-! ### The pencil form -/

section Pencil

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [FiniteDimensional ℝ U] in
/-- A linear combination of exact Clifford generators squares to the squared length of its
coefficients: `(∑ᵢ cᵢQᵢ)² = (∑ᵢ cᵢ²) I`. -/
theorem sum_smul_mul_self_of_isCliffordFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → Module.End ℝ U} (hQ : IsCliffordFamily Q) (c : ι → ℝ) :
    (∑ i, c i • Q i) * (∑ i, c i • Q i) = (∑ i, c i ^ 2) • (1 : Module.End ℝ U) := by
  set f : ι → ι → Module.End ℝ U := fun i j => (c i * c j) • (Q i * Q j) with hf_def
  have hS : (∑ i, c i • Q i) * (∑ i, c i • Q i) = ∑ i, ∑ j, f i j := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf_def, smul_mul_smul_comm]
  have hpair : ∀ i j, f i j + f j i =
      if i = j then (2 * c i ^ 2) • (1 : Module.End ℝ U) else 0 := by
    intro i j
    split_ifs with h
    · subst h
      rw [hf_def]; simp only [hQ.2.1 i, ← add_smul]; congr 1; ring
    · rw [hf_def]; simp only [hQ.2.2 i j h, mul_comm (c j) (c i), smul_neg, neg_add_cancel]
  have h2 : (2 : ℝ) • ∑ i, ∑ j, f i j = (2 : ℝ) • ((∑ i, c i ^ 2) • (1 : Module.End ℝ U)) := by
    calc (2 : ℝ) • ∑ i, ∑ j, f i j = ∑ i, ∑ j, f i j + ∑ i, ∑ j, f j i := by
          rw [two_smul, Finset.sum_comm (f := fun i j => f j i)]
      _ = ∑ i, ∑ j, (f i j + f j i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
      _ = ∑ i, (2 * c i ^ 2) • (1 : Module.End ℝ U) := by
          simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = _ := by rw [← Finset.sum_smul, smul_smul, Finset.mul_sum]
  rw [hS]
  exact smul_right_injective _ two_ne_zero h2

/-- **Lemma 6.5, pencil form.** Let `P : V → End U` be a linear pencil of symmetric
operators and `v` an orthonormal basis of `V`, and let `d` be the defect of the slices `P(vᵢ)`.
If `d ≤ 1/5`, there is an exact Clifford pencil `Q` (`Q x` symmetric with `Q(x)² = ‖x‖² I`)
with `∑ᵢ ‖P(vᵢ) − Q(vᵢ)‖_F² ≤ d² / (2(1 − 2d))`. Every operator anticommuting with all `P x`
anticommutes with all `Q x`. -/
theorem coeffround_pencil [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ V) (P : V →ₗ[ℝ] Module.End ℝ U) (hP : ∀ x, (P x).IsSymmetric)
    (hd : √(defectSq (fun i => P (v i))) ≤ 1 / 5) :
    ∃ Q : V →ₗ[ℝ] Module.End ℝ U, (∀ x, (Q x).IsSymmetric) ∧
      (∀ x, Q x * Q x = ‖x‖ ^ 2 • (1 : Module.End ℝ U)) ∧
      IsCliffordFamily (fun i => Q (v i)) ∧
      ∑ i, frobSq (P (v i) - Q (v i)) ≤
        defectSq (fun i => P (v i)) / (2 * (1 - 2 * √(defectSq (fun i => P (v i))))) ∧
      ∀ K : Module.End ℝ U, (∀ x, K * P x = -(P x * K)) → ∀ x, K * Q x = -(Q x * K) := by
  obtain ⟨Qf, hQ, hcost, hK⟩ := coeffround (fun i => P (v i)) (fun i => hP _) hd
  let Q : V →ₗ[ℝ] Module.End ℝ U := v.toBasis.constr ℝ Qf
  have hQv : ∀ i, Q (v i) = Qf i := fun i => by
    simp [Q]
  have hQx : ∀ x, Q x = ∑ i, ⟪v i, x⟫ • Qf i := fun x => by
    conv_lhs => rw [← v.sum_repr' x]
    simp [map_sum, map_smul, hQv]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [hQx, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => by rw [hQ.1 i y z]
  · intro x
    rw [hQx, sum_smul_mul_self_of_isCliffordFamily hQ, ← norm_sq_eq_sum_inner_sq v x]
  · simpa only [hQv] using hQ
  · simpa only [hQv] using hcost
  · intro K hKP x
    have hKQ := hK K (fun i => hKP (v i))
    rw [hQx, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, smul_mul_assoc, hKQ i, smul_neg]

end Pencil

end CubicRigidity
