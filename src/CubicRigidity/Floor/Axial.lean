module

public import CubicRigidity.Core.Deviation
public import ThirteenPlanes.HessianSpectrum.SquaresInvariance

/-!
# The axial cubic

For a unit vector `e` of a real inner product space `E` of dimension `n`, the **axial cubic**
`f_n(x) = s³ − 3s‖y‖²`, `x = s e + y`, `y ⊥ e`, equivalently
`f_n(x) = 4⟪e,x⟫³ − 3⟪e,x⟫‖x‖²`. It is the Chebyshev form `f_n` of the paper's Example 3.6; on the
unit sphere it is the Chebyshev polynomial `4s³ − 3s` of `s = ⟪e,x⟫`.

## Main results

* `CubicRigidity.axialCubic e`: the cubic, defined by its product
  `T(x,y) = (4⟪e,x⟫⟪e,y⟫ − ⟪x,y⟫) e − ⟪e,x⟫ y − ⟪e,y⟫ x`.
* `cubicForm_axialCubic`: `f_T(x) = 4⟪e,x⟫³ − 3⟪e,x⟫‖x‖²`.
* `squareMap_axialCubic`, `squareMap_axialCubic_split`: the vector square, which is
  `(s² − ‖y‖²) e − 2s y` for `x = s e + y`, `y ⊥ e`.
* `norm_squareMap_axialCubic`: `‖T(x,x)‖² = ‖x‖⁴` (so `8V_T(x) = ‖x‖⁴`).
* `norm_sq_axialCubic`: `‖T‖² = 3n − 2`.
* `trVector_axialCubic`: `h(T) = −(n − 2) e`.

## References

* Agrachev, Kozhasov and Uschmajew (2020), Theorem 1.3 and Corollary 1.15: this cubic is their
  Chebyshev form.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The product `T(x,y) = (4⟪e,x⟫⟪e,y⟫ − ⟪x,y⟫) e − ⟪e,x⟫ y − ⟪e,y⟫ x` of the axial cubic. -/
def axialProduct (e : E) : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ
    (fun x y => (4 * ⟪e, x⟫ * ⟪e, y⟫ - ⟪x, y⟫) • e - ⟪e, x⟫ • y - ⟪e, y⟫ • x)
    (by intros; simp only [inner_add_left, inner_add_right]; module)
    (by intros; simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; module)
    (by intros; simp only [inner_add_right]; module)
    (by intros; simp only [inner_smul_right]; module)

theorem axialProduct_apply (e x y : E) :
    axialProduct e x y = (4 * ⟪e, x⟫ * ⟪e, y⟫ - ⟪x, y⟫) • e - ⟪e, x⟫ • y - ⟪e, y⟫ • x := rfl

/-- **The axial cubic** `f(x) = 4⟪e,x⟫³ − 3⟪e,x⟫‖x‖²` (paper, Example 3.6), as a
symmetric cubic. For a unit `e` and `x = s e + y`, `y ⊥ e`, this is `s³ − 3s‖y‖²`. -/
def axialCubic (e : E) : SymmetricCubic E :=
  ofProduct (axialProduct e)
    (fun x y => by simp only [axialProduct_apply, real_inner_comm x y]; module)
    (fun x y z => by
      simp only [axialProduct_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm y z]
      ring)

theorem L_axialCubic (e x y : E) :
    (axialCubic e).L x y =
      (4 * ⟪e, x⟫ * ⟪e, y⟫ - ⟪x, y⟫) • e - ⟪e, x⟫ • y - ⟪e, y⟫ • x := rfl

/-- The trilinear form of the axial cubic:
`T(x,y,z) = 4⟪e,x⟫⟪e,y⟫⟪e,z⟫ − ⟪x,y⟫⟪e,z⟫ − ⟪e,x⟫⟪y,z⟫ − ⟪e,y⟫⟪x,z⟫`. -/
theorem apply_axialCubic (e x y z : E) :
    (axialCubic e).apply x y z =
      4 * ⟪e, x⟫ * ⟪e, y⟫ * ⟪e, z⟫ - ⟪x, y⟫ * ⟪e, z⟫ - ⟪e, x⟫ * ⟪y, z⟫ - ⟪e, y⟫ * ⟪x, z⟫ := by
  simp only [SymmetricCubic.apply, L_axialCubic, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real]
  ring

/-- The cubic form of the axial cubic: `f_T(x) = 4⟪e,x⟫³ − 3⟪e,x⟫‖x‖²`. -/
theorem cubicForm_axialCubic (e x : E) :
    cubicForm (axialCubic e) x = 4 * ⟪e, x⟫ ^ 3 - 3 * ⟪e, x⟫ * ‖x‖ ^ 2 := by
  rw [cubicForm, apply_axialCubic, real_inner_self_eq_norm_sq]
  ring

/-- The vector square of the axial cubic: `T(x,x) = (4⟪e,x⟫² − ‖x‖²) e − 2⟪e,x⟫ x`. -/
theorem squareMap_axialCubic (e x : E) :
    (axialCubic e).squareMap x = (4 * ⟪e, x⟫ ^ 2 - ‖x‖ ^ 2) • e - (2 * ⟪e, x⟫) • x := by
  rw [SymmetricCubic.squareMap, L_axialCubic, real_inner_self_eq_norm_sq]
  module

/-- The vector square in the split form of Example 3.6: for a unit `e` and
`x = s e + y` with `y ⊥ e`, `T(x,x) = (s² − ‖y‖²) e − 2s y`. -/
theorem squareMap_axialCubic_split {e : E} (he : ‖e‖ = 1) (s : ℝ) {y : E} (hy : ⟪e, y⟫ = 0) :
    (axialCubic e).squareMap (s • e + y) = (s ^ 2 - ‖y‖ ^ 2) • e - (2 * s) • y := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hs : ⟪e, s • e + y⟫ = s := by
    rw [inner_add_right, inner_smul_right, hee, hy]; ring
  have hn : ‖s • e + y‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hee, hy, real_inner_comm e y]
    ring
  rw [squareMap_axialCubic, hs, hn]
  module

/-- The vector square of the axial cubic has constant length on spheres: for a unit `e`,
`‖T(x,x)‖² = ‖x‖⁴`, i.e. `8V_T(x) = ‖x‖⁴` (paper, Example 3.6). -/
theorem norm_squareMap_axialCubic {e : E} (he : ‖e‖ = 1) (x : E) :
    ‖(axialCubic e).squareMap x‖ ^ 2 = ‖x‖ ^ 4 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [squareMap_axialCubic, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hee, real_inner_comm e x, real_inner_self_eq_norm_sq]
  ring

section Finite

variable [FiniteDimensional ℝ E]

/-- The Frobenius norm of a cubic as a sum over pairs of basis vectors:
`‖T‖² = Σᵢⱼ ‖T(bᵢ, bⱼ)‖²` for every orthonormal basis `b`. -/
theorem norm_sq_eq_sum_norm_L_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : SymmetricCubic E) : ‖T‖ ^ 2 = ∑ i, ∑ j, ‖T.L (b i) (b j)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_tensorPairing, tensorPairing_eq_sum b]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← b.sum_sq_inner_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coefficient, SymmetricCubic.apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- One slice of the axial cubic in Frobenius norm: for unit `e` and every orthonormal
basis `b`, `Σⱼ ‖T(x, bⱼ)‖² = (n − 2)⟪e,x⟫² + 2‖x‖²`. -/
theorem sum_norm_L_axialCubic_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {e : E} (he : ‖e‖ = 1) (x : E) :
    ∑ j, ‖(axialCubic e).L x (b j)‖ ^ 2 =
      ((finrank ℝ E : ℝ) - 2) * ⟪e, x⟫ ^ 2 + 2 * ‖x‖ ^ 2 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hj : ∀ j, ‖(axialCubic e).L x (b j)‖ ^ 2 =
      ⟪x, b j⟫ ^ 2 + ⟪e, x⟫ ^ 2 + ⟪e, b j⟫ ^ 2 * ‖x‖ ^ 2 -
        2 * ⟪e, x⟫ * (⟪e, b j⟫ * ⟪b j, x⟫) := by
    intro j
    have hbb : ⟪b j, b j⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j]; norm_num
    rw [L_axialCubic, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hee, hbb, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (b j) e, real_inner_comm x e, real_inner_comm (b j) x]
    ring
  simp only [hj, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, b.sum_sq_inner_left, b.sum_inner_mul_inner,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← finrank_eq_card_basis b.toBasis, he]
  ring

/-- **The Frobenius norm of the axial cubic** (paper, Example 3.6): for a unit `e` in
dimension `n`, `‖T‖² = 3n − 2`. -/
theorem norm_sq_axialCubic {e : E} (he : ‖e‖ = 1) :
    ‖axialCubic e‖ ^ 2 = 3 * (finrank ℝ E : ℝ) - 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [norm_sq_eq_sum_norm_L_sq b]
  simp only [sum_norm_L_axialCubic_sq b he, Finset.sum_add_distrib, ← Finset.mul_sum,
    b.sum_sq_inner_left, (b.orthonormal.1 _), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← finrank_eq_card_basis b.toBasis, he]
  ring

/-- **The trace vector of the axial cubic** (paper, Example 3.6): for a unit `e` in
dimension `n`, `h(T) = −(n − 2) e`. -/
theorem trVector_axialCubic {e : E} (he : ‖e‖ = 1) :
    (axialCubic e).trVector = (-((finrank ℝ E : ℝ) - 2)) • e := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  let b := stdOrthonormalBasis ℝ E
  refine ext_inner_right ℝ fun x => ?_
  rw [trVector, inner_riesz, LinearMap.comp_apply, trace_eq_sum_inner b, inner_smul_left,
    RCLike.conj_to_real]
  have hj : ∀ j, ⟪b j, (axialCubic e).L x (b j)⟫ =
      4 * ⟪e, x⟫ * ⟪e, b j⟫ ^ 2 - 2 * (⟪e, b j⟫ * ⟪b j, x⟫) - ⟪e, x⟫ := by
    intro j
    have hbb : ⟪b j, b j⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j]; norm_num
    rw [L_axialCubic]
    simp only [inner_sub_right, inner_smul_right, hbb]
    rw [real_inner_comm (b j) e, real_inner_comm (b j) x]
    ring
  simp only [hj, Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_sq_inner_left,
    b.sum_inner_mul_inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← finrank_eq_card_basis b.toBasis, he, real_inner_comm x e]
  ring

end Finite

end

end CubicRigidity
