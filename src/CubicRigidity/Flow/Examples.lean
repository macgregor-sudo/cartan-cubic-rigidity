module

public import CubicRigidity.Flow.RoundFlow

/-!
# The one-loop flow at the axial and diagonal cubics

## Main results

* Example 6.11, for the axial cubic `f_n` of a unit vector `e` in dimension `n`
  (`f_n(x) = s³ − 3s‖y‖²`, `x = s e + y`, `y ⊥ e`):
  - slices `L_axialCubic_axis` (`Y_s = diag(1,−1,…,−1)`) and `L_axialCubic_of_inner_eq_zero`
    (`Y_j = −(E_{sj} + E_{js})`);
  - `doubleContraction_axialCubic` (`M = diag(n,2,…,2)`), `doubleTraceSq_axialCubic`
    (`tr M² = n² + 4n − 4`), `tetrahedron_axialCubic` (`𝒫 = 2 − n`),
    `A4_axialCubic` (`A₄ = (3n² + 8n − 4)/8`);
  - `X_axialCubic` (6.7) with `X_axialCubic_two`, `X_axialCubic_three`;
  - the two rates `rescaledField_axialCubic_apply_axis`, `rescaledField_axialCubic_apply_mixed`
    and `axial_rates_eq_iff`.
* Remark 6.12, for the diagonal cubic `D = Σᵢ xᵢ³` of an orthonormal basis:
  `insert_diagonalCubic`, `triangleContraction_diagonalCubic` (both cubic terms of the field
  are multiples of `D`), `Solves.shape_eq_of_diagonalCubic` (constant shape along the flow from
  any nonzero multiple of `D`), `trVector_smul_diagonalCubic_ne_zero` (nonzero trace vector).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements
open RoundFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Two small cubics -/

omit [FiniteDimensional ℝ V] in
/-- The trilinear form of a difference. -/
theorem apply_sub_symmetricCubic (C D : SymmetricCubic V) (x y z : V) :
    (C - D).apply x y z = C.apply x y z - D.apply x y z := by
  rw [show C - D = C + (-1 : ℝ) • D by module, apply_add, apply_smul]
  ring

omit [FiniteDimensional ℝ V] in
/-- The trilinear form of a finite sum. -/
theorem apply_sum_symmetricCubic {ι : Type*} (s : Finset ι) (T : ι → SymmetricCubic V)
    (x y z : V) :
    (∑ i ∈ s, T i).apply x y z = ∑ i ∈ s, (T i).apply x y z := by
  simp only [SymmetricCubic.apply, map_sum, LinearMap.sum_apply, sum_inner]

/-- The product `(x,y) ↦ ⟪v,x⟫⟪v,y⟫ v`. -/
def cubeProduct (v : V) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun x y => (⟪v, x⟫ * ⟪v, y⟫) • v)
    (by intros; simp only [inner_add_right]; module)
    (by intros; simp only [inner_smul_right]; module)
    (by intros; simp only [inner_add_right]; module)
    (by intros; simp only [inner_smul_right]; module)

/-- The cube `v ⊗ v ⊗ v` of a vector, the cubic with form `⟪v,x⟫³`. -/
def cubeCubic (v : V) : SymmetricCubic V :=
  ofProduct (cubeProduct v)
    (fun x y => by simp only [cubeProduct, LinearMap.mk₂_apply]; rw [mul_comm])
    (fun x y z => by
      simp only [cubeProduct, LinearMap.mk₂_apply, inner_smul_left, RCLike.conj_to_real,
]
      ring)

omit [FiniteDimensional ℝ V] in
/-- `(v⊗v⊗v)(x,y,z) = ⟪v,x⟫⟪v,y⟫⟪v,z⟫`. -/
theorem apply_cubeCubic (v x y z : V) :
    (cubeCubic v).apply x y z = ⟪v, x⟫ * ⟪v, y⟫ * ⟪v, z⟫ := by
  simp only [cubeCubic, SymmetricCubic.apply, L_ofProduct, cubeProduct, LinearMap.mk₂_apply,
    inner_smul_left, RCLike.conj_to_real]

omit [FiniteDimensional ℝ V] in
/-- The product of the cube: `(v⊗v⊗v)(x,y) = ⟪v,x⟫⟪v,y⟫ v`. -/
theorem L_cubeCubic (v x y : V) : (cubeCubic v).L x y = (⟪v, x⟫ * ⟪v, y⟫) • v := rfl

omit [FiniteDimensional ℝ V] in
/-- Contracting one argument against a basis expansion: `Σₖ T(x,y,bₖ)⟪v,bₖ⟫ = T(x,y,v)`. -/
theorem sum_apply_mul_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (T : SymmetricCubic V) (x y v : V) :
    ∑ k, T.apply x y (b k) * ⟪v, b k⟫ = T.apply x y v := by
  simp only [SymmetricCubic.apply]
  rw [← b.sum_inner_mul_inner (T.L x y) v]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm v (b k)]

/-- The coefficient pairing with a cube: `⟪T, v⊗v⊗v⟫ = T(v,v,v)`. -/
theorem inner_cubeCubic (T : SymmetricCubic V) (v : V) : ⟪T, cubeCubic v⟫ = T.apply v v v := by
  let b := stdOrthonormalBasis ℝ V
  rw [inner_eq_tensorPairing, tensorPairing_eq_sum b]
  simp only [coefficient, apply_cubeCubic]
  have h3 : ∀ i j, ∑ k, T.apply (b i) (b j) (b k) * (⟪v, b i⟫ * ⟪v, b j⟫ * ⟪v, b k⟫) =
      ⟪v, b i⟫ * ⟪v, b j⟫ * T.apply (b i) (b j) v := by
    intro i j
    rw [← sum_apply_mul_inner b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [h3]
  have h2 : ∀ i, ∑ j, ⟪v, b i⟫ * ⟪v, b j⟫ * T.apply (b i) (b j) v =
      ⟪v, b i⟫ * T.apply (b i) v v := by
    intro i
    rw [← (T.apply_swap₂₃ (b i) v v), ← sum_apply_mul_inner b T (b i) v v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [T.apply_swap₂₃ (b i) (b j) v]
    ring
  simp_rw [h2]
  have h1 : ∀ i, ⟪v, b i⟫ * T.apply (b i) v v = T.apply v v (b i) * ⟪v, b i⟫ := by
    intro i
    rw [T.apply_swap₁₂ (b i) v v, T.apply_swap₂₃ v (b i) v]
    ring
  simp_rw [h1]
  exact sum_apply_mul_inner b T v v v

/-! ### Example 6.11: the axial cubic -/

section Axial

variable {e : V} (he : ‖e‖ = 1)
include he

omit [FiniteDimensional ℝ V] in
/-- `⟪e,e⟫ = 1` for a unit vector. -/
theorem inner_self_of_unit : ⟪e, e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, he]; norm_num

omit [FiniteDimensional ℝ V] in
/-- **Example 6.11, axial slice**: `Y_s = L_e = diag(1,−1,…,−1)`, i.e.
`L_e y = 2⟪e,y⟫e − y`. -/
theorem L_axialCubic_axis (y : V) : (axialCubic e).L e y = (2 * ⟪e, y⟫) • e - y := by
  rw [L_axialCubic, inner_self_of_unit he]
  module

omit [FiniteDimensional ℝ V] he in
/-- **Example 6.11, transverse slices**: for `b ⊥ e`, `Y_b = L_b = −(e bᵀ + b eᵀ)`, i.e.
`L_b y = −(⟪e,y⟫b + ⟪b,y⟫e)`. -/
theorem L_axialCubic_of_inner_eq_zero {b : V} (hb : ⟪e, b⟫ = 0) (y : V) :
    (axialCubic e).L b y = -(⟪e, y⟫ • b + ⟪b, y⟫ • e) := by
  rw [L_axialCubic, hb]
  module

/-- **Example 6.11, `M = diag(n,2,…,2)`**: `M x = 2x + (n−2)⟪e,x⟫e`. -/
theorem doubleContraction_axialCubic (x : V) :
    (axialCubic e).doubleContraction x = (2 : ℝ) • x + (((finrank ℝ V : ℝ) - 2) * ⟪e, x⟫) • e := by
  apply ext_inner_right ℝ
  intro y
  have h := two_inner_doubleContraction_of_round (isRound_axialCubic he) x y
  rw [trVector_axialCubic he, L_axialCubic] at h
  simp only [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_of_unit he,
    RCLike.conj_to_real] at h
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  linear_combination h / 2

/-- **Example 6.11**: the axis is an eigenvector of `M` with eigenvalue `n`. -/
theorem doubleContraction_axialCubic_axis :
    (axialCubic e).doubleContraction e = (finrank ℝ V : ℝ) • e := by
  rw [doubleContraction_axialCubic he, inner_self_of_unit he]
  module

omit he in
/-- **Example 6.11**: vectors orthogonal to the axis are eigenvectors of `M` with
eigenvalue `2`. -/
theorem doubleContraction_axialCubic_of_inner_eq_zero (he : ‖e‖ = 1) {b : V} (hb : ⟪e, b⟫ = 0) :
    (axialCubic e).doubleContraction b = (2 : ℝ) • b := by
  rw [doubleContraction_axialCubic he, hb]
  module

/-- **Example 6.11**: `tr M² = n² + 4n − 4`. -/
theorem doubleTraceSq_axialCubic :
    (axialCubic e).doubleTraceSq = (finrank ℝ V : ℝ) ^ 2 + 4 * finrank ℝ V - 4 := by
  let b := stdOrthonormalBasis ℝ V
  rw [doubleTraceSq, trace_eq_sum_inner b]
  have hj : ∀ j, ⟪b j, ((axialCubic e).doubleContraction * (axialCubic e).doubleContraction)
      (b j)⟫ = 4 + ((finrank ℝ V : ℝ) - 2) * ((finrank ℝ V : ℝ) + 2) * ⟪e, b j⟫ ^ 2 := by
    intro j
    have hbb : ⟪b j, b j⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j]; norm_num
    rw [mul_apply_eq_comp, doubleContraction_axialCubic he, doubleContraction_axialCubic he]
    simp only [inner_add_right, inner_smul_right, hbb, inner_self_of_unit he,
      real_inner_comm (b j) e]
    ring
  simp only [hj, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left, he,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← finrank_eq_card_basis b.toBasis]
  ring

/-- The triangle contraction of the axial cubic: `tr L_x L_y L_z = −(n−2)⟪e,x⟫⟪e,y⟫⟪e,z⟫`. -/
theorem triangleContraction_axialCubic :
    (axialCubic e).triangleContraction = (-((finrank ℝ V : ℝ) - 2)) • cubeCubic e := by
  apply cubic_ext
  intro x
  have h := two_trace_cube_of_round (isRound_axialCubic he) x
  rw [trVector_axialCubic he, doubleContraction_axialCubic he, squareMap_axialCubic,
    cubicForm_axialCubic] at h
  simp only [inner_smul_left, inner_add_left, inner_sub_right, inner_smul_right,
    inner_self_of_unit he, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    real_inner_comm x e] at h
  rw [cubicForm_smul, cubicForm, cubicForm, apply_cubeCubic]
  simp only [real_inner_comm x e]
  linear_combination h / 2

/-- **Example 6.11**: the tetrahedral contraction `𝒫 = 2 − n`. -/
theorem tetrahedron_axialCubic : (axialCubic e).tetrahedron = 2 - finrank ℝ V := by
  rw [tetrahedron, ← inner_eq_tensorPairing, triangleContraction_axialCubic he,
    inner_smul_right, inner_cubeCubic, apply_axialCubic, inner_self_of_unit he]
  ring

/-- **Example 6.11**: `A₄(f_n) = (3n² + 8n − 4)/8`. -/
theorem A4_axialCubic :
    A4 (axialCubic e) = (3 * (finrank ℝ V : ℝ) ^ 2 + 8 * finrank ℝ V - 4) / 8 := by
  rw [A4, doubleTraceSq_axialCubic he, tetrahedron_axialCubic he]
  ring

/-- A unit vector forces positive dimension. -/
theorem finrank_pos_of_unit : 0 < finrank ℝ V :=
  Module.finrank_pos_iff_exists_ne_zero.mpr ⟨e, by rintro rfl; simp at he⟩

/-- **Equation (6.7)**: `X(f_n) = n(n+2)(n−2)²(3n² + 17n − 10)/(24(3n−2)²)`. -/
theorem X_axialCubic :
    X (axialCubic e) =
      (finrank ℝ V : ℝ) * ((finrank ℝ V : ℝ) + 2) * ((finrank ℝ V : ℝ) - 2) ^ 2 *
          (3 * (finrank ℝ V : ℝ) ^ 2 + 17 * finrank ℝ V - 10) /
        (24 * (3 * (finrank ℝ V : ℝ) - 2) ^ 2) := by
  have hn : (1 : ℝ) ≤ finrank ℝ V := by exact_mod_cast finrank_pos_of_unit he
  have h3 : (3 * (finrank ℝ V : ℝ) - 2) ≠ 0 := by linarith
  have hnorm := norm_sq_axialCubic he
  have hN : 0 ≤ N (finrank ℝ V) := N_nonneg _
  have hpow : (Real.sqrt (N (finrank ℝ V)) / ‖axialCubic e‖) ^ 4 =
      N (finrank ℝ V) ^ 2 / (3 * (finrank ℝ V : ℝ) - 2) ^ 2 := by
    rw [div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, Real.sq_sqrt hN, hnorm]
  rw [X, shape, A4_smul, hpow, A4_axialCubic he, N]
  field_simp
  ring

/-- **Equation (6.7)**: `X(f_2) = 0`. -/
theorem X_axialCubic_two (h2 : finrank ℝ V = 2) : X (axialCubic e) = 0 := by
  rw [X_axialCubic he, h2]; norm_num

/-- **Equation (6.7)**: `X(f_3) = 85/98 = 170/196`. -/
theorem X_axialCubic_three (h3 : finrank ℝ V = 3) :
    X (axialCubic e) = 85 / 98 ∧ X (axialCubic e) = 170 / 196 := by
  rw [X_axialCubic he, h3]; norm_num

/-- The one-loop field at the axial cubic: `F(f_n) = (1/2 − (n+10)/4) f_n + ((n−2)/4) H_e`. -/
theorem rescaledField_axialCubic :
    rescaledField (axialCubic e) =
      ((1 : ℝ) / 2 - ((finrank ℝ V : ℝ) + 10) / 4) • axialCubic e -
        (1 / 4 : ℝ) • traceCubic ((-((finrank ℝ V : ℝ) - 2)) • e) := by
  rw [rescaledField_eq_of_round (isRound_axialCubic he), trVector_axialCubic he, one_mul]

/-- **Example 6.11, first rate**: `κ̇_sss = (1/2 − (8−n)/2) κ_sss`, with `κ_sss = 1`. -/
theorem rescaledField_axialCubic_apply_axis :
    (rescaledField (axialCubic e)).apply e e e =
        (1 / 2 - (8 - (finrank ℝ V : ℝ)) / 2) * (axialCubic e).apply e e e ∧
      (axialCubic e).apply e e e = 1 := by
  have hee := inner_self_of_unit he
  have h1 : (axialCubic e).apply e e e = 1 := by rw [apply_axialCubic, hee]; norm_num
  refine ⟨?_, h1⟩
  rw [rescaledField_axialCubic he, apply_sub_symmetricCubic, apply_smul, apply_smul,
    apply_traceCubic, h1]
  simp only [inner_smul_left, RCLike.conj_to_real, hee]
  ring

/-- **Example 6.11, second rate**: for a unit `b ⊥ e`,
`κ̇_sbb = (1/2 − (n+4)/2) κ_sbb`, with `κ_sbb = −1`. -/
theorem rescaledField_axialCubic_apply_mixed {b : V} (hb : ‖b‖ = 1) (heb : ⟪e, b⟫ = 0) :
    (rescaledField (axialCubic e)).apply e b b =
        (1 / 2 - ((finrank ℝ V : ℝ) + 4) / 2) * (axialCubic e).apply e b b ∧
      (axialCubic e).apply e b b = -1 := by
  have hee := inner_self_of_unit he
  have hbb := inner_self_of_unit hb
  have hbe : ⟪b, e⟫ = 0 := by rw [real_inner_comm]; exact heb
  have h1 : (axialCubic e).apply e b b = -1 := by
    rw [apply_axialCubic, hee, heb, hbb]; norm_num
  refine ⟨?_, h1⟩
  rw [rescaledField_axialCubic he, apply_sub_symmetricCubic, apply_smul, apply_smul,
    apply_traceCubic, h1]
  simp only [inner_smul_left, RCLike.conj_to_real, hee, heb, hbb]
  ring

omit [FiniteDimensional ℝ V] he in
/-- **Example 6.11**: the two rates agree only for `n = 2`. -/
theorem axial_rates_eq_iff (n : ℕ) :
    (1 / 2 - (8 - (n : ℝ)) / 2 = 1 / 2 - ((n : ℝ) + 4) / 2) ↔ n = 2 := by
  constructor
  · intro h
    have : (n : ℝ) = 2 := by linarith
    exact_mod_cast this
  · rintro rfl; norm_num

end Axial

/-! ### Remark 6.12: the diagonal cubic -/

section Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)

/-- The diagonal cubic `D(x) = Σᵢ ⟪bᵢ,x⟫³` of an orthonormal basis (Remark 6.12). -/
def diagonalCubic : SymmetricCubic V := ∑ i, cubeCubic (b i)

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
/-- `D(x,y,z) = Σᵢ ⟪bᵢ,x⟫⟪bᵢ,y⟫⟪bᵢ,z⟫`. -/
theorem apply_diagonalCubic (x y z : V) :
    (diagonalCubic b).apply x y z = ∑ i, ⟪b i, x⟫ * ⟪b i, y⟫ * ⟪b i, z⟫ := by
  simp only [diagonalCubic, apply_sum_symmetricCubic, apply_cubeCubic]

omit [FiniteDimensional ℝ V] in
/-- The slices of the diagonal cubic are diagonal: `L_x bⱼ = ⟪bⱼ,x⟫ bⱼ`. -/
theorem L_diagonalCubic_basis (x : V) (j : ι) :
    (diagonalCubic b).L x (b j) = ⟪b j, x⟫ • b j := by
  simp only [diagonalCubic, map_sum, LinearMap.sum_apply, L_cubeCubic, b.inner_eq_ite]
  simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The double contraction of the diagonal cubic is the identity. -/
theorem doubleContraction_diagonalCubic :
    (diagonalCubic b).doubleContraction = (1 : ℝ) • (LinearMap.id : V →ₗ[ℝ] V) := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [inner_doubleContraction_eq_sum_slices b]
  simp only [L_diagonalCubic_basis, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    b.orthonormal.1, real_inner_self_eq_norm_sq]
  simp only [one_pow, mul_one, one_smul, LinearMap.id_apply]
  rw [← b.sum_inner_mul_inner x y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (b j) x]
  ring

/-- **Remark 6.12**: the insertion term of the field at `D` is `3D`. -/
theorem insert_diagonalCubic :
    (diagonalCubic b).insert (diagonalCubic b).doubleContraction = (3 : ℝ) • diagonalCubic b := by
  rw [doubleContraction_diagonalCubic, insert_smul_id, mul_one]

/-- **Remark 6.12**: the triangle term of the field at `D` is `D`. -/
theorem triangleContraction_diagonalCubic :
    (diagonalCubic b).triangleContraction = diagonalCubic b := by
  apply SymmetricCubic.ext
  intro x y z
  rw [apply_triangleContraction, trace_eq_sum_inner b, apply_diagonalCubic]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_apply_eq_comp, L_diagonalCubic_basis, map_smul, inner_smul_right,
    b.orthonormal.1, real_inner_self_eq_norm_sq]
  simp only [one_pow, mul_one]
  ring

/-- The field at the diagonal cubic: `F(D) = −3D`. -/
theorem rescaledField_diagonalCubic :
    rescaledField (diagonalCubic b) = (-3 : ℝ) • diagonalCubic b := by
  rw [rescaledField, insert_diagonalCubic, triangleContraction_diagonalCubic]
  module

/-- Along the line: `F(tD) = (1/2 − 7t²/2)(tD)`. -/
theorem rescaledField_smul_diagonalCubic (t : ℝ) :
    rescaledField (t • diagonalCubic b) = (1 / 2 - 7 * t ^ 2 / 2) • (t • diagonalCubic b) := by
  rw [rescaledField_smul, rescaledField_diagonalCubic]
  module

/-- **Remark 6.12, constant shape.** Along every forward solution from a nonzero multiple
`κ₀ = tD` of the diagonal cubic, the shape stays equal to the shape of `κ₀`: both cubic terms
of the field are proportional to `D`, so the solution stays on the open ray through `κ₀`. -/
theorem Solves.shape_eq_of_diagonalCubic [Nonempty ι] {t : ℝ} (ht : t ≠ 0)
    {u : ℝ → SymmetricCubic V} (hu : Solves (t • diagonalCubic b) u) {s : ℝ} (hs : 0 ≤ s) :
    shape (u s) = shape (t • diagonalCubic b) := by
  have hD : diagonalCubic b ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := congrArg (fun T : SymmetricCubic V => T.apply (b i) (b i) (b i)) h0
    simp only [apply_diagonalCubic, b.inner_eq_ite, SymmetricCubic.apply_zero] at h
    simp at h
  have hκ : t • diagonalCubic b ≠ 0 := smul_ne_zero ht hD
  have hF : rescaledField (t • diagonalCubic b) ∈ ℝ ∙ (t • diagonalCubic b) := by
    rw [rescaledField_smul_diagonalCubic]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨p, hp, hps⟩ := RoundFlow.Solves.exists_pos_smul hκ hF hu hs
  rw [hps, shape_smul hp]

omit [DecidableEq ι] in
/-- The trace vector of the diagonal cubic is `Σᵢ bᵢ`. -/
theorem trVector_diagonalCubic : (diagonalCubic b).trVector = ∑ i, b i := by
  classical
  apply ext_inner_right ℝ
  intro x
  rw [inner_trVector, trace_eq_sum_inner b, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L_diagonalCubic_basis, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j]
  ring

omit [DecidableEq ι] in
/-- **Remark 6.12, nonzero trace vector**: every nonzero multiple of the diagonal cubic has
nonzero trace vector (so it is not in the Cartan cone). -/
theorem trVector_smul_diagonalCubic_ne_zero [Nonempty ι] {t : ℝ} (ht : t ≠ 0) :
    (t • diagonalCubic b).trVector ≠ 0 := by
  classical
  rw [trVector_smul, trVector_diagonalCubic]
  refine smul_ne_zero ht fun h0 => ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := congrArg (fun v => ⟪v, b i⟫) h0
  simp only [sum_inner, b.inner_eq_ite, inner_zero_left, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact one_ne_zero h

omit [DecidableEq ι] in
/-- A nonzero multiple of the diagonal cubic is not in the Cartan cone. -/
theorem smul_diagonalCubic_not_mem_cone [Nonempty ι] {t : ℝ} (ht : t ≠ 0) :
    t • diagonalCubic b ∉ cone V := fun h =>
  trVector_smul_diagonalCubic_ne_zero b ht (trVector_eq_zero_of_mem_cone h)

end Diagonal

end

end CubicRigidity
