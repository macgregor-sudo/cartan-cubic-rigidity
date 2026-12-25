module

public import CartanCubicRigidity.Definitions
public import CubicRigidity.Flow.GlobalODE
public import ThirteenPlanes.Cubic
public import ThirteenPlanes.CubicMetric
public import ThirteenPlanes.Potential
public import ThirteenPlanes.Potential.Contractions
public import ThirteenPlanes.EikonalRigidityStatements
public import ThirteenPlanes.AllCubicSquares
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The dictionary between coefficient arrays and symmetric cubics

The statement file works with ordered coefficient arrays `T : Tensor n` on `ℝⁿ`, symmetric under
`Sym T`, while the proofs work with the coordinate-free real symmetric cubics
`ThirteenPlanes.SymmetricCubic (E n)` of the package cartan-cubic-planes. This file builds the
translation between the two once.

The coefficient map `κ ↦ (κ(eᵢ, eⱼ, eₖ))_{i,j,k}` in the standard orthonormal basis of `ℝⁿ` is a
linear isometry from symmetric cubics (with the coefficient pairing, which sums over all ordered
triples) onto the subspace `symSpace n` of symmetric arrays (with the Frobenius norm, which also
counts every ordered triple).

## Main definitions

* `CubicRigidity.Bridge.symSpace n`: the subspace of symmetric arrays, `T ∈ symSpace n ↔ Sym T`.
* `CubicRigidity.Bridge.toCubic n : symSpace n ≃ₗᵢ[ℝ] SymmetricCubic (E n)`: the cubic with the
  given coefficients.
* `CubicRigidity.Bridge.embed n : SymmetricCubic (E n) →ₗᵢ[ℝ] Tensor n`: the coefficient array,
  that is, the inverse of `toCubic` followed by the inclusion.
* `CubicRigidity.Bridge.ofTensor n : Tensor n →L[ℝ] SymmetricCubic (E n)`: orthogonal projection
  to symmetric arrays followed by `toCubic`; a continuous left inverse of `embed`.

## Main results

* The dictionary, for `Sym T` and `κ = toCubic n ⟨T, hT⟩`: `sq_eq_squareMap`, `cubic_eq_apply`,
  `norm_toCubic`, `gram_eq_inner_doubleContraction`, `sum_gram_sq_eq_doubleTraceSq`,
  `sum_mul_triangle_eq_tetrahedron`, `A4_eq`, `A_eq_aFunction`, `floorA_eq_floorValue`,
  `field_eq_embed_rescaledField`, and `field_embed` for every cubic.
* Dynamics: `contDiff_field`, `contDiff_rescaledField`, `solves_iff`, `solves_eqOn` (uniqueness of
  array solutions), `sym_of_solves` (symmetry is preserved), `solves_ofTensor` (an array solution from
  a symmetric start is a solution of the cubic flow), `solves_embed` and `eqOn_embed_of_solves`.
* Transport helpers along `embed`: scaling, distance to sets, limits and variation of curves.

## References

* Earlier AI-generated work of the author: cartan-cubic-planes supplies the one-loop potential and
  its gradient field (`ThirteenPlanes.aFunction`, `ThirteenPlanes.PencilFlow.Statements.rescaledField`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped BigOperators RealInnerProductSpace

namespace CubicRigidity.Bridge

open Challenge.CartanRigidity
open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {n : ℕ}

/-- The standard orthonormal basis of `ℝⁿ`, in which the arrays are coefficients. -/
abbrev stdBasis (n : ℕ) : OrthonormalBasis (Fin n) ℝ (E n) := EuclideanSpace.basisFun (Fin n) ℝ

/-- The coordinates of a vector of `ℝⁿ` are its inner products with the standard basis. -/
theorem stdBasis_inner (x : E n) (i : Fin n) : ⟪stdBasis n i, x⟫ = x i :=
  EuclideanSpace.basisFun_inner (ι := Fin n) (𝕜 := ℝ) x i

/-! ### The subspace of symmetric arrays -/

/-- The subspace of arrays symmetric under every permutation of the three indices. -/
def symSpace (n : ℕ) : Submodule ℝ (Tensor n) where
  carrier := {T | Sym T}
  zero_mem' := fun i j k => by simp
  add_mem' := by
    intro S T hS hT i j k
    simp only [PiLp.add_apply]
    exact ⟨by rw [(hS i j k).1, (hT i j k).1], by rw [(hS i j k).2, (hT i j k).2]⟩
  smul_mem' := by
    intro c T hT i j k
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨by rw [(hT i j k).1], by rw [(hT i j k).2]⟩

/-- Membership in `symSpace n` is the symmetry predicate of the statement file. -/
@[simp] theorem mem_symSpace {T : Tensor n} : T ∈ symSpace n ↔ Sym T := Iff.rfl

/-- A symmetric array is unchanged by the transposition of the first and last indices. -/
theorem Sym.swap₁₃ {T : Tensor n} (hT : Sym T) (i j k : Fin n) : T (i,j,k) = T (k,j,i) := by
  rw [(hT i j k).1, (hT j i k).2, (hT j k i).1]

/-! ### The coefficient isometry -/

/-- The coefficient array of a cubic in the standard orthonormal basis, as a linear map. -/
def coeffMap (n : ℕ) : SymmetricCubic (E n) →ₗ[ℝ] Tensor n where
  toFun κ := WithLp.toLp 2 fun p => κ.apply (stdBasis n p.1) (stdBasis n p.2.1) (stdBasis n p.2.2)
  map_add' κ μ := by ext p; simp
  map_smul' c κ := by ext p; simp

/-- The entries of the coefficient array are the values on standard basis vectors. -/
theorem coeffMap_apply (κ : SymmetricCubic (E n)) (i j k : Fin n) :
    coeffMap n κ (i,j,k) = κ.apply (stdBasis n i) (stdBasis n j) (stdBasis n k) := rfl

/-- The Frobenius inner product of coefficient arrays is the coefficient pairing of the cubics. -/
theorem inner_coeffMap (κ μ : SymmetricCubic (E n)) :
    ⟪coeffMap n κ, coeffMap n μ⟫ = ⟪κ, μ⟫ := by
  rw [inner_eq_tensorPairing, tensorPairing_eq_sum (stdBasis n), PiLp.inner_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [coeffMap_apply, coefficient, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Coefficient arrays of cubics are symmetric. -/
theorem coeffMap_mem (κ : SymmetricCubic (E n)) : coeffMap n κ ∈ symSpace n := fun _ _ _ =>
  ⟨κ.apply_swap₁₂ _ _ _, κ.apply_swap₂₃ _ _ _⟩

/-- The coefficient map as a linear isometry into symmetric arrays. -/
def coeffSym (n : ℕ) : SymmetricCubic (E n) →ₗᵢ[ℝ] symSpace n :=
  ((coeffMap n).codRestrict (symSpace n) coeffMap_mem).isometryOfInner fun κ μ =>
    inner_coeffMap κ μ

/-- Every symmetric array is the coefficient array of a cubic (`ofCoefficients`). -/
theorem coeffSym_surjective : Function.Surjective (coeffSym n) := by
  rintro ⟨T, hT⟩
  refine ⟨ofCoefficients (stdBasis n) (fun i j k => T (i,j,k)) (fun i j k => (hT i j k).1)
    (fun i j k => (hT i j k).2), ?_⟩
  apply Subtype.ext
  ext ⟨i, j, k⟩
  exact ofCoefficients_apply_basis _ _ _ _ i j k

/-- The cubic whose coefficients in the standard orthonormal basis are the entries of a
symmetric array; a linear isometry for the Frobenius norm and the coefficient pairing. -/
def toCubic (n : ℕ) : symSpace n ≃ₗᵢ[ℝ] SymmetricCubic (E n) :=
  (LinearIsometryEquiv.ofSurjective (coeffSym n) coeffSym_surjective).symm

/-- The coefficient array of a cubic: the inverse of `toCubic` followed by the inclusion of
symmetric arrays. -/
def embed (n : ℕ) : SymmetricCubic (E n) →ₗᵢ[ℝ] Tensor n :=
  (symSpace n).subtypeₗᵢ.comp (toCubic n).symm.toLinearIsometry

/-- `embed` is the coefficient map. -/
theorem embed_eq_coeffMap (κ : SymmetricCubic (E n)) : embed n κ = coeffMap n κ := rfl

/-- The entries of `embed n κ` are the coefficients of `κ` in the standard basis. -/
@[simp] theorem embed_apply (κ : SymmetricCubic (E n)) (i j k : Fin n) :
    embed n κ (i,j,k) = κ.apply (stdBasis n i) (stdBasis n j) (stdBasis n k) := rfl

/-- Coefficient arrays lie in the subspace of symmetric arrays. -/
theorem embed_mem (κ : SymmetricCubic (E n)) : embed n κ ∈ symSpace n := coeffMap_mem κ

/-- Coefficient arrays are symmetric. -/
theorem sym_embed (κ : SymmetricCubic (E n)) : Sym (embed n κ) := coeffMap_mem κ

/-- `toCubic` inverts `embed`. -/
@[simp] theorem toCubic_embed (κ : SymmetricCubic (E n)) :
    toCubic n ⟨embed n κ, sym_embed κ⟩ = κ :=
  (toCubic n).apply_symm_apply κ

/-- `embed` inverts `toCubic` on symmetric arrays. -/
@[simp] theorem embed_toCubic {T : Tensor n} (hT : Sym T) :
    embed n (toCubic n ⟨T, hT⟩) = T := by
  change ((toCubic n).symm (toCubic n ⟨T, hT⟩) : Tensor n) = T
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- The coefficients of `toCubic n ⟨T, hT⟩` are the entries of `T`. -/
@[simp] theorem toCubic_apply_basis {T : Tensor n} (hT : Sym T) (i j k : Fin n) :
    (toCubic n ⟨T, hT⟩).apply (stdBasis n i) (stdBasis n j) (stdBasis n k) = T (i,j,k) := by
  rw [← embed_apply, embed_toCubic]

/-- Distinct cubics have distinct coefficient arrays. -/
theorem embed_injective : Function.Injective (embed n) := (embed n).injective

/-! ### Multilinear expansion in coordinates -/

/-- Expansion of the first argument of a cubic in the standard basis. -/
theorem apply_eq_sum₁ (κ : SymmetricCubic (E n)) (x y z : E n) :
    κ.apply x y z = ∑ a, x a * κ.apply (stdBasis n a) y z := by
  conv_lhs => rw [← (stdBasis n).sum_repr' x]
  rw [apply_sum₁]
  simp only [stdBasis_inner]

/-- A cubic is invariant under cyclic permutation of its three arguments. -/
theorem apply_rotate (κ : SymmetricCubic (E n)) (x y z : E n) :
    κ.apply x y z = κ.apply z x y := by
  rw [apply_swap₁₂ κ z x y, apply_swap₂₃ κ x z y]

/-- Expansion of the first two arguments of a cubic in the standard basis. -/
theorem apply_eq_sum₂ (κ : SymmetricCubic (E n)) (x y z : E n) :
    κ.apply x y z = ∑ i, ∑ j, x i * y j * κ.apply (stdBasis n i) (stdBasis n j) z := by
  rw [apply_eq_sum₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_swap₁₂, apply_eq_sum₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [apply_swap₁₂ κ (stdBasis n j)]
  ring

/-- The trilinear form of a cubic, expanded in the standard basis. -/
theorem apply_eq_sum (κ : SymmetricCubic (E n)) (x y z : E n) :
    κ.apply x y z = ∑ i, ∑ j, ∑ k,
      κ.apply (stdBasis n i) (stdBasis n j) (stdBasis n k) * x i * y j * z k := by
  rw [apply_eq_sum₂]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [apply_rotate, apply_eq_sum₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← apply_rotate]
  ring

/-- The trilinear form of `toCubic n ⟨T, hT⟩` is the contraction with the array `T`. -/
theorem toCubic_apply {T : Tensor n} (hT : Sym T) (x y z : E n) :
    (toCubic n ⟨T, hT⟩).apply x y z = ∑ i, ∑ j, ∑ k, T (i,j,k) * x i * y j * z k := by
  simp only [apply_eq_sum _ x y z, toCubic_apply_basis]

/-! ### The dictionary -/

/-- `sq T x` is the vector square `T(x,x)` of the cubic. -/
theorem sq_eq_squareMap {T : Tensor n} (hT : Sym T) (x : E n) :
    sq T x = (toCubic n ⟨T, hT⟩).squareMap x := by
  ext k
  have h : (toCubic n ⟨T, hT⟩).squareMap x k = (toCubic n ⟨T, hT⟩).apply x x (stdBasis n k) := by
    rw [← stdBasis_inner, real_inner_comm]
    rfl
  rw [h, apply_eq_sum₂]
  simp only [Challenge.CartanRigidity.sq, toCubic_apply_basis]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `cubic T x` is the cubic form `T(x,x,x)`. -/
theorem cubic_eq_apply {T : Tensor n} (hT : Sym T) (x : E n) :
    cubic T x = (toCubic n ⟨T, hT⟩).apply x x x := by
  rw [cubic, sq_eq_squareMap hT]
  rfl

/-- `toCubic` preserves the norm: the Frobenius norm of the array is that of the cubic. -/
@[simp] theorem norm_toCubic {T : Tensor n} (hT : Sym T) : ‖toCubic n ⟨T, hT⟩‖ = ‖T‖ := by
  rw [LinearIsometryEquiv.norm_map]
  rfl

/-- `embed` preserves the norm. -/
@[simp] theorem norm_embed (κ : SymmetricCubic (E n)) : ‖embed n κ‖ = ‖κ‖ :=
  (embed n).norm_map κ

/-- The Gram matrix of the slices is the double contraction `M = Σ L(e_a)²` in the standard
basis: `gram T i j = ⟪M eᵢ, eⱼ⟫`. -/
theorem gram_eq_inner_doubleContraction {T : Tensor n} (hT : Sym T) (i j : Fin n) :
    gram T i j = ⟪(toCubic n ⟨T, hT⟩).doubleContraction (stdBasis n i), stdBasis n j⟫ := by
  rw [inner_doubleContraction_eq_sum (stdBasis n)]
  simp only [toCubic_apply_basis, gram]

/-- The sum of the squared Gram entries is `tr M²`. -/
theorem sum_gram_sq_eq_doubleTraceSq {T : Tensor n} (hT : Sym T) :
    ∑ i, ∑ j, gram T i j ^ 2 = (toCubic n ⟨T, hT⟩).doubleTraceSq := by
  -- `tr M² = Σᵢ ⟪M eᵢ, M eᵢ⟫` because `M` is symmetric, then Parseval in the standard basis.
  have hsymm : ∀ x y : E n, ⟪(toCubic n ⟨T, hT⟩).doubleContraction x, y⟫ =
      ⟪(toCubic n ⟨T, hT⟩).doubleContraction y, x⟫ := by
    intro x y
    rw [inner_doubleContraction, inner_doubleContraction, LinearMap.trace_mul_comm]
  rw [doubleTraceSq, trace_eq_sum_inner (stdBasis n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, real_inner_comm, hsymm, ← (stdBasis n).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gram_eq_inner_doubleContraction hT, real_inner_comm (stdBasis n j), pow_two]

/-- The triangle contraction has coefficients `triangle T i j k`. -/
theorem triangleContraction_apply_basis {T : Tensor n} (hT : Sym T) (i j k : Fin n) :
    (toCubic n ⟨T, hT⟩).triangleContraction.apply (stdBasis n i) (stdBasis n j)
      (stdBasis n k) = triangle T i j k := by
  rw [apply_triangleContraction_eq_sum (stdBasis n)]
  simp only [toCubic_apply_basis, triangle]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [(hT i b a).2, (hT k c b).2]

/-- The contraction of `T` with its triangle is the tetrahedron `⟨κ, T(κ)⟩`. -/
theorem sum_mul_triangle_eq_tetrahedron {T : Tensor n} (hT : Sym T) :
    ∑ i, ∑ j, ∑ k, T (i,j,k) * triangle T i j k = (toCubic n ⟨T, hT⟩).tetrahedron := by
  rw [tetrahedron, tensorPairing_eq_sum (stdBasis n)]
  simp only [coefficient, toCubic_apply_basis, triangleContraction_apply_basis hT]

/-- The quartic part `A4` is `(3/8) tr M² + (1/2) ⟨κ, T(κ)⟩`. -/
theorem A4_eq {T : Tensor n} (hT : Sym T) :
    A4 T = 3 / 8 * (toCubic n ⟨T, hT⟩).doubleTraceSq +
      1 / 2 * (toCubic n ⟨T, hT⟩).tetrahedron := by
  rw [A4, sum_gram_sq_eq_doubleTraceSq hT, sum_mul_triangle_eq_tetrahedron hT]

/-- The one-loop potential `A` of the statement file is the A-function of cartan-cubic-planes. -/
theorem A_eq_aFunction {T : Tensor n} (hT : Sym T) :
    A T = aFunction (toCubic n ⟨T, hT⟩) := by
  rw [A, A4_eq hT, aFunction, ← inner_eq_tensorPairing, real_inner_self_eq_norm_sq,
    norm_toCubic]
  ring

/-- The A-function of a cubic is the potential, in the statement file, of its coefficient array. -/
theorem aFunction_eq_A (κ : SymmetricCubic (E n)) : aFunction κ = A (embed n κ) := by
  rw [A_eq_aFunction (sym_embed κ), toCubic_embed]

/-- The floor `-N/(4(n+10))` is `floorValue n = -n(n+2)/(8(n+10))`. -/
theorem floorA_eq_floorValue (n : ℕ) : floorA n = floorValue n := by
  have h : (n : ℝ) + 10 ≠ 0 := by positivity
  rw [floorA, floorValue, floorStrength, N]
  field_simp
  ring

/-- The Gram matrix is symmetric. -/
theorem gram_comm (T : Tensor n) (i j : Fin n) : gram T i j = gram T j i := by
  simp only [gram, mul_comm]

/-- A symmetric array is invariant under cyclic permutation of its indices. -/
theorem Sym.rotate {T : Tensor n} (hT : Sym T) (i j k : Fin n) : T (i,j,k) = T (k,i,j) := by
  rw [(hT k i j).1, (hT i k j).2]

/-- The trilinear form of a difference of cubics. -/
theorem apply_sub_eq (κ μ : SymmetricCubic (E n)) (x y z : E n) :
    (κ - μ).apply x y z = κ.apply x y z - μ.apply x y z := by
  rw [sub_eq_add_neg, apply_add, ← neg_one_smul ℝ μ, apply_smul]
  ring

/-- Inserting the double contraction in the first argument contracts with the Gram matrix. -/
theorem apply_doubleContraction_basis {T : Tensor n} (hT : Sym T) (i j k : Fin n) :
    (toCubic n ⟨T, hT⟩).apply ((toCubic n ⟨T, hT⟩).doubleContraction (stdBasis n i))
      (stdBasis n j) (stdBasis n k) = ∑ a, gram T i a * T (a,j,k) := by
  rw [apply_eq_sum₁]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [toCubic_apply_basis, ← stdBasis_inner, real_inner_comm,
    ← gram_eq_inner_doubleContraction hT]

/-- The array field at a symmetric array is the coefficient array of the cubic field
`½κ − ½ ins_κ M_κ − 2 T(κ)`. -/
theorem field_eq_embed_rescaledField {T : Tensor n} (hT : Sym T) :
    field T = embed n (PencilFlow.Statements.rescaledField (toCubic n ⟨T, hT⟩)) := by
  ext ⟨i, j, k⟩
  rw [embed_apply, PencilFlow.Statements.rescaledField, apply_sub_eq, apply_sub_eq, apply_smul,
    apply_smul, apply_smul, apply_insert, triangleContraction_apply_basis hT,
    toCubic_apply_basis,
    apply_swap₁₂ (toCubic n ⟨T, hT⟩) (stdBasis n i),
    apply_rotate (toCubic n ⟨T, hT⟩) (stdBasis n i) (stdBasis n j),
    apply_doubleContraction_basis hT, apply_doubleContraction_basis hT,
    apply_doubleContraction_basis hT]
  -- The three placements of the Gram matrix, written with the first index contracted.
  have hs : ∑ a, (T (i,j,a) * gram T a k + T (i,k,a) * gram T a j + T (j,k,a) * gram T a i) =
      ∑ a, gram T i a * T (a,j,k) + ∑ a, gram T j a * T (a,i,k) +
        ∑ a, gram T k a * T (a,i,j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gram_comm T a k, gram_comm T a j, gram_comm T a i, Sym.rotate hT i j a,
      Sym.rotate hT i k a, Sym.rotate hT j k a]
    ring
  simp only [field, PiLp.toLp_apply]
  rw [hs]
  ring

/-- The array field of a coefficient array is the coefficient array of the cubic field. -/
theorem field_embed (κ : SymmetricCubic (E n)) :
    field (embed n κ) = embed n (PencilFlow.Statements.rescaledField κ) := by
  rw [field_eq_embed_rescaledField (sym_embed κ), toCubic_embed]

/-- The field maps symmetric arrays to symmetric arrays. -/
theorem sym_field {T : Tensor n} (hT : Sym T) : Sym (field T) := by
  rw [field_eq_embed_rescaledField hT]
  exact sym_embed _

/-- `toCubic` of the field is the cubic field of `toCubic`. -/
theorem toCubic_field {T : Tensor n} (hT : Sym T) :
    toCubic n ⟨field T, sym_field hT⟩ =
      PencilFlow.Statements.rescaledField (toCubic n ⟨T, hT⟩) := by
  apply embed_injective
  rw [embed_toCubic, field_eq_embed_rescaledField hT]

/-! ### The continuous left inverse -/

/-- Orthogonal projection onto symmetric arrays followed by `toCubic`. -/
def ofTensor (n : ℕ) : Tensor n →L[ℝ] SymmetricCubic (E n) :=
  (toCubic n).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (symSpace n).orthogonalProjectionOnto

/-- On symmetric arrays `ofTensor` is `toCubic`. -/
theorem ofTensor_of_sym {T : Tensor n} (hT : Sym T) : ofTensor n T = toCubic n ⟨T, hT⟩ := by
  simp only [ofTensor, ContinuousLinearMap.comp_apply]
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨T, hT⟩ : symSpace n)]
  rfl

/-- `ofTensor` is a left inverse of `embed`. -/
@[simp] theorem ofTensor_embed (κ : SymmetricCubic (E n)) : ofTensor n (embed n κ) = κ := by
  rw [ofTensor_of_sym (sym_embed κ), toCubic_embed]

/-! ### Dynamics -/

/-- The array field is a polynomial map, hence smooth. -/
theorem contDiff_field {m : WithTop ℕ∞} : ContDiff ℝ m (field : Tensor n → Tensor n) := by
  refine contDiff_piLp' 2 fun p => ?_
  obtain ⟨i, j, k⟩ := p
  simp only [field, gram, triangle, PiLp.toLp_apply]
  fun_prop

/-- The array field is locally Lipschitz. -/
theorem locallyLipschitz_field : LocallyLipschitz (field : Tensor n → Tensor n) :=
  (contDiff_field (m := 1)).locallyLipschitz

/-- The cubic field is smooth. -/
theorem contDiff_rescaledField {m : WithTop ℕ∞} :
    ContDiff ℝ m (PencilFlow.Statements.rescaledField : SymmetricCubic (E n) → _) := by
  have h : (PencilFlow.Statements.rescaledField : SymmetricCubic (E n) → _) =
      fun κ => ofTensor n (field (embed n κ)) := by
    funext κ
    rw [field_embed, ofTensor_embed]
  rw [h]
  exact (ofTensor n).contDiff.comp (contDiff_field.comp (embed n).toContinuousLinearMap.contDiff)

/-- The cubic field is locally Lipschitz. -/
theorem locallyLipschitz_rescaledField :
    LocallyLipschitz (PencilFlow.Statements.rescaledField : SymmetricCubic (E n) → _) :=
  (contDiff_rescaledField (m := 1)).locallyLipschitz

/-- The trajectories of the statement file are the forward solutions of the abstract layer. -/
theorem solves_iff (T : Tensor n) (u : ℝ → Tensor n) : solves T u ↔ ODE.Solves field T u :=
  Iff.rfl

/-- Uniqueness of array trajectories on the half-line. -/
theorem solves_eqOn {T : Tensor n} {u v : ℝ → Tensor n} (hu : solves T u) (hv : solves T v) :
    EqOn u v (Ici 0) :=
  ODE.Solves.eqOn locallyLipschitz_field hu hv

/-- A trajectory from a symmetric array stays symmetric. -/
theorem sym_of_solves {T : Tensor n} {u : ℝ → Tensor n} (hT : Sym T) (hu : solves T u) {s : ℝ}
    (hs : 0 ≤ s) : Sym (u s) :=
  ODE.Solves.mem_submodule locallyLipschitz_field (symSpace n) (fun _ hx => sym_field hx) hT
    hu hs

/-- The coefficient array of a solution of the cubic flow solves the array equation. -/
theorem solves_embed {κ : SymmetricCubic (E n)} {w : ℝ → SymmetricCubic (E n)}
    (hw : ODE.Solves PencilFlow.Statements.rescaledField κ w) :
    solves (embed n κ) (fun s => embed n (w s)) :=
  ODE.Solves.map_linearIsometry (embed n) field_embed hw

/-- An array trajectory from a symmetric array is, read through `ofTensor` (which is `toCubic` at
every time `s ≥ 0`), a solution of the cubic flow from `toCubic n ⟨T, hT⟩`. -/
theorem solves_ofTensor {T : Tensor n} {u : ℝ → Tensor n} (hT : Sym T) (hu : solves T u) :
    ODE.Solves PencilFlow.Statements.rescaledField (toCubic n ⟨T, hT⟩)
      (fun s => ofTensor n (u s)) := by
  refine ⟨?_, fun s hs => ?_⟩
  · show ofTensor n (u 0) = _
    rw [hu.1, ofTensor_of_sym hT]
  have hsym := sym_of_solves hT hu hs
  have h := (ofTensor n).hasFDerivAt.comp_hasDerivWithinAt s (hu.2 s hs)
  have key : ofTensor n (field (u s)) =
      PencilFlow.Statements.rescaledField (ofTensor n (u s)) := by
    rw [ofTensor_of_sym hsym, ofTensor_of_sym (sym_field hsym), toCubic_field]
  rw [← key]
  exact h

/-- Along an array trajectory from a symmetric array, `u s = embed n (ofTensor n (u s))`. -/
theorem embed_ofTensor_of_solves {T : Tensor n} {u : ℝ → Tensor n} (hT : Sym T) (hu : solves T u)
    {s : ℝ} (hs : 0 ≤ s) : embed n (ofTensor n (u s)) = u s := by
  rw [ofTensor_of_sym (sym_of_solves hT hu hs), embed_toCubic]

/-- Every array trajectory from a symmetric array is the coefficient array of the solution of
the cubic flow. -/
theorem eqOn_embed_of_solves {T : Tensor n} {u : ℝ → Tensor n} {w : ℝ → SymmetricCubic (E n)}
    (hT : Sym T) (hu : solves T u)
    (hw : ODE.Solves PencilFlow.Statements.rescaledField (toCubic n ⟨T, hT⟩) w) :
    EqOn u (fun s => embed n (w s)) (Ici 0) := by
  have hT' : embed n (toCubic n ⟨T, hT⟩) = T := embed_toCubic hT
  refine solves_eqOn hu ?_
  have := solves_embed hw
  rwa [hT'] at this

/-! ### Transport along `embed` -/

/-- `embed` commutes with scaling. -/
theorem embed_smul (c : ℝ) (κ : SymmetricCubic (E n)) : embed n (c • κ) = c • embed n κ :=
  map_smul _ c κ

/-- `embed` preserves distances. -/
theorem dist_embed (κ μ : SymmetricCubic (E n)) : dist (embed n κ) (embed n μ) = dist κ μ :=
  (embed n).dist_map κ μ

/-- `embed` preserves the distance from a point to a set. -/
theorem infDist_embed_image (κ : SymmetricCubic (E n)) (S : Set (SymmetricCubic (E n))) :
    infDist (embed n κ) (embed n '' S) = infDist κ S :=
  infDist_image (embed n).isometry

/-- `embed` reflects and preserves limits. -/
theorem tendsto_embed_iff {α : Type*} {l : Filter α} {f : α → SymmetricCubic (E n)}
    {κ : SymmetricCubic (E n)} :
    Tendsto (fun a => embed n (f a)) l (𝓝 (embed n κ)) ↔ Tendsto f l (𝓝 κ) :=
  ((embed n).isometry.isEmbedding.tendsto_nhds_iff).symm

/-- `embed` preserves the variation of a curve on any set of times. -/
theorem eVariationOn_embed (f : ℝ → SymmetricCubic (E n)) (s : Set ℝ) :
    eVariationOn (fun t => embed n (f t)) s = eVariationOn f s := by
  simp only [eVariationOn, (embed n).isometry.edist_eq]

end CubicRigidity.Bridge
