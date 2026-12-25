module

public import CartanCubicRigidity.Definitions
public import CubicRigidity.Bridge.Cubic
public import CubicRigidity.Core.Cartan
public import PlaneComparator.Models
public import ThirteenPlanes.Peirce.SlotTransport

/-!
# The coordinate Cartan orbit equals the orbit of the proofs

The statement file describes Cartan's isoparametric cubics in coordinates
(`Challenge.CartanRigidity.orbit n`): a symmetric array `T` lies in the orbit when there is a real
linear isomorphism `I` from `ℝⁿ` onto the traceless Hermitian `3 × 3` matrices over `ℝ, ℂ, ℍ` or
the octonions that carries the Euclidean inner product to the trace pairing and the cubic form
of `T` to `√6 · Re tr (I x)³` (with the Jordan product in the octonionic case). The proofs use
`CubicRigidity.orbit V`, the pullbacks of the four model cubics of cartan-cubic-planes by linear
isometry equivalences. This file proves that the two descriptions agree.

The argument is the same for all four models. Each model has a surjective real linear map
`Ψ` from the model space of cartan-cubic-planes onto the model space of the statement file that carries
the inner product to the trace pairing and the model cubic to `√6 · Re tr X³`
(`cartanForm_iff_pullback`); a cubic is determined by its cubic form (polarization), and a linear
isomorphism that preserves inner products is a linear isometry equivalence.

## Main results

* `orbit_iff`: for a symmetric array `T`, `T ∈ Challenge.CartanRigidity.orbit n` iff the cubic
  with coefficients `T` lies in `CubicRigidity.orbit (E n)`; `embed_mem_orbit_iff` is the same
  statement for cubics.
* `cone_iff`, `embed_mem_cone_iff`: the same for the cones.
* `orbit_eq_image`, `cone_eq_image`: the orbit and cone of the statement file are the images
  under `embed` of those of the library.
* `orbit_nonempty_iff_allowed`, `allowed_iff`: the orbit of the statement file is nonempty exactly in
  dimensions `5, 8, 14, 26`, and the two `allowed` predicates agree.
* `infDist_cone`, `infDist_embed_orbit`, `infDist_embed_cone`: distances to the orbit and the cone
  are the same on both sides.

## References

* É. Cartan, *Sur des familles remarquables d'hypersurfaces isoparamétriques dans les espaces
  sphériques*, Math. Z. 45 (1939), Part I, §I (the four cubics).
* Earlier AI-generated work of the author: cartan-cubic-planes supplies the model cubics and the
  octonionic coordinate comparison (`Challenge.Bridge.albertModel`).
-/

@[expose] public section

noncomputable section

open Metric
open scoped BigOperators RealInnerProductSpace

namespace CubicRigidity.Bridge

open Challenge.CartanRigidity ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-! ### The common argument -/

section Generic

variable {V M Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommMonoid M] [Module ℝ M] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Transfer of a Cartan form along a model comparison. Let `Ψ : Q → M` be a surjective linear
map from an inner product space `Q` onto a real vector space `M` with a pairing `P` and a function
`c`, such that `P (Ψ a) (Ψ b) = ⟪a, b⟫` and `c (Ψ a) = C(a,a,a)` for a symmetric cubic `C` on `Q`.
Then a cubic `κ` on `V` has the form "`⟪x, y⟫ = P (I x) (I y)` and `κ(x,x,x) = c (I x)` for a
linear isomorphism `I : V ≃ M`" exactly when it is the pullback of `C` along a linear isometry
equivalence `V ≃ Q`. -/
theorem cartanForm_iff_pullback (Ψ : Q →ₗ[ℝ] M) (hΨ : Function.Surjective Ψ)
    (P : M → M → ℝ) (c : M → ℝ) (C : SymmetricCubic Q)
    (hP : ∀ a b, P (Ψ a) (Ψ b) = ⟪a, b⟫) (hc : ∀ a, c (Ψ a) = C.apply a a a)
    (κ : SymmetricCubic V) :
    (∃ I : V ≃ₗ[ℝ] M, (∀ x y, ⟪x, y⟫ = P (I x) (I y)) ∧ ∀ x, κ.apply x x x = c (I x)) ↔
      ∃ J : V ≃ₗᵢ[ℝ] Q, κ = C.pullback J.toLinearMap := by
  -- `Ψ` is injective, because it preserves the inner product.
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun a ha => ?_
    have h1 := hP a a
    have h0 := hP 0 0
    rw [ha] at h1
    rw [map_zero, inner_zero_left] at h0
    exact inner_self_eq_zero.1 (h1.symm.trans h0)
  let Φ : Q ≃ₗ[ℝ] M := LinearEquiv.ofBijective Ψ ⟨hinj, hΨ⟩
  have hΦ (a : Q) : Φ a = Ψ a := rfl
  constructor
  · rintro ⟨I, hI, hκ⟩
    -- The comparison `J = Φ⁻¹ ∘ I` preserves inner products.
    let J₀ : V ≃ₗ[ℝ] Q := I.trans Φ.symm
    have hΨJ (x : V) : Ψ (J₀ x) = I x := by
      rw [← hΦ]
      exact Φ.apply_symm_apply (I x)
    have hJ (x y : V) : ⟪J₀ x, J₀ y⟫ = ⟪x, y⟫ := by
      rw [← hP, hΨJ, hΨJ, hI]
    refine ⟨J₀.isometryOfInner hJ, Peirce.cubic_eq_of_diagonal_eq fun x => ?_⟩
    rw [pullback_apply, hκ x, ← hΨJ x, hc]
    rfl
  · rintro ⟨J, rfl⟩
    refine ⟨J.toLinearEquiv.trans Φ, fun x y => ?_, fun x => ?_⟩
    · change ⟪x, y⟫ = P (Ψ (J x)) (Ψ (J y))
      rw [hP, LinearIsometryEquiv.inner_map_map]
    · change (C.pullback J.toLinearMap).apply x x x = c (Ψ (J x))
      rw [pullback_apply, hc]
      rfl

end Generic

/-! ### The real model -/

/-- The real symmetric matrix of a point of the real model of cartan-cubic-planes, as an element of
the real model of the statement file. -/
def realModelMap : Peirce.RealTracelessSymmetric3 →ₗ[ℝ] RealModel where
  toFun x := ⟨⟨Peirce.realTraceMatrix x, by
      have h := ((Peirce.realTraceMatrix_range (Peirce.realTraceMatrix x)).1 ⟨x, rfl⟩).1
      change star (Peirce.realTraceMatrix x) = Peirce.realTraceMatrix x
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, h]⟩,
    ((Peirce.realTraceMatrix_range (Peirce.realTraceMatrix x)).1 ⟨x, rfl⟩).2⟩
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext
    ext i j
    simp [Peirce.realTraceMatrix]
  map_smul' r x := by
    apply Subtype.ext; apply Subtype.ext
    ext i j
    simp [Peirce.realTraceMatrix]

/-- `realModelMap` reads off the real matrix. -/
theorem realModelMap_val (x : Peirce.RealTracelessSymmetric3) :
    (realModelMap x).val.val = Peirce.realTraceMatrix x := rfl

/-- Every traceless real symmetric matrix comes from the real model of cartan-cubic-planes. -/
theorem realModelMap_surjective : Function.Surjective realModelMap := by
  intro a
  have hs : Matrix.transpose a.val.val = a.val.val := by
    have h : star a.val.val = a.val.val := a.val.property
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have ht : Matrix.trace a.val.val = 0 := a.property
  obtain ⟨x, hx⟩ := (Peirce.realTraceMatrix_range a.val.val).2 ⟨hs, ht⟩
  exact ⟨x, Subtype.ext (Subtype.ext hx)⟩

/-! ### The complex model -/

/-- The complex Hermitian matrix of a point of the complex model of cartan-cubic-planes, as an
element of the complex model of the statement file. The additive and module structures of the source are
named explicitly as those coming from its inner product space structure, so that this map has the
same type as the comparison expected in `cartanForm_iff_pullback` (the submodule structures are
definitionally equal, but unifying them unfolds the complex matrix entries and is very slow). -/
def complexModelMap : @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) ThirteenPlanes.TracelessHermitian3
    TracelessComplexHermitian3 NormedAddCommGroup.toAddCommGroup.toAddCommMonoid _
    (@NormedSpace.toModule ℝ _ _ _ InnerProductSpace.toNormedSpace) _ where
  toFun x := ⟨⟨ThirteenPlanes.TracelessHermitian3.toMatrix x, x.isHermitian⟩, x.trace_eq_zero⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every traceless complex Hermitian matrix comes from the complex model. -/
theorem complexModelMap_surjective : Function.Surjective complexModelMap := fun a =>
  ⟨ThirteenPlanes.TracelessHermitian3.ofMatrix (complexMatrix a) a.val.property a.property, rfl⟩

/-- `complexModelMap` reads off the complex matrix. -/
theorem complexModelMap_matrix (x : ThirteenPlanes.TracelessHermitian3) :
    complexMatrix (complexModelMap x) = ThirteenPlanes.TracelessHermitian3.toMatrix x := rfl

/-- The inner product of the complex model is the real trace pairing `Re tr (XY)`. -/
theorem complexModelMap_tracePairing (a b : ThirteenPlanes.TracelessHermitian3) :
    (Matrix.trace (complexMatrix (complexModelMap a) * complexMatrix (complexModelMap b))).re =
      ⟪a, b⟫ := by
  rw [complexModelMap_matrix, complexModelMap_matrix,
    ThirteenPlanes.TracelessHermitian3.inner_eq_tracePairing]
  rfl

/-- The complex Cartan cubic is `√6 · Re tr X³`. -/
theorem complexModelMap_traceCube (a : ThirteenPlanes.TracelessHermitian3) :
    Real.sqrt 6 * (Matrix.trace (complexMatrix (complexModelMap a) ^ 3)).re =
      Peirce.complexCartanCubic.apply a a a := by
  rw [complexModelMap_matrix, Peirce.complexCartanCubic_diagonal]

/-! ### The quaternionic model -/

/-- A Hermitian quaternionic matrix with vanishing real trace has vanishing trace: its diagonal
entries are real. -/
theorem quaternion_trace_eq_zero {A : Matrix (Fin 3) (Fin 3) (Quaternion ℝ)} (hA : A.IsHermitian)
    (h : QuaternionicMUB.rtrace A = 0) : Matrix.trace A = 0 := by
  have hd (i : Fin 3) : star (A i i) = A i i := hA.apply i i
  have hre (i : Fin 3) : (A i i).imI = 0 ∧ (A i i).imJ = 0 ∧ (A i i).imK = 0 := by
    have h := hd i
    rw [Quaternion.ext_iff] at h
    simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star] at h
    exact ⟨by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have hr : (A 0 0).re + (A 1 1).re + (A 2 2).re = 0 := by
    simpa [QuaternionicMUB.rtrace, Fin.sum_univ_three] using h
  ext <;> simp [Matrix.trace, Fin.sum_univ_three, hr, (hre 0).1, (hre 1).1, (hre 2).1,
    (hre 0).2.1, (hre 1).2.1, (hre 2).2.1, (hre 0).2.2, (hre 1).2.2, (hre 2).2.2]

/-- The real trace is the real part of the quaternionic trace. -/
theorem rtrace_eq_re_trace (A : Matrix (Fin 3) (Fin 3) (Quaternion ℝ)) :
    QuaternionicMUB.rtrace A = (Matrix.trace A).re := by
  simp [QuaternionicMUB.rtrace, Matrix.trace, Fin.sum_univ_three]

/-- The quaternionic Hermitian matrix of a point of the quaternionic model of cartan-cubic-planes,
as an element of the quaternionic model of the statement file. -/
def quatModelMap : QuaternionicMUB.TracelessHilbert →ₗ[ℝ] QuatModel where
  toFun x := ⟨⟨QuaternionicMUB.traceMat x, QuaternionicMUB.traceMat_hermitian x⟩,
    quaternion_trace_eq_zero (QuaternionicMUB.traceMat_hermitian x)
      (QuaternionicMUB.traceMat_trace x)⟩
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext
    exact map_add QuaternionicMUB.traceMat x y
  map_smul' r x := by
    apply Subtype.ext; apply Subtype.ext
    exact map_smul QuaternionicMUB.traceMat r x

/-- `quatModelMap` reads off the quaternionic matrix. -/
theorem quatModelMap_val (x : QuaternionicMUB.TracelessHilbert) :
    (quatModelMap x).val.val = QuaternionicMUB.traceMat x := rfl

/-- Every traceless quaternionic Hermitian matrix comes from the quaternionic model. -/
theorem quatModelMap_surjective : Function.Surjective quatModelMap := by
  intro a
  let A := a.val.val
  have hA : A.IsHermitian := a.val.property
  have ht : Matrix.trace A = 0 := a.property
  let v : QuaternionicMUB.MatrixHilbert := WithLp.toLp 2 fun ij => A ij.1 ij.2
  have hv : v ∈ QuaternionicMUB.tracelessHilbertSubmodule := by
    refine ⟨hA, ?_⟩
    change QuaternionicMUB.rtrace A = 0
    rw [rtrace_eq_re_trace, ht]
    rfl
  exact ⟨⟨v, hv⟩, rfl⟩

/-! ### The octonionic model -/

/-- The octonionic Hermitian coordinates of a point of the native Albert model of
cartan-cubic-planes (`Challenge.Bridge.albertModel`), as an element of the model of the statement file. -/
def albertModelMap : NativeTraceless →ₗ[ℝ] Challenge.CartanRigidity.TracelessHermitian3 :=
  (Challenge.Bridge.albertModel : NativeTraceless ≃ₗ[ℝ] Challenge.TracelessHermitian3).toLinearMap

/-- Every traceless octonionic Hermitian matrix comes from the native Albert model. -/
theorem albertModelMap_surjective : Function.Surjective albertModelMap :=
  Challenge.Bridge.albertModel.surjective

/-- The Jordan product of the statement file is that of cartan-cubic-planes' Challenge (same text). -/
theorem jordanMul_eq_challenge (x y : Hermitian3) :
    jordanMul x y = Challenge.jordanMul x y := by
  unfold jordanMul Challenge.jordanMul hermitianMatrix Challenge.hermitianMatrix octMatrixMul
    Challenge.octMatrixMul octMul Challenge.octMul octConj Challenge.octConj octScalar
    Challenge.octScalar
  rfl

/-- The Jordan trace of the statement file is that of cartan-cubic-planes' Challenge (same text). -/
theorem jordanTrace_eq_challenge (x : Hermitian3) :
    jordanTrace x = Challenge.jordanTrace x := rfl

/-- `albertModelMap` is `Challenge.Bridge.albertModel` on underlying coordinates. -/
theorem albertModelMap_val (a : NativeTraceless) :
    (albertModelMap a : Hermitian3) = (Challenge.Bridge.albertModel a).val := rfl

/-- The inner product of the native Albert model is the Jordan trace pairing. -/
theorem albertModelMap_tracePairing (a b : NativeTraceless) :
    jordanTrace (jordanMul (albertModelMap a : Hermitian3) (albertModelMap b)) = ⟪a, b⟫ := by
  rw [albertModelMap_val, albertModelMap_val, jordanMul_eq_challenge, jordanTrace_eq_challenge,
    Challenge.Bridge.albertModel_tracePairing]

/-- The native Cartan cubic is `√6 · tr ((X ∘ X) ∘ X)`. -/
theorem albertModelMap_traceCube (a : NativeTraceless) :
    Real.sqrt 6 * jordanTrace (jordanMul (jordanMul (albertModelMap a : Hermitian3)
      (albertModelMap a)) (albertModelMap a)) = Peirce.nativeCartanCubic.apply a a a := by
  rw [Peirce.nativeCartanCubic_apply, albertModelMap_val, jordanMul_eq_challenge,
    jordanMul_eq_challenge, jordanTrace_eq_challenge, Challenge.Bridge.albertModel_traceCube]

/-! ### The four comparisons -/

section Forms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Real case: a cubic is `√6 · tr X³` in a trace-isometric coordinate system of real traceless
symmetric matrices exactly when it is a pullback of the real Cartan cubic along a linear isometry
equivalence. -/
theorem realForm_iff (κ : SymmetricCubic V) :
    (∃ I : V ≃ₗ[ℝ] RealModel,
      (∀ x y, ⟪x, y⟫ = Matrix.trace ((I x).val.val * (I y).val.val)) ∧
      ∀ x, κ.apply x x x = Real.sqrt 6 * Matrix.trace ((I x).val.val ^ 3)) ↔
      ∃ J : V ≃ₗᵢ[ℝ] Peirce.RealTracelessSymmetric3,
        κ = Peirce.realCartanCubic.pullback J.toLinearMap :=
  cartanForm_iff_pullback (M := RealModel) realModelMap realModelMap_surjective
    (fun a b : RealModel => Matrix.trace (a.val.val * b.val.val))
    (fun a : RealModel => Real.sqrt 6 * Matrix.trace (a.val.val ^ 3)) Peirce.realCartanCubic
    (fun a b => (Peirce.realTraceMatrix_inner a b).symm)
    (fun a => (Peirce.realCartanCubic_diagonal a).symm) κ

/-- Complex case of `realForm_iff`, with `ComplexCartanForm` of the statement file. -/
theorem complexForm_iff (κ : SymmetricCubic V) :
    ComplexCartanForm (fun x => κ.apply x x x) (Real.sqrt 6) ↔
      ∃ J : V ≃ₗᵢ[ℝ] ThirteenPlanes.TracelessHermitian3,
        κ = Peirce.complexCartanCubic.pullback J.toLinearMap := by
  unfold ComplexCartanForm
  beta_reduce
  have hP : ∀ a b : ThirteenPlanes.TracelessHermitian3,
      (fun a b : TracelessComplexHermitian3 =>
        (Matrix.trace (complexMatrix a * complexMatrix b)).re)
        (complexModelMap a) (complexModelMap b) =
          @inner ℝ ThirteenPlanes.TracelessHermitian3 InnerProductSpace.toInner a b :=
    complexModelMap_tracePairing
  have hc : ∀ a : ThirteenPlanes.TracelessHermitian3,
      (fun a : TracelessComplexHermitian3 =>
        Real.sqrt 6 * (Matrix.trace (complexMatrix a ^ 3)).re) (complexModelMap a) =
        Peirce.complexCartanCubic.apply a a a :=
    complexModelMap_traceCube
  exact cartanForm_iff_pullback complexModelMap complexModelMap_surjective
    (fun a b : TracelessComplexHermitian3 => (Matrix.trace (complexMatrix a * complexMatrix b)).re)
    (fun a : TracelessComplexHermitian3 => Real.sqrt 6 * (Matrix.trace (complexMatrix a ^ 3)).re)
    Peirce.complexCartanCubic hP hc κ

/-- Quaternionic case of `realForm_iff`. -/
theorem quatForm_iff (κ : SymmetricCubic V) :
    (∃ I : V ≃ₗ[ℝ] QuatModel,
      (∀ x y, ⟪x, y⟫ = (Matrix.trace ((I x).val.val * (I y).val.val)).re) ∧
      ∀ x, κ.apply x x x = Real.sqrt 6 * (Matrix.trace ((I x).val.val ^ 3)).re) ↔
      ∃ J : V ≃ₗᵢ[ℝ] QuaternionicMUB.TracelessHilbert,
        κ = Peirce.quaternionCartanCubic.pullback J.toLinearMap :=
  cartanForm_iff_pullback (M := QuatModel) quatModelMap quatModelMap_surjective
    (fun a b : QuatModel => (Matrix.trace (a.val.val * b.val.val)).re)
    (fun a : QuatModel => Real.sqrt 6 * (Matrix.trace (a.val.val ^ 3)).re)
    Peirce.quaternionCartanCubic
    (fun a b => by
      rw [quatModelMap_val, quatModelMap_val, QuaternionicMUB.tracelessHilbert_inner,
        QuaternionicMUB.traceForm_eq_rtrace_mul, rtrace_eq_re_trace]
      rfl)
    (fun a => by
      rw [Peirce.quaternionCartanCubic_diagonal, rtrace_eq_re_trace]
      rfl) κ

/-- Octonionic case of `realForm_iff`, with `AlbertCartanForm` of the statement file. -/
theorem albertForm_iff (κ : SymmetricCubic V) :
    AlbertCartanForm (fun x => κ.apply x x x) (Real.sqrt 6) ↔
      ∃ J : V ≃ₗᵢ[ℝ] NativeTraceless, κ = Peirce.nativeCartanCubic.pullback J.toLinearMap :=
  cartanForm_iff_pullback (M := Challenge.CartanRigidity.TracelessHermitian3) albertModelMap
    albertModelMap_surjective
    (fun a b : Challenge.CartanRigidity.TracelessHermitian3 =>
      jordanTrace (jordanMul (a : Hermitian3) b))
    (fun a : Challenge.CartanRigidity.TracelessHermitian3 =>
      Real.sqrt 6 * jordanTrace (jordanMul (jordanMul (a : Hermitian3) a) a))
    Peirce.nativeCartanCubic albertModelMap_tracePairing albertModelMap_traceCube κ

end Forms

/-! ### Orbit and cone -/

variable {n : ℕ}

/-- The dimension of a space isometric to a model space. -/
theorem eq_finrank_of_isometry {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (J : E n ≃ₗᵢ[ℝ] X) : n = Module.finrank ℝ X := by
  rw [← J.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Orbit membership of an array through any cubic with the same cubic form. -/
theorem mem_orbit_iff_of_cubic {T : Tensor n} (hT : Sym T) (κ : SymmetricCubic (E n))
    (hc : ∀ x, cubic T x = κ.apply x x x) :
    T ∈ Challenge.CartanRigidity.orbit n ↔ κ ∈ CubicRigidity.orbit (E n) := by
  have hcf : cubic T = fun x => κ.apply x x x := funext hc
  change Sym T ∧ _ ↔ _
  rw [hcf]
  beta_reduce
  rw [realForm_iff, quatForm_iff, complexForm_iff, albertForm_iff]
  change _ ↔ _ ∨ _ ∨ _ ∨ _
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (⟨J, hJ⟩ | ⟨J, hJ⟩ | ⟨J, hJ⟩ | ⟨J, hJ⟩)
    · exact ⟨hT, Or.inl ⟨(eq_finrank_of_isometry (X := Peirce.RealTracelessSymmetric3) J).trans
          CubicRigidity.finrank_realModel, J, hJ⟩⟩
    · exact ⟨hT, Or.inr (Or.inl
        ⟨(eq_finrank_of_isometry (X := ThirteenPlanes.TracelessHermitian3) J).trans
          CubicRigidity.finrank_complexModel, J, hJ⟩)⟩
    · exact ⟨hT, Or.inr (Or.inr (Or.inl
        ⟨(eq_finrank_of_isometry (X := QuaternionicMUB.TracelessHilbert) J).trans
          CubicRigidity.finrank_quaternionModel, J, hJ⟩))⟩
    · exact ⟨hT, Or.inr (Or.inr (Or.inr
        ⟨(eq_finrank_of_isometry (X := NativeTraceless) J).trans
          CubicRigidity.finrank_nativeModel, J, hJ⟩))⟩

/-- Definition 2.2, orbit. For a symmetric array `T`, membership in the coordinate Cartan
orbit of the statement file is membership of the cubic with coefficients `T` in the orbit of the
proofs (pullbacks of the four model cubics of cartan-cubic-planes). -/
theorem orbit_iff {T : Tensor n} (hT : Sym T) :
    T ∈ Challenge.CartanRigidity.orbit n ↔ toCubic n ⟨T, hT⟩ ∈ CubicRigidity.orbit (E n) :=
  mem_orbit_iff_of_cubic hT _ (cubic_eq_apply hT)

/-- `orbit_iff` for the coefficient array of a cubic. -/
theorem embed_mem_orbit_iff (κ : SymmetricCubic (E n)) :
    embed n κ ∈ Challenge.CartanRigidity.orbit n ↔ κ ∈ CubicRigidity.orbit (E n) := by
  rw [orbit_iff (sym_embed κ), toCubic_embed]

/-- The coordinate orbit is the image of the orbit of the proofs under `embed`. -/
theorem orbit_eq_image :
    Challenge.CartanRigidity.orbit n = embed n '' CubicRigidity.orbit (E n) := by
  ext T
  constructor
  · intro h
    exact ⟨toCubic n ⟨T, h.1⟩, (orbit_iff h.1).1 h, embed_toCubic h.1⟩
  · rintro ⟨κ, hκ, rfl⟩
    exact (embed_mem_orbit_iff κ).2 hκ

/-- The coordinate cone is the image of the cone of the proofs under `embed`. -/
theorem cone_eq_image :
    Challenge.CartanRigidity.cone n = embed n '' CubicRigidity.cone (E n) := by
  ext T
  constructor
  · rintro (rfl | ⟨c, C, hC, rfl⟩)
    · exact ⟨0, CubicRigidity.zero_mem_cone, map_zero _⟩
    · rw [orbit_eq_image] at hC
      obtain ⟨κ, hκ, rfl⟩ := hC
      exact ⟨c • κ, CubicRigidity.smul_mem_cone_of_mem_orbit c hκ, embed_smul c κ⟩
  · rintro ⟨μ, (rfl | ⟨c, C, hC, rfl⟩), rfl⟩
    · exact Or.inl (map_zero _)
    · exact Or.inr ⟨c, embed n C, (embed_mem_orbit_iff C).2 hC, embed_smul c C⟩

/-- Definition 2.2, cone. For a symmetric array `T`, membership in the coordinate Cartan
cone is membership of the cubic with coefficients `T` in the cone of the proofs. -/
theorem cone_iff {T : Tensor n} (hT : Sym T) :
    T ∈ Challenge.CartanRigidity.cone n ↔ toCubic n ⟨T, hT⟩ ∈ CubicRigidity.cone (E n) := by
  rw [cone_eq_image]
  constructor
  · rintro ⟨μ, hμ, hμT⟩
    have : μ = toCubic n ⟨T, hT⟩ := embed_injective (by rw [embed_toCubic, hμT])
    rwa [← this]
  · intro h
    exact ⟨_, h, embed_toCubic hT⟩

/-- `cone_iff` for the coefficient array of a cubic. -/
theorem embed_mem_cone_iff (κ : SymmetricCubic (E n)) :
    embed n κ ∈ Challenge.CartanRigidity.cone n ↔ κ ∈ CubicRigidity.cone (E n) := by
  rw [cone_iff (sym_embed κ), toCubic_embed]

/-- The two predicates `allowed` (of the statement file and of the library) agree. -/
theorem allowed_iff : Challenge.CartanRigidity.allowed n ↔ CubicRigidity.allowed n := Iff.rfl

/-- The coordinate orbit is nonempty exactly in the Cartan dimensions `5, 8, 14, 26`. -/
theorem orbit_nonempty_iff_allowed :
    (Challenge.CartanRigidity.orbit n).Nonempty ↔ Challenge.CartanRigidity.allowed n := by
  rw [orbit_eq_image, Set.image_nonempty, CubicRigidity.orbit_nonempty_iff,
    finrank_euclideanSpace_fin, allowed_iff]

/-- The distance of a symmetric array to the coordinate cone equals the distance of its cubic to
the cone of the proofs. -/
theorem infDist_cone {T : Tensor n} (hT : Sym T) :
    infDist T (Challenge.CartanRigidity.cone n) =
      infDist (toCubic n ⟨T, hT⟩) (CubicRigidity.cone (E n)) := by
  rw [cone_eq_image, ← infDist_embed_image, embed_toCubic hT]

/-- The distance of a symmetric array to the coordinate orbit equals the distance of its cubic to
the orbit of the proofs. -/
theorem infDist_orbit {T : Tensor n} (hT : Sym T) :
    infDist T (Challenge.CartanRigidity.orbit n) =
      infDist (toCubic n ⟨T, hT⟩) (CubicRigidity.orbit (E n)) := by
  rw [orbit_eq_image, ← infDist_embed_image, embed_toCubic hT]

/-- The distance of the coefficient array of a cubic to the coordinate orbit equals the distance
of the cubic to the orbit of the proofs. -/
theorem infDist_embed_orbit (κ : SymmetricCubic (E n)) :
    infDist (embed n κ) (Challenge.CartanRigidity.orbit n) =
      infDist κ (CubicRigidity.orbit (E n)) := by
  rw [orbit_eq_image, infDist_embed_image]

/-- The distance of the coefficient array of a cubic to the coordinate cone equals the distance
of the cubic to the cone of the proofs. -/
theorem infDist_embed_cone (κ : SymmetricCubic (E n)) :
    infDist (embed n κ) (Challenge.CartanRigidity.cone n) =
      infDist κ (CubicRigidity.cone (E n)) := by
  rw [cone_eq_image, infDist_embed_image]

end CubicRigidity.Bridge
