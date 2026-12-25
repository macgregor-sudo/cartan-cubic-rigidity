module

public import ThirteenPlanes.OrthogonalIsotope

/-!
# Hurwitz's theorem for length-multiplying bilinear maps

This file states Hurwitz's theorem in the three forms used by the package, all obtained from
existing formalizations rather than reproved.

* `CubicRigidity.hurwitz_unital`: the form printed as Theorem 2.5. A bilinear product
  `μ` with a two-sided unit on a nonzero finite-dimensional real inner product space `E`, with
  `‖μ x y‖ = ‖x‖ ‖y‖`, is isomorphic as an algebra to `ℝ`, `ℂ`, `ℍ` or `𝕆` by an isomorphism that
  is also a linear isometry. The octonions are the Cayley–Dickson model
  `AlbertSequential.Octonion = ℍ × ℍ` with product `AlbertSequential.octonionMul` and its
  Euclidean structure from `ThirteenPlanes.MarkedPlane.NativeOctonionEuclidean`.
* `CubicRigidity.hurwitz_isotopy`: the non-unital form. A bilinear map `ν : X → Y → Z` between
  three real inner product spaces of the same positive finite dimension `d` with
  `‖ν x y‖ = ‖x‖ ‖y‖` forces `d ∈ {1, 2, 4, 8}`, and `ν` is the product of the corresponding
  algebra up to three linear isometries (an isotopy). `CubicRigidity.hurwitz_isotopy_euclidean`
  is the special case `X = Y = Z = ℝ^d`.
* `CubicRigidity.hurwitz_dim`: the dimension statement alone.

## References

* A. Hurwitz, *Über die Composition der quadratischen Formen von beliebig vielen Variabeln*,
  Nachr. Ges. Wiss. Göttingen (1898), 309–316.
* J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. 39 (2002), §1.1, Theorem 1.

Earlier AI-generated work of the author: albert-sequential-measurements supplies
`CompositionAlgebra.hurwitz_classification`, adapted there from B. Ehrlich's formalization.
The three-space form is `ThirteenPlanes.MarkedPlane.orthogonalProduct_isotopicToHurwitz`
from cartan-cubic-planes.
-/

@[expose] public section

namespace CubicRigidity

open scoped Quaternion ThirteenPlanes.MarkedPlane.NativeOctonionEuclidean
open ThirteenPlanes.MarkedPlane

/-! ### The unital form -/

section Unital

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A unital length-multiplying product on `E`, packaged as a unitization of itself (both input
identifications are the identity). -/
noncomputable def selfUnitization (μ : E →ₗ[ℝ] E →ₗ[ℝ] E) (e : E)
    (he_left : ∀ x, μ e x = x) (he_right : ∀ x, μ x e = x)
    (hμ : ∀ x y, ‖μ x y‖ = ‖x‖ * ‖y‖) : OrthogonalProductUnitization μ where
  left := LinearIsometryEquiv.refl ℝ E
  right := LinearIsometryEquiv.refl ℝ E
  unit := e
  product := μ
  one_mul := he_left
  mul_one := he_right
  norm_mul := hμ
  product_apply _ _ := rfl

omit [FiniteDimensional ℝ E] in
/-- If a linear equivalence `f` carries `μ` to a product `mul` on `K`, the image of a left unit of
`μ` is a left unit of `mul`; when `1` is a right unit of `mul`, the image is therefore `1`. -/
theorem map_unit_eq_of_mul {K : Type*} [AddCommGroup K] [Module ℝ K] (mul : K → K → K) (one : K)
    (hone : ∀ k, mul k one = k) (μ : E →ₗ[ℝ] E →ₗ[ℝ] E) (e : E) (he_left : ∀ x, μ e x = x)
    (f : E ≃ₗ[ℝ] K) (hf : ∀ x y, f (μ x y) = mul (f x) (f y)) : f e = one := by
  have h := hf e (f.symm one)
  rw [he_left, LinearEquiv.apply_symm_apply] at h
  -- `h : one = mul (f e) one`
  rw [hone] at h
  exact h.symm

private theorem nf_real (x : ℝ) : CompositionAlgebra.nf x = ‖x‖ ^ 2 := by
  rw [Real.nf_eq, Real.norm_eq_abs, sq_abs, pow_two]

private theorem nf_complex (z : ℂ) : CompositionAlgebra.nf z = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.nf_eq]

private theorem nf_quaternion (q : ℍ[ℝ]) : CompositionAlgebra.nf q = ‖q‖ ^ 2 := by
  change Quaternion.ipBilin q q = _
  rw [Quaternion.ipBilin_self, Quaternion.normSq_eq_norm_mul_self, pow_two]

/-- A linear equivalence whose squared norms agree is a linear isometry equivalence. -/
private def isometryOfNormSq {K : Type*} [NormedAddCommGroup K] [Module ℝ K]
    (f : E ≃ₗ[ℝ] K) (hnorm : ∀ p, ‖f p‖ ^ 2 = ‖p‖ ^ 2) : E ≃ₗᵢ[ℝ] K :=
  ⟨f, fun p => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm p)⟩

/-- **Hurwitz's theorem, unital form** (Theorem 2.5; Hurwitz 1898, pp. 309, 312–314;
Baez 2002, Theorem 1). Let `μ` be a bilinear product on a finite-dimensional real inner product
space `E` of dimension at least one, with a two-sided unit `e` and `‖μ x y‖ = ‖x‖ ‖y‖` for all
`x, y`. Then `(E, μ)` is isomorphic as an algebra to `ℝ`, `ℂ`, `ℍ` or `𝕆`, by a linear isometry
that sends `e` to `1` and `μ` to the product. The octonions are the Cayley–Dickson pairs of
quaternions `AlbertSequential.Octonion` with product `AlbertSequential.octonionMul`, unit
`AlbertSequential.octonionScalar 1` and the Euclidean norm of the eight coordinates. -/
theorem hurwitz_unital (μ : E →ₗ[ℝ] E →ₗ[ℝ] E) (e : E)
    (he_left : ∀ x, μ e x = x) (he_right : ∀ x, μ x e = x)
    (hμ : ∀ x y, ‖μ x y‖ = ‖x‖ * ‖y‖) (hE : 0 < Module.finrank ℝ E) :
    (∃ f : E ≃ₗᵢ[ℝ] ℝ, f e = 1 ∧ ∀ x y, f (μ x y) = f x * f y) ∨
    (∃ f : E ≃ₗᵢ[ℝ] ℂ, f e = 1 ∧ ∀ x y, f (μ x y) = f x * f y) ∨
    (∃ f : E ≃ₗᵢ[ℝ] ℍ[ℝ], f e = 1 ∧ ∀ x y, f (μ x y) = f x * f y) ∨
    (∃ f : E ≃ₗᵢ[ℝ] AlbertSequential.Octonion, f e = AlbertSequential.octonionScalar 1 ∧
      ∀ x y, f (μ x y) = AlbertSequential.octonionMul (f x) (f y)) := by
  -- Give `E` the composition-algebra structure of `μ` and apply the classification.
  let U := selfUnitization μ e he_left he_right hμ
  let := U.toNonAssocRing
  let := U.toIsScalarTower
  let := U.toSMulCommClass
  let := U.toCompositionAlgebra
  let : Nontrivial E := Module.nontrivial_of_finrank_pos hE
  -- In this structure the ring product is `μ` and the norm form is `‖·‖²`.
  have hmul : ∀ x y : E, x * y = μ x y := fun _ _ => rfl
  have hnf : ∀ p : E, CompositionAlgebra.nf p = ‖p‖ ^ 2 := U.compositionNorm_eq
  rcases CompositionAlgebra.hurwitz_classification (C := E) with
    ⟨f, hf⟩ | ⟨f, hf⟩ | ⟨f, hf⟩ | ⟨f, hf⟩
  · refine Or.inl ⟨isometryOfNormSq f fun p => ?_, ?_⟩
    · rw [← nf_real, hf.map_nf, hnf]
    · have hm : ∀ x y, f (μ x y) = f x * f y := fun x y => by rw [← hmul, hf.map_mul]
      exact ⟨map_unit_eq_of_mul (· * ·) 1 mul_one μ e he_left f hm, hm⟩
  · refine Or.inr (Or.inl ⟨isometryOfNormSq f fun p => ?_, ?_⟩)
    · rw [← nf_complex, hf.map_nf, hnf]
    · have hm : ∀ x y, f (μ x y) = f x * f y := fun x y => by rw [← hmul, hf.map_mul]
      exact ⟨map_unit_eq_of_mul (· * ·) 1 mul_one μ e he_left f hm, hm⟩
  · refine Or.inr (Or.inr (Or.inl ⟨isometryOfNormSq f fun p => ?_, ?_⟩))
    · rw [← nf_quaternion, hf.map_nf, hnf]
    · have hm : ∀ x y, f (μ x y) = f x * f y := fun x y => by rw [← hmul, hf.map_mul]
      exact ⟨map_unit_eq_of_mul (· * ·) 1 mul_one μ e he_left f hm, hm⟩
  · -- Transport from the Fano-table octonions to the Cayley–Dickson model.
    let g : E ≃ₗ[ℝ] AlbertSequential.Octonion := f.trans hurwitzOctonionToNative
    have hg : ∀ x y, g (μ x y) = AlbertSequential.octonionMul (g x) (g y) := fun x y => by
      change hurwitzOctonionToNative (f (μ x y)) = _
      rw [← hmul, hf.map_mul, hurwitzOctonionToNative_mul]
      rfl
    have hone : ∀ k : AlbertSequential.Octonion,
        AlbertSequential.octonionMul k (AlbertSequential.octonionScalar 1) = k := by
      intro k
      have h1 : (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) = 1 := rfl
      simp [AlbertSequential.octonionMul, AlbertSequential.octonionScalar, h1]
      rfl
    refine Or.inr (Or.inr (Or.inr ⟨isometryOfNormSq g fun p => ?_, ?_⟩))
    · change ‖hurwitzOctonionToNative (f p)‖ ^ 2 = _
      rw [hurwitzOctonionToNative_norm_sq, hf.map_nf, hnf]
    · exact ⟨map_unit_eq_of_mul _ _ hone μ e he_left g hg, hg⟩

end Unital

/-! ### The non-unital (isotopy) form -/

section Isotopy

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **Hurwitz's theorem, isotopy form** (Hurwitz 1898; Baez 2002, Theorem 1, after giving the
output a unit). Let `X, Y, Z` be real inner product spaces of the same finite dimension `d ≥ 1`
and `ν : X → Y → Z` bilinear with `‖ν x y‖ = ‖x‖ ‖y‖`. Then `d ∈ {1, 2, 4, 8}`, and there are
linear isometries of `X`, `Y`, `Z` onto `ℝ`, `ℂ`, `ℍ` or the octonions `AlbertSequential.Octonion`
(according to `d`) carrying `ν` to the product of that algebra. -/
theorem hurwitz_isotopy (ν : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (hν : ∀ x y, ‖ν x y‖ = ‖x‖ * ‖y‖)
    {d : ℕ} (hd : 0 < d) (hX : Module.finrank ℝ X = d) (hY : Module.finrank ℝ Y = d)
    (hZ : Module.finrank ℝ Z = d) :
    (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧
      ((d = 1 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℝ => a * b))) ∨
       (d = 2 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℂ => a * b))) ∨
       (d = 4 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℍ[ℝ] => a * b))) ∨
       (d = 8 ∧ Nonempty (HurwitzIsotopy ν AlbertSequential.octonionMul))) :=
  orthogonalProduct_isotopicToHurwitz ν hν hd hX hY hZ

/-- **Hurwitz's dimension restriction** (Hurwitz 1898). If three real inner product spaces of the
same finite dimension `d ≥ 1` carry a bilinear map `ν` with `‖ν x y‖ = ‖x‖ ‖y‖`, then `d` is
`1`, `2`, `4` or `8`. -/
theorem hurwitz_dim (ν : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (hν : ∀ x y, ‖ν x y‖ = ‖x‖ * ‖y‖)
    {d : ℕ} (hd : 0 < d) (hX : Module.finrank ℝ X = d) (hY : Module.finrank ℝ Y = d)
    (hZ : Module.finrank ℝ Z = d) :
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 :=
  (hurwitz_isotopy ν hν hd hX hY hZ).1

end Isotopy

/-- **Hurwitz's theorem on `ℝ^d`** (Hurwitz 1898). A bilinear map
`ν : ℝ^d × ℝ^d → ℝ^d`, `d ≥ 1`, with `‖ν x y‖ = ‖x‖ ‖y‖` forces `d ∈ {1, 2, 4, 8}`, and `ν` is the
product of `ℝ`, `ℂ`, `ℍ` or the octonions up to three linear isometries. -/
theorem hurwitz_isotopy_euclidean {d : ℕ} (hd : 0 < d)
    (ν : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hν : ∀ x y, ‖ν x y‖ = ‖x‖ * ‖y‖) :
    (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧
      ((d = 1 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℝ => a * b))) ∨
       (d = 2 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℂ => a * b))) ∨
       (d = 4 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℍ[ℝ] => a * b))) ∨
       (d = 8 ∧ Nonempty (HurwitzIsotopy ν AlbertSequential.octonionMul))) :=
  hurwitz_isotopy ν hν hd (finrank_euclideanSpace_fin) (finrank_euclideanSpace_fin)
    (finrank_euclideanSpace_fin)

/-- **Hurwitz's dimension restriction on one space** (Theorem 2.5, dimension clause). A
length-multiplying bilinear product on a real inner product space of finite dimension `d ≥ 1`
has `d ∈ {1, 2, 4, 8}`; no unit is needed. -/
theorem hurwitz_dim_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (μ : E →ₗ[ℝ] E →ₗ[ℝ] E) (hμ : ∀ x y, ‖μ x y‖ = ‖x‖ * ‖y‖)
    (hE : 0 < Module.finrank ℝ E) :
    Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 ∨ Module.finrank ℝ E = 4 ∨
      Module.finrank ℝ E = 8 :=
  hurwitz_dim μ hμ hE rfl rfl rfl

end CubicRigidity
