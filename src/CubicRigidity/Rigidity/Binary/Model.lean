module

public import CubicRigidity.Rigidity.Binary.Coordinates
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The binary model cubic `Re z³`

On `ℂ`, viewed as a real inner product space, the cubic `T(x,y,z) = Re(xyz)` has cubic form
`Re z³` and vector square `T(z,z) = z̄²`, so `‖T(z,z)‖ = |z|²` and `‖T‖² = 4 = N(2)`. Its orbit
under linear isometries plays the role of the Cartan orbit in dimension two (paper, Remark 5.13).

## Main definitions

* `CubicRigidity.Binary.binaryCubic`: the cubic `Re(xyz)` on `ℂ`.
* `CubicRigidity.Binary.binaryOrbit E`: its pullbacks by linear isometries `E ≃ ℂ`.
* `CubicRigidity.Binary.binaryCone E`: zero and the real multiples of the orbit.

## Main results

* `CubicRigidity.Binary.binaryOrbit_facts`: on the orbit, `‖C(x,x)‖ = ‖x‖²`, `‖C‖² = N(2)`,
  `r_C = 1` and `δ(C) = 0`.
* `CubicRigidity.Binary.exists_mem_binaryOrbit_coords`: in any orthonormal basis, every harmonic
  binary cubic with coefficients `(u, v, −u, −v)`, `u² + v² = 1`, lies in the orbit.
-/

@[expose] public section

open scoped RealInnerProductSpace ComplexConjugate
open Module

namespace CubicRigidity

namespace Binary

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-- The product `(x, y) ↦ conj(xy)` on `ℂ`, real bilinear. -/
def binaryProduct : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun x y => conj (x * y))
    (fun x x' y => by simp [add_mul])
    (fun c x y => by simp [Complex.real_smul, mul_assoc])
    (fun x y y' => by simp [mul_add])
    (fun c x y => by simp [Complex.real_smul, mul_left_comm])

/-- **The binary model cubic** `T(x,y,z) = Re(xyz)` on `ℂ` (cubic form `Re z³`). -/
def binaryCubic : SymmetricCubic ℂ :=
  ofProduct binaryProduct (fun x y => by simp [binaryProduct, mul_comm])
    (fun x y z => by
      simp only [binaryProduct, LinearMap.mk₂_apply, Complex.inner, Complex.conj_conj,
        Complex.mul_re, Complex.mul_im]
      ring)

theorem binaryCubic_apply (x y z : ℂ) : binaryCubic.apply x y z = (x * y * z).re := by
  simp [binaryCubic, binaryProduct, Complex.inner]
  ring

theorem binaryCubic_squareMap (z : ℂ) : binaryCubic.squareMap z = conj (z * z) := rfl

/-- The model has `‖T(z,z)‖ = |z|²`. -/
theorem norm_binaryCubic_squareMap (z : ℂ) : ‖binaryCubic.squareMap z‖ = ‖z‖ ^ 2 := by
  rw [binaryCubic_squareMap, Complex.norm_conj, norm_mul, sq]

/-- The model has Frobenius norm `‖T‖² = 4`. -/
theorem norm_sq_binaryCubic : ‖binaryCubic‖ ^ 2 = 4 := by
  rw [norm_sq_coords Complex.orthonormalBasisOneI]
  simp [ca, cb, cc, cd, binaryCubic_apply, Complex.coe_orthonormalBasisOneI]
  norm_num

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The binary orbit**: the pullbacks of `Re z³` by linear isometries `E ≃ ℂ`. -/
def binaryOrbit : Set (SymmetricCubic E) :=
  {C | ∃ I : E ≃ₗᵢ[ℝ] ℂ, C = binaryCubic.pullback I.toLinearMap}

/-- **The binary cone**: zero and all real multiples of points of the binary orbit. -/
def binaryCone : Set (SymmetricCubic E) :=
  {T | T = 0 ∨ ∃ (c : ℝ) (C : SymmetricCubic E), C ∈ binaryOrbit E ∧ T = c • C}

variable {E}

/-- **The binary orbit is exact**: for `C` in the orbit, `‖C(x,x)‖ = ‖x‖²`, the dimension is two,
`‖C‖² = N(2) = 4`, `r_C = 1` and `δ(C) = 0`. -/
theorem binaryOrbit_facts {C : SymmetricCubic E} (hC : C ∈ binaryOrbit E) :
    (∀ x : E, ‖C.squareMap x‖ = ‖x‖ ^ 2) ∧ finrank ℝ E = 2 ∧ ‖C‖ ^ 2 = N 2 ∧
      reference C = 1 ∧ deviation C = 0 := by
  obtain ⟨I, rfl⟩ := hC
  have hsq : ∀ x : E, ‖(binaryCubic.pullback I.toLinearMap).squareMap x‖ = ‖x‖ ^ 2 := by
    intro x
    rw [norm_squareMap_pullback, norm_binaryCubic_squareMap, LinearIsometryEquiv.norm_map]
  have h2 : finrank ℝ E = 2 := I.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex
  have hN : N 2 = 4 := by norm_num [N]
  have hnorm : ‖binaryCubic.pullback I.toLinearMap‖ ^ 2 = N 2 := by
    rw [norm_pullback, norm_sq_binaryCubic, hN]
  have href : reference (binaryCubic.pullback I.toLinearMap) = 1 := by
    rw [reference, hnorm, h2, hN]
    norm_num
  refine ⟨hsq, h2, hnorm, href, le_antisymm ?_ (deviation_nonneg _)⟩
  unfold deviation
  refine sphereSup_le (f := fun x : E =>
    |‖(binaryCubic.pullback I.toLinearMap).squareMap x‖ ^ 2 /
      reference (binaryCubic.pullback I.toLinearMap) - 1|) le_rfl ?_
  intro x hx
  rw [hsq, hx, href]
  norm_num

/-- **Harmonic unit binary cubics lie in the orbit.** In an orthonormal basis `(e₀, e₁)`, for
`u² + v² = 1` some `C` in the binary orbit has coefficients `a = u`, `b = v`, `c = −u`,
`d = −v`: pull `Re z³` back along `x ↦ ζ·(x₀ + i x₁)` with `ζ³ = u − iv`. -/
theorem exists_mem_binaryOrbit_coords (e : OrthonormalBasis (Fin 2) ℝ E) {u v : ℝ}
    (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ C ∈ binaryOrbit E, ca e C = u ∧ cb e C = v ∧ cc e C = -u ∧ cd e C = -v := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (⟨u, -v⟩ : ℂ) (n := 3) (by norm_num)
  have hnorm : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ 3 = 1 := by
      rw [← norm_pow, hζ, Complex.norm_def, Complex.normSq_mk]
      rw [show u * u + -v * -v = 1 by nlinarith, Real.sqrt_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h1
  let ω : Circle := ⟨ζ, by simpa [Submonoid.unitSphere] using hnorm⟩
  let J : E ≃ₗᵢ[ℝ] ℂ :=
    (e.repr.trans Complex.orthonormalBasisOneI.repr.symm).trans (rotation ω)
  have hJ0 : J (e 0) = ζ := by
    simp only [J, LinearIsometryEquiv.trans_apply, rotation_apply]
    simp [ω]
  have hJ1 : J (e 1) = ζ * Complex.I := by
    simp only [J, LinearIsometryEquiv.trans_apply, rotation_apply]
    simp [ω]
  refine ⟨binaryCubic.pullback J.toLinearMap, ⟨J, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [ca, cb, cc, cd, pullback_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hJ0, hJ1,
      binaryCubic_apply]
    have h3 : ζ * ζ * ζ = ⟨u, -v⟩ := by rw [← hζ]; ring
    first
      | (rw [h3])
      | (rw [show ζ * ζ * (ζ * Complex.I) = ⟨u, -v⟩ * Complex.I by rw [← h3]; ring]; simp)
      | (rw [show ζ * (ζ * Complex.I) * (ζ * Complex.I) = -⟨u, -v⟩ by
            rw [← h3]; ring_nf; rw [Complex.I_sq]; ring]; simp)
      | (rw [show ζ * Complex.I * (ζ * Complex.I) * (ζ * Complex.I) = -(⟨u, -v⟩ * Complex.I) by
            rw [← h3]; ring_nf; rw [Complex.I_pow_three]; ring]; simp)

end

end Binary

end CubicRigidity
