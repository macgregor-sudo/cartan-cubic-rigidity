module

public import CubicRigidity.Floor.Classification
public import CubicRigidity.Flow.Shape.Homogeneity
public import ThirteenPlanes.RoundIdentities

/-!
# The one-loop field at a cubic of constant vector-square length

Let `κ` be a symmetric cubic on a real inner product space of dimension `n` with
`‖κ(x,x)‖² = c‖x‖⁴` for all `x` (`IsRound κ c` in cartan-cubic-planes), trace vector `h = h(κ)`, slices
`L_x = κ(x,·)`, double contraction `M` (`⟪Mx,y⟫ = tr L_x L_y`) and cubic form `f = f_κ`.
Differentiating the identity twice gives `L_x κ(x,x) = c‖x‖²x` and
`2L_x² + L_{κ(x,x)} = c(‖x‖²I + 2xxᵀ)`; taking traces gives
`2M = c(n+2)I − L_h` and `2 tr L_x³ = c(‖x‖²⟪h,x⟫ + 2f(x)) − ⟪Mx,κ(x,x)⟫`
(identities of the Lean proof of Proposition 6.1; the printed proof does not use them).

## Main results

* `RoundFlow.cubicForm_rescaledField_of_round` (6.1): the cubic form of the one-loop
  field is `(1/2 − c(n+10)/4) f(x) − (3c/4)‖x‖²⟪h,x⟫`.
* `RoundFlow.rescaledField_eq_of_round`: the field itself is
  `(1/2 − c(n+10)/4) κ − (c/4) H_h`, where `H_v` is the cubic with form `3‖x‖²⟪v,x⟫`.
* `RoundFlow.inner_squareMap_rescaledField_of_round`: the energy derivative
  `⟪κ(x,x), F(κ)(x,x)⟫`.
* `RoundFlow.Solves.exists_pos_smul`: if the field at `κ₀ ≠ 0` is a multiple of `κ₀`, every
  forward solution from `κ₀` stays on the open ray `ℝ_{>0} κ₀`.

## Source credit

Earlier AI-generated work of the author: [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes),
Apache-2.0, commit `1757cc7c89275ab7add4f8bbde4ca7171422bbc4`.
The proof of `six_mul_apply` matches `ThirteenPlanes.Peirce.diagonal_polarization`
(`src/ThirteenPlanes/Peirce/SlotTransport.lean`, lines 112–123), with a public name and an explicit
omission of the finite-dimensional assumption. The calculation also appears as `diagonal_polarize`
in `src/ThirteenPlanes/Peirce/CartanTrilinear.lean`, lines 49–61.

Thanks to the author and contributors of that formalization.
“If I have seen further it is by standing on the sholders of Giants.” — Isaac Newton, letter to
Robert Hooke, 1676.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements

namespace RoundFlow

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Polarization of a symmetric trilinear form from its diagonal (any universe). -/
theorem six_mul_apply (h : SymmetricCubic V) (x y z : V) :
    6 * h.apply x y z =
      h.apply (x + y + z) (x + y + z) (x + y + z) -
      h.apply (x + y) (x + y) (x + y) - h.apply (x + z) (x + z) (x + z) -
      h.apply (y + z) (y + z) (y + z) + h.apply x x x + h.apply y y y + h.apply z z z := by
  have h₁₃₂ := h.apply_swap₂₃ x z y
  have h₂₁₃ := h.apply_swap₁₂ y x z
  have h₂₃₁ := (h.apply_swap₂₃ y z x).trans h₂₁₃
  have h₃₁₂ := (h.apply_swap₁₂ z x y).trans h₁₃₂
  have h₃₂₁ := (h.apply_swap₁₂ z y x).trans h₂₃₁
  simp only [apply_add₁, apply_add₂, apply_add₃, h₁₃₂, h₂₁₃, h₂₃₁, h₃₁₂, h₃₂₁]
  ring

omit [FiniteDimensional ℝ V] in
/-- A symmetric cubic is determined by its cubic form (polarization). -/
theorem cubic_ext {C D : SymmetricCubic V} (h : ∀ x, cubicForm C x = cubicForm D x) :
    C = D := by
  apply SymmetricCubic.ext
  intro x y z
  have hC := six_mul_apply C x y z
  have hD := six_mul_apply D x y z
  simp only [cubicForm] at h
  rw [h, h, h, h, h, h, h] at hC
  linarith

omit [FiniteDimensional ℝ V] in
/-- The cubic form is additive in the cubic. -/
theorem cubicForm_add (C D : SymmetricCubic V) (x : V) :
    cubicForm (C + D) x = cubicForm C x + cubicForm D x := by
  simp [cubicForm]

/-- The cubic form of a difference. -/
theorem cubicForm_sub (C D : SymmetricCubic V) (x : V) :
    cubicForm (C - D) x = cubicForm C x - cubicForm D x := by
  rw [cubicForm, cubicForm, cubicForm, SymmetricCubic.apply, map_sub, LinearMap.sub_apply,
    LinearMap.sub_apply, inner_sub_left]
  rfl

omit [FiniteDimensional ℝ V] in
/-- The cubic form is homogeneous in the cubic. -/
theorem cubicForm_smul (t : ℝ) (C : SymmetricCubic V) (x : V) :
    cubicForm (t • C) x = t * cubicForm C x := by
  simp [cubicForm]

/-- The vector square of a difference. -/
theorem squareMap_sub (C D : SymmetricCubic V) (x : V) :
    (C - D).squareMap x = C.squareMap x - D.squareMap x := by
  rw [SymmetricCubic.squareMap, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
  rfl

/-- The product `H_v(x,y) = ⟪v,x⟫y + ⟪v,y⟫x + ⟪x,y⟫v`. -/
def traceProduct (v : V) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun x y => ⟪v, x⟫ • y + ⟪v, y⟫ • x + ⟪x, y⟫ • v)
    (by intros; simp only [inner_add_left, inner_add_right]; module)
    (by intros; simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; module)
    (by intros; simp only [inner_add_right]; module)
    (by intros; simp only [inner_smul_right]; module)

/-- The symmetric cubic `H_v` with cubic form `3‖x‖²⟪v,x⟫`; it is `3 h*(v)` for the adjoint
`h*` of the trace (`(h*v)_{ijk} = (v_iδ_{jk} + v_jδ_{ik} + v_kδ_{ij})/3`). -/
def traceCubic (v : V) : SymmetricCubic V :=
  ofProduct (traceProduct v)
    (fun x y => by
      simp only [traceProduct, LinearMap.mk₂_apply, real_inner_comm x y]; module)
    (fun x y z => by
      simp only [traceProduct, LinearMap.mk₂_apply, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, real_inner_comm y z]
      ring)

omit [FiniteDimensional ℝ V] in
/-- `H_v(x,y,z) = ⟪v,x⟫⟪y,z⟫ + ⟪v,y⟫⟪x,z⟫ + ⟪x,y⟫⟪v,z⟫`. -/
theorem apply_traceCubic (v x y z : V) :
    (traceCubic v).apply x y z = ⟪v, x⟫ * ⟪y, z⟫ + ⟪v, y⟫ * ⟪x, z⟫ + ⟪x, y⟫ * ⟪v, z⟫ := by
  simp only [traceCubic, SymmetricCubic.apply, L_ofProduct, traceProduct, LinearMap.mk₂_apply,
    inner_add_left, inner_smul_left, RCLike.conj_to_real]

omit [FiniteDimensional ℝ V] in
/-- `H_v(x,x) = 2⟪v,x⟫x + ‖x‖²v`. -/
theorem squareMap_traceCubic (v x : V) :
    (traceCubic v).squareMap x = (2 * ⟪v, x⟫) • x + ‖x‖ ^ 2 • v := by
  simp only [traceCubic, SymmetricCubic.squareMap, L_ofProduct, traceProduct,
    LinearMap.mk₂_apply, real_inner_self_eq_norm_sq]
  module

omit [FiniteDimensional ℝ V] in
/-- `f_{H_v}(x) = 3‖x‖²⟪v,x⟫`. -/
theorem cubicForm_traceCubic (v x : V) :
    cubicForm (traceCubic v) x = 3 * ‖x‖ ^ 2 * ⟪v, x⟫ := by
  rw [cubicForm, apply_traceCubic, real_inner_self_eq_norm_sq, real_inner_comm x v]
  ring

omit [FiniteDimensional ℝ V] in
/-- `H_0 = 0`. -/
theorem traceCubic_zero : traceCubic (0 : V) = 0 := by
  apply cubic_ext
  intro x
  rw [cubicForm_traceCubic]
  simp [cubicForm]

/-- The cubic form of an insertion: `f_{κ.insert A}(x) = 3⟪Ax, κ(x,x)⟫`. -/
theorem cubicForm_insert (κ : SymmetricCubic V) (A : V →ₗ[ℝ] V) (x : V) :
    cubicForm (κ.insert A) x = 3 * ⟪A x, κ.squareMap x⟫ := by
  have h1 : κ.apply (A x) x x = ⟪A x, κ.squareMap x⟫ := by
    rw [SymmetricCubic.apply, L_comm, κ.L_isSymmetric x (A x) x]; rfl
  have h2 : κ.apply x (A x) x = κ.apply (A x) x x := κ.apply_swap₁₂ x (A x) x
  have h3 : κ.apply x x (A x) = κ.apply (A x) x x :=
    (κ.apply_swap₂₃ x x (A x)).trans (κ.apply_swap₁₂ x (A x) x)
  rw [cubicForm, apply_insert, h2, h3, h1]
  ring

end General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The trace vector is linear: `h(tκ) = t h(κ)`. -/
theorem trVector_smul (t : ℝ) (κ : SymmetricCubic V) : (t • κ).trVector = t • κ.trVector := by
  apply ext_inner_right ℝ
  intro x
  rw [inner_trVector, inner_smul_left, inner_trVector]
  simp [map_smul]

omit [FiniteDimensional ℝ V] in
/-- Rescaling a cubic of constant vector-square length. -/
theorem isRound_smul {κ : SymmetricCubic V} {c t : ℝ} (hr : IsRound κ c) (ht : t ≠ 0) :
    IsRound (t • κ) (t ^ 2 * c) where
  positive := mul_pos (pow_pos (abs_pos.mpr ht) 2 |>.trans_eq (sq_abs t)) hr.positive
  square_norm x := by
    rw [squareMap_smul, norm_smul, mul_pow, hr.square_norm, Real.norm_eq_abs, sq_abs]
    ring

omit [FiniteDimensional ℝ V] in
/-- A nonzero cubic with `‖κ(x,x)‖² = c‖x‖⁴` for all `x` has `c > 0`. -/
theorem isRound_of_ne_zero {κ : SymmetricCubic V} (hκ : κ ≠ 0) {c : ℝ}
    (hc : ∀ x : V, ‖κ.squareMap x‖ ^ 2 = c * ‖x‖ ^ 4) : IsRound κ c := by
  refine ⟨?_, hc⟩
  by_contra hneg
  push Not at hneg
  apply hκ
  apply cubic_ext
  intro x
  have h0 : κ.squareMap x = 0 := by
    have h1 := hc x
    have h2 : c * ‖x‖ ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    have h3 : ‖κ.squareMap x‖ ^ 2 ≤ 0 := h1 ▸ h2
    have : ‖κ.squareMap x‖ = 0 := by nlinarith [norm_nonneg (κ.squareMap x)]
    exact norm_eq_zero.mp this
  rw [cubicForm_eq_inner, h0]
  simp [cubicForm]

section Round

variable {κ : SymmetricCubic V} {c : ℝ}

omit [FiniteDimensional ℝ V] in
/-- First derivative of the identity: `L_x κ(x,x) = c‖x‖² x`. -/
theorem L_squareMap_of_round (hr : IsRound κ c) (x : V) :
    κ.L x (κ.squareMap x) = (c * ‖x‖ ^ 2) • x := by
  apply ext_inner_right ℝ
  intro w
  have hp := RoundCubics.polarized hr x x x w
  have hs : ⟪κ.L x (κ.squareMap x), w⟫ = ⟪κ.L x x, κ.L x w⟫ := κ.L_isSymmetric x _ w
  rw [real_inner_comm (κ.L x w) (κ.L x x), real_inner_self_eq_norm_sq] at hp
  simp only [SymmetricCubic.squareMap] at *
  rw [hs, real_inner_smul_left, real_inner_comm (κ.L x w) (κ.L x x)]
  linarith

/-- The trace vector against a basis: `⟪h, v⟫ = Σᵢ ⟪κ(bᵢ,bᵢ), v⟫`. -/
theorem inner_trVector_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (κ : SymmetricCubic V) (v : V) : ⟪κ.trVector, v⟫ = ∑ i, ⟪κ.L (b i) (b i), v⟫ := by
  rw [inner_trVector, trace_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L_comm]
  exact (κ.L_isSymmetric (b i) (b i) v).symm

/-- `⟪Mx,y⟫ = Σ ⟪L_x bᵢ, L_y bᵢ⟫`. -/
theorem inner_doubleContraction_eq_sum_slices {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (κ : SymmetricCubic V) (x y : V) :
    ⟪κ.doubleContraction x, y⟫ = ∑ i, ⟪κ.L x (b i), κ.L y (b i)⟫ := by
  rw [inner_doubleContraction, trace_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, ← κ.L_isSymmetric x (b i), real_inner_comm]

/-- Trace of the second derivative: `2M = c(n+2)I − L_h`, as
`2⟪Mx,y⟫ = c(n+2)⟪x,y⟫ − ⟪h, κ(x,y)⟫`. -/
theorem two_inner_doubleContraction_of_round (hr : IsRound κ c) (x y : V) :
    2 * ⟪κ.doubleContraction x, y⟫ =
      c * ((finrank ℝ V : ℝ) + 2) * ⟪x, y⟫ - ⟪κ.trVector, κ.L x y⟫ := by
  let b := stdOrthonormalBasis ℝ V
  rw [inner_doubleContraction_eq_sum_slices b, inner_trVector_eq_sum b]
  have hp : ∀ i, ⟪κ.L x y, κ.L (b i) (b i)⟫ + 2 * ⟪κ.L x (b i), κ.L y (b i)⟫ =
      c * (⟪x, y⟫ + 2 * (⟪x, b i⟫ * ⟪b i, y⟫)) := by
    intro i
    have h := RoundCubics.polarized hr x y (b i) (b i)
    have hbb : ⟪b i, b i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
    rw [hbb, real_inner_comm (b i) y] at h
    linarith
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i (_ : i ∈ Finset.univ) => hp i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, b.sum_inner_mul_inner, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← finrank_eq_card_basis b.toBasis] at hsum
  simp only [real_inner_comm (κ.L x y)]
  linarith

/-- Trace of `L_x` times the second derivative:
`2 tr L_x³ = c(‖x‖²⟪h,x⟫ + 2f(x)) − ⟪Mx, κ(x,x)⟫` (an identity of the Lean proof of
Proposition 6.1; the printed proof does not use it). -/
theorem two_trace_cube_of_round (hr : IsRound κ c) (x : V) :
    2 * κ.triangleContraction.apply x x x =
      c * (‖x‖ ^ 2 * ⟪κ.trVector, x⟫ + 2 * cubicForm κ x) -
        ⟪κ.doubleContraction x, κ.squareMap x⟫ := by
  let b := stdOrthonormalBasis ℝ V
  have htri : κ.triangleContraction.apply x x x =
      ∑ i, ⟪κ.L x (b i), κ.L x (κ.L x (b i))⟫ := by
    rw [apply_triangleContraction, trace_eq_sum_inner b]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_apply_eq_comp]
    rw [← κ.L_isSymmetric x (b i), real_inner_comm]
  have hM : ⟪κ.doubleContraction x, κ.squareMap x⟫ =
      ∑ i, ⟪κ.squareMap x, κ.L (b i) (κ.L x (b i))⟫ := by
    rw [inner_doubleContraction_eq_sum_slices b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ← κ.L_isSymmetric (b i), L_comm (κ) (b i) (κ.squareMap x)]
  have htr : ⟪κ.trVector, x⟫ = ∑ i, ⟪b i, κ.L x (b i)⟫ := by
    rw [inner_trVector, trace_eq_sum_inner b]
  have hf : cubicForm κ x = ∑ i, ⟪x, b i⟫ * ⟪x, κ.L x (b i)⟫ := by
    rw [cubicForm_eq_inner, real_inner_comm, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SymmetricCubic.squareMap, real_inner_comm (κ.L x (b i)) x, κ.L_isSymmetric x (b i) x]
  have hp : ∀ i, ⟪κ.squareMap x, κ.L (b i) (κ.L x (b i))⟫ +
      2 * ⟪κ.L x (b i), κ.L x (κ.L x (b i))⟫ =
      c * (‖x‖ ^ 2 * ⟪b i, κ.L x (b i)⟫ + 2 * (⟪x, b i⟫ * ⟪x, κ.L x (b i)⟫)) := by
    intro i
    have h := RoundCubics.polarized hr x x (b i) (κ.L x (b i))
    rw [real_inner_self_eq_norm_sq, real_inner_comm (κ.L x (b i)) (κ.L x (κ.L x (b i)))] at h
    simp only [SymmetricCubic.squareMap]
    linarith
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i (_ : i ∈ Finset.univ) => hp i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [htri, hM, htr, hf]
  linarith

/-- **Equation (6.1).** For `‖κ(x,x)‖² = c‖x‖⁴`, the cubic form of the one-loop field is
`f_{F(κ)}(x) = (1/2 − c(n+10)/4) f_κ(x) − (3c/4)‖x‖²⟪h(κ),x⟫` (Proposition 6.1;
with `κ = aC`, `c = a²`, `h(κ) = a h(C)` this is the printed formula). -/
theorem cubicForm_rescaledField_of_round (hr : IsRound κ c) (x : V) :
    cubicForm (rescaledField κ) x =
      (1 / 2 - c * ((finrank ℝ V : ℝ) + 10) / 4) * cubicForm κ x -
        3 * c / 4 * ‖x‖ ^ 2 * ⟪κ.trVector, x⟫ := by
  have h2 := two_inner_doubleContraction_of_round hr x (κ.squareMap x)
  have h3 := two_trace_cube_of_round hr x
  rw [L_squareMap_of_round hr, inner_smul_right] at h2
  rw [real_inner_comm (κ.squareMap x) x, ← cubicForm_eq_inner] at h2
  simp only [rescaledField, cubicForm_sub, cubicForm_smul, cubicForm_insert]
  change _ - _ - 2 * κ.triangleContraction.apply x x x = _
  linarith

/-- The one-loop field at a cubic of constant vector-square length:
`F(κ) = (1/2 − c(n+10)/4) κ − (c/4) H_{h(κ)}`. -/
theorem rescaledField_eq_of_round (hr : IsRound κ c) :
    rescaledField κ =
      (1 / 2 - c * ((finrank ℝ V : ℝ) + 10) / 4) • κ - (c / 4) • traceCubic κ.trVector := by
  apply cubic_ext
  intro x
  rw [cubicForm_rescaledField_of_round hr, cubicForm_sub, cubicForm_smul, cubicForm_smul,
    cubicForm_traceCubic]
  ring

/-- The energy derivative at a cubic of constant vector-square length:
`⟪κ(x,x), F(κ)(x,x)⟫ = (1/2 − c(n+10)/4) c‖x‖⁴ − (c/4)(2⟪h,x⟫f(x) + ‖x‖²⟪h,κ(x,x)⟫)`. -/
theorem inner_squareMap_rescaledField_of_round (hr : IsRound κ c) (x : V) :
    ⟪κ.squareMap x, (rescaledField κ).squareMap x⟫ =
      (1 / 2 - c * ((finrank ℝ V : ℝ) + 10) / 4) * (c * ‖x‖ ^ 4) -
        c / 4 * (2 * ⟪κ.trVector, x⟫ * cubicForm κ x +
          ‖x‖ ^ 2 * ⟪κ.trVector, κ.squareMap x⟫) := by
  rw [rescaledField_eq_of_round hr, squareMap_sub, squareMap_smul, squareMap_smul,
    squareMap_traceCubic, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hr.square_norm, inner_add_right, inner_smul_right,
    inner_smul_right, cubicForm_eq_inner, real_inner_comm κ.trVector (κ.squareMap x)]

/-- At a harmonic cubic (`h = 0`) of constant vector-square length the field is radial:
`F(κ) = (1/2 − c(n+10)/4) κ`. -/
theorem rescaledField_eq_smul_of_round (hr : IsRound κ c) (h0 : κ.trVector = 0) :
    rescaledField κ = (1 / 2 - c * ((finrank ℝ V : ℝ) + 10) / 4) • κ := by
  rw [rescaledField_eq_of_round hr, h0, traceCubic_zero, smul_zero, sub_zero]

end Round

/-- The field on the line through `κ₀`: `F(tκ₀) = (t/2)κ₀ − t³(κ₀/2 − F(κ₀))`, by degree-3
homogeneity of `∇A₄`. -/
theorem rescaledField_smul (t : ℝ) (κ : SymmetricCubic V) :
    rescaledField (t • κ) = (t / 2) • κ - t ^ 3 • ((1 / 2 : ℝ) • κ - rescaledField κ) := by
  have h := gradA4_smul t κ
  simp only [gradA4] at h
  rw [smul_smul] at h
  rw [← h]
  module

/-- **Forward solutions stay on the ray.** If the one-loop field at `κ₀ ≠ 0` is a multiple of
`κ₀`, then every forward solution `u` from `κ₀` satisfies `u s = p • κ₀` with `p > 0` for every
`s ≥ 0`. (The line `ℝκ₀` is invariant by homogeneity; the coefficient is continuous, starts at
`1` and never vanishes since solutions from a nonzero point stay nonzero.) -/
theorem Solves.exists_pos_smul {κ₀ : SymmetricCubic V} (hκ₀ : κ₀ ≠ 0)
    (hF : rescaledField κ₀ ∈ ℝ ∙ κ₀) {u : ℝ → SymmetricCubic V} (hu : Solves κ₀ u) {s : ℝ}
    (hs : 0 ≤ s) : ∃ p : ℝ, 0 < p ∧ u s = p • κ₀ := by
  set W : Submodule ℝ (SymmetricCubic V) := ℝ ∙ κ₀
  have hW : ∀ y ∈ W, rescaledField y ∈ W := by
    intro y hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [rescaledField_smul]
    exact W.sub_mem (W.smul_mem _ (Submodule.mem_span_singleton_self κ₀))
      (W.smul_mem _ (W.sub_mem (W.smul_mem _ (Submodule.mem_span_singleton_self κ₀)) hF))
  have hmem : ∀ t, 0 ≤ t → u t ∈ W := fun t ht =>
    ODE.Solves.mem_submodule rescaledField_locallyLipschitz W hW
      (Submodule.mem_span_singleton_self κ₀) hu ht
  set p : ℝ → ℝ := fun t => ⟪u t, κ₀⟫ / ‖κ₀‖ ^ 2
  have hn : ‖κ₀‖ ^ 2 ≠ 0 := by positivity
  have hp : ∀ t, 0 ≤ t → u t = p t • κ₀ := by
    intro t ht
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hmem t ht)
    simp only [p, ← ha, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    rw [mul_div_assoc, div_self hn, mul_one]
  have hcont : ContinuousOn p (Icc 0 s) :=
    ((hu.continuousOn.mono fun r (hr : r ∈ Icc 0 s) => hr.1).inner continuousOn_const).div_const _
  have hne : ∀ t, 0 ≤ t → p t ≠ 0 := by
    intro t ht h0
    apply Solves.ne_zero hκ₀ hu ht
    rw [hp t ht, h0, zero_smul]
  have hp0 : p 0 = 1 := by
    simp only [p, hu.1, real_inner_self_eq_norm_sq]
    exact div_self hn
  refine ⟨p s, ?_, hp s hs⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc' hs hcont ⟨hneg, by rw [hp0]; norm_num⟩
  exact hne t ht.1 hpt

end RoundFlow

end

end CubicRigidity
