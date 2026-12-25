module

public import CubicRigidity.Contracts.Rigidity
public import CubicRigidity.Floor.CartanSphere
public import CubicRigidity.Tools.Banach
public import CubicRigidity.Rigidity.ExactCubic.Pencil

/-!
# The normal-form cubic of an exact pencil (Lemma 5.7)

Let `e` be a unit vector with a frame `e⊥ = U ⊕ V` and let `Q : V → End U` be a pencil of
symmetric operators. Writing `x = s e + u + v`, the cubic polynomial
`f(x) = s³ + 3s(‖u‖²/2 − ‖v‖²) + (3√3/2)⟪Q(v)u, u⟫` (paper, equation (5.9)) is the diagonal of
the symmetric cubic `normalFormCubic F Q`, built here from its polarization. When `Q` is exact
(`Q(v)² = ‖v‖² I`), `dim U = 2m` and `dim V = m + 1` with `m > 0`, the cubic is harmonic and
satisfies `‖C(x,x)‖ = ‖x‖²`, so by Cartan's classification it lies in the Cartan orbit.

## Main results

* `ExactCubic.adaptedBasis`: the orthonormal basis `e, (uᵢ), (vⱼ)` of `E` built from a frame.
* `ExactCubic.normalFormCubic` and `ExactCubic.cubicForm_normalFormCubic`: the cubic and its
  diagonal `normalFormPoly F Q`.
* `ExactCubic.eq_of_cubicForm_eq`: two cubics with the same diagonal are equal (polarization).
* `ExactCubic.normalFormCubic_traceFree`, `ExactCubic.norm_squareMap_normalFormCubic`: the
  two hypotheses of Cartan's classification.
* `ExactCubic.normalFormCubic_mem_orbit`: Lemma 5.7.

## References

* É. Cartan (1939) and V. G. Tkachev (2010, Theorem 1.1): a harmonic cubic with
  `‖C(x,x)‖ = ‖x‖²` in dimension at least three is one of Cartan's four isoparametric cubics
  (`eikonal_traceFree_classification`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

namespace ExactCubic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : SymmetricCubic E} {e : E} (F : Frame T e)

/-! ### Coordinates along a frame -/

/-- The frame vector `e` has zero component in `U`. -/
@[simp] theorem projU_e : F.U.orthogonalProjectionOnto e = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr F.e_mem_orthogonal_U

/-- The frame vector `e` has zero component in `V`. -/
@[simp] theorem projV_e : F.V.orthogonalProjectionOnto e = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr F.e_mem_orthogonal_V

/-- Vectors of `V` have zero component in `U`, since `V ⊥ U`. -/
@[simp] theorem projU_coe_V (v : F.V) : F.U.orthogonalProjectionOnto (v : E) = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (F.V_le_orthogonal_U v.2)

/-- Vectors of `U` have zero component in `V`, since `U ⊥ V`. -/
@[simp] theorem projV_coe_U (u : F.U) : F.V.orthogonalProjectionOnto (u : E) = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (F.U_le_orthogonal_V u.2)

omit [FiniteDimensional ℝ E] in
/-- `e` is orthogonal to `U`. -/
@[simp] theorem inner_e_coe_U (u : F.U) : ⟪e, (u : E)⟫ = 0 := F.inner_e_of_mem_U u.2

omit [FiniteDimensional ℝ E] in
/-- `e` is orthogonal to `V`. -/
@[simp] theorem inner_e_coe_V (v : F.V) : ⟪e, (v : E)⟫ = 0 := F.inner_e_of_mem_V v.2

/-! ### The adapted orthonormal basis -/

/-- The family `e, (uᵢ), (vⱼ)` indexed by `Unit ⊕ (ι ⊕ κ)`. -/
def adaptedFamily {ι κ : Type*} [Fintype ι] [Fintype κ] (bU : OrthonormalBasis ι ℝ F.U)
    (bV : OrthonormalBasis κ ℝ F.V) : Unit ⊕ (ι ⊕ κ) → E :=
  Sum.elim (fun _ => e) (Sum.elim (fun i => (bU i : E)) (fun k => (bV k : E)))

omit [FiniteDimensional ℝ E] in
/-- For a unit `e`, the family `e, (uᵢ), (vⱼ)` is orthonormal: `e ⊥ U`, `e ⊥ V`, `U ⊥ V`. -/
theorem orthonormal_adaptedFamily {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bU : OrthonormalBasis ι ℝ F.U) (bV : OrthonormalBasis κ ℝ F.V) (he : ‖e‖ = 1) :
    Orthonormal ℝ (adaptedFamily F bU bV) := by
  classical
  rw [orthonormal_iff_ite]
  have hU := orthonormal_iff_ite.mp bU.orthonormal
  have hV := orthonormal_iff_ite.mp bV.orthonormal
  have hUV : ∀ i k, ⟪(bU i : E), (bV k : E)⟫ = 0 := fun i k =>
    F.inner_of_mem_U_of_mem_V (bU i).2 (bV k).2
  rintro (a | a | a) (b | b | b)
  · simp [adaptedFamily, he]
  · simp [adaptedFamily]
  · simp [adaptedFamily]
  · simp [adaptedFamily, real_inner_comm e]
  · simp only [adaptedFamily, Sum.elim_inr, Sum.elim_inl, Sum.inr.injEq, Sum.inl.injEq]
    rw [← Submodule.coe_inner, hU a b]
  · simp [adaptedFamily, hUV]
  · simp [adaptedFamily, real_inner_comm e]
  · simp only [adaptedFamily, Sum.elim_inr, Sum.elim_inl]
    rw [real_inner_comm, hUV]
    simp
  · simp only [adaptedFamily, Sum.elim_inr, Sum.inr.injEq]
    rw [← Submodule.coe_inner, hV a b]

/-- **The adapted orthonormal basis** `e, (uᵢ), (vⱼ)` of `E` for a unit `e`, a frame and
orthonormal bases of `U` and `V`. -/
def adaptedBasis {ι κ : Type*} [Fintype ι] [Fintype κ] (bU : OrthonormalBasis ι ℝ F.U)
    (bV : OrthonormalBasis κ ℝ F.V) (he : ‖e‖ = 1) :
    OrthonormalBasis (Unit ⊕ (ι ⊕ κ)) ℝ E :=
  OrthonormalBasis.mk (orthonormal_adaptedFamily F bU bV he)
    ((orthonormal_adaptedFamily F bU bV he).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by
        have h := F.finrank_add_finrank_add_one (e := e) (by rintro rfl; simp at he)
        rw [Module.finrank_eq_card_basis bU.toBasis, Module.finrank_eq_card_basis bV.toBasis]
          at h
        simp only [Fintype.card_sum, Fintype.card_unit]
        omega)).ge

/-- The first vector of the adapted basis is `e`. -/
@[simp] theorem adaptedBasis_inl {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bU : OrthonormalBasis ι ℝ F.U) (bV : OrthonormalBasis κ ℝ F.V) (he : ‖e‖ = 1) (a : Unit) :
    adaptedBasis F bU bV he (Sum.inl a) = e := by
  simp [adaptedBasis, adaptedFamily]

/-- The `U` vectors of the adapted basis are the `uᵢ`. -/
@[simp] theorem adaptedBasis_inr_inl {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bU : OrthonormalBasis ι ℝ F.U) (bV : OrthonormalBasis κ ℝ F.V) (he : ‖e‖ = 1) (i : ι) :
    adaptedBasis F bU bV he (Sum.inr (Sum.inl i)) = bU i := by
  simp [adaptedBasis, adaptedFamily]

/-- The `V` vectors of the adapted basis are the `vⱼ`. -/
@[simp] theorem adaptedBasis_inr_inr {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bU : OrthonormalBasis ι ℝ F.U) (bV : OrthonormalBasis κ ℝ F.V) (he : ‖e‖ = 1) (k : κ) :
    adaptedBasis F bU bV he (Sum.inr (Sum.inr k)) = bV k := by
  simp [adaptedBasis, adaptedFamily]

/-- A sum over the adapted basis splits as the `e` term plus the sums over `U` and `V`. -/
theorem sum_adaptedBasis {ι κ : Type*} [Fintype ι] [Fintype κ] (bU : OrthonormalBasis ι ℝ F.U)
    (bV : OrthonormalBasis κ ℝ F.V) (he : ‖e‖ = 1) (g : E → ℝ) :
    ∑ a, g (adaptedBasis F bU bV he a) = g e + ∑ i, g (bU i) + ∑ k, g (bV k) := by
  simp [Fintype.sum_sum_type, add_assoc]

/-! ### The normal-form cubic -/

variable (Q : F.V →ₗ[ℝ] Module.End ℝ F.U)

/-- The polarization of `normalFormPoly F Q` (paper, equation (5.9)): with `sₓ = ⟪e,x⟫`,
`uₓ = proj_U x`, `vₓ = proj_V x`,
`sₓs_ys_z + ½Σ sₓ⟪u_y,u_z⟫ − Σ sₓ⟪v_y,v_z⟫ + (√3/2)Σ ⟪Q(vₓ)u_y, u_z⟫`, the sums running over the
three placements. -/
def normalFormValue (x y z : E) : ℝ :=
  ⟪e, x⟫ * ⟪e, y⟫ * ⟪e, z⟫ +
    1 / 2 * (⟪e, x⟫ * ⟪F.U.orthogonalProjectionOnto y, F.U.orthogonalProjectionOnto z⟫ +
      ⟪e, y⟫ * ⟪F.U.orthogonalProjectionOnto x, F.U.orthogonalProjectionOnto z⟫ +
      ⟪e, z⟫ * ⟪F.U.orthogonalProjectionOnto x, F.U.orthogonalProjectionOnto y⟫) -
    (⟪e, x⟫ * ⟪F.V.orthogonalProjectionOnto y, F.V.orthogonalProjectionOnto z⟫ +
      ⟪e, y⟫ * ⟪F.V.orthogonalProjectionOnto x, F.V.orthogonalProjectionOnto z⟫ +
      ⟪e, z⟫ * ⟪F.V.orthogonalProjectionOnto x, F.V.orthogonalProjectionOnto y⟫) +
    Real.sqrt 3 / 2 *
      (⟪Q (F.V.orthogonalProjectionOnto x) (F.U.orthogonalProjectionOnto y),
          F.U.orthogonalProjectionOnto z⟫ +
        ⟪Q (F.V.orthogonalProjectionOnto y) (F.U.orthogonalProjectionOnto x),
          F.U.orthogonalProjectionOnto z⟫ +
        ⟪Q (F.V.orthogonalProjectionOnto z) (F.U.orthogonalProjectionOnto x),
          F.U.orthogonalProjectionOnto y⟫)

/-- `normalFormValue` as a trilinear form. -/
def normalFormTrilinear : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y =>
      { toFun := normalFormValue F Q x y
        map_add' := fun z z' => by
          simp only [normalFormValue, map_add, inner_add_right, inner_add_left,
            LinearMap.add_apply]
          ring
        map_smul' := fun c z => by
          simp only [normalFormValue, map_smul, real_inner_smul_right, real_inner_smul_left,
            LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
          ring })
    (fun x x' y => by
      ext z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, normalFormValue, map_add,
        inner_add_right, inner_add_left, LinearMap.add_apply]
      ring)
    (fun c x y => by
      ext z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, normalFormValue,
        map_smul, real_inner_smul_right, real_inner_smul_left, LinearMap.smul_apply,
        smul_eq_mul]
      ring)
    (fun x y y' => by
      ext z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, normalFormValue, map_add,
        inner_add_right, inner_add_left, LinearMap.add_apply]
      ring)
    (fun c x y => by
      ext z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, normalFormValue,
        map_smul, real_inner_smul_right, real_inner_smul_left, LinearMap.smul_apply,
        smul_eq_mul]
      ring)

/-- Evaluation of `normalFormTrilinear`. -/
@[simp] theorem normalFormTrilinear_apply (x y z : E) :
    normalFormTrilinear F Q x y z = normalFormValue F Q x y z := rfl

variable {Q}

omit [FiniteDimensional ℝ E] in
/-- For a symmetric pencil, `⟪Q(v)a, b⟫ = ⟪Q(v)b, a⟫`. -/
theorem inner_pencil_swap (hQ : ∀ v, (Q v).IsSymmetric) (v : F.V) (a b : F.U) :
    ⟪Q v a, b⟫ = ⟪Q v b, a⟫ := by
  rw [hQ v a b, real_inner_comm]

/-- The polarization `normalFormValue` is symmetric in its first two arguments. -/
theorem normalFormValue_swap₁₂ (hQ : ∀ v, (Q v).IsSymmetric) (x y z : E) :
    normalFormValue F Q x y z = normalFormValue F Q y x z := by
  simp only [normalFormValue]
  rw [inner_pencil_swap F hQ (F.V.orthogonalProjectionOnto z) (F.U.orthogonalProjectionOnto y),
    real_inner_comm (F.U.orthogonalProjectionOnto x) (F.U.orthogonalProjectionOnto y),
    real_inner_comm (F.V.orthogonalProjectionOnto x) (F.V.orthogonalProjectionOnto y)]
  ring

/-- The polarization `normalFormValue` is symmetric in its last two arguments. -/
theorem normalFormValue_swap₂₃ (hQ : ∀ v, (Q v).IsSymmetric) (x y z : E) :
    normalFormValue F Q x y z = normalFormValue F Q x z y := by
  simp only [normalFormValue]
  rw [inner_pencil_swap F hQ (F.V.orthogonalProjectionOnto x) (F.U.orthogonalProjectionOnto z),
    real_inner_comm (F.U.orthogonalProjectionOnto y) (F.U.orthogonalProjectionOnto z),
    real_inner_comm (F.V.orthogonalProjectionOnto y) (F.V.orthogonalProjectionOnto z)]
  ring

/-- **The normal-form cubic** (paper, equation (5.9)), as the symmetric cubic with polarization
`normalFormValue F Q`. -/
def normalFormCubic (hQ : ∀ v, (Q v).IsSymmetric) : SymmetricCubic E :=
  ofPolarization (normalFormTrilinear F Q) (fun x y z => normalFormValue_swap₁₂ F hQ x y z)
    (fun x y z => normalFormValue_swap₂₃ F hQ x y z)

/-- The trilinear values of the normal-form cubic are `normalFormValue`. -/
@[simp] theorem apply_normalFormCubic (hQ : ∀ v, (Q v).IsSymmetric) (x y z : E) :
    (normalFormCubic F hQ).apply x y z = normalFormValue F Q x y z := by
  exact apply_ofPolarization _ _ _ x y z

/-- The diagonal of the normal-form cubic is `normalFormPoly F Q`. -/
theorem cubicForm_normalFormCubic (hQ : ∀ v, (Q v).IsSymmetric) (x : E) :
    cubicForm (normalFormCubic F hQ) x = normalFormPoly F Q x := by
  simp only [cubicForm, apply_normalFormCubic, normalFormValue, normalFormPoly,
    real_inner_self_eq_norm_sq]
  ring

omit [FiniteDimensional ℝ E] in
/-- Values of a difference of cubics. -/
theorem apply_sub_cubic (C D : SymmetricCubic E) (x y z : E) :
    (C - D).apply x y z = C.apply x y z - D.apply x y z := by
  simp only [SymmetricCubic.apply]
  rw [(SymmetricCubic.L (V := E)).map_sub C D, LinearMap.sub_apply, LinearMap.sub_apply,
    inner_sub_left]

/-- **Polarization**: two cubics with the same diagonal are equal (Banach's bound with
constant zero applied to their difference; Banach 1938, §3, Hilfssatz 2). -/
theorem eq_of_cubicForm_eq {C D : SymmetricCubic E} (h : ∀ x, cubicForm C x = cubicForm D x) :
    C = D := by
  have hdiag : ∀ u, |(C - D).apply u u u| ≤ 0 * ‖u‖ ^ 3 := fun u => by
    have := h u
    simp only [cubicForm] at this
    rw [apply_sub_cubic, this, sub_self, abs_zero, zero_mul]
  have hall : ∀ x y z, C.apply x y z = D.apply x y z := fun x y z => by
    have := abs_apply_le_of_abs_diag_le (C - D) hdiag x y z
    rw [zero_mul, zero_mul, zero_mul, abs_nonpos_iff, apply_sub_cubic, sub_eq_zero] at this
    exact this
  apply Subtype.ext
  ext x y : 2
  exact ext_inner_right ℝ fun z => hall x y z

/-! ### Harmonicity and the vector square -/

/-- `⟪w, C(x, w)⟫` for the normal-form cubic. -/
theorem inner_L_normalFormCubic (hQ : ∀ v, (Q v).IsSymmetric) (x w : E) :
    ⟪w, (normalFormCubic F hQ).L x w⟫ = normalFormValue F Q x w w := by
  rw [real_inner_comm]; exact apply_normalFormCubic F hQ x w w

/-- `⟪w, C(x, x)⟫` for the normal-form cubic. -/
theorem inner_squareMap_normalFormCubic (hQ : ∀ v, (Q v).IsSymmetric) (x w : E) :
    ⟪w, (normalFormCubic F hQ).squareMap x⟫ = normalFormValue F Q x x w := by
  rw [real_inner_comm]; exact apply_normalFormCubic F hQ x x w

/-- **The normal-form cubic is harmonic** (paper, proof of Lemma 5.7): its trace vector
vanishes since `1 + p/2 − q = 0` for `p = 2m`, `q = m + 1`, and each `Q(v)` has trace zero. -/
theorem normalFormCubic_traceFree (hQ : ExactPencil Q) (he : ‖e‖ = 1) {m : ℕ}
    (hU : finrank ℝ F.U = 2 * m) (hV : finrank ℝ F.V = m + 1) (hm : 0 < m) :
    (normalFormCubic F hQ.isSymmetric).TraceFree := by
  intro x
  set bU := stdOrthonormalBasis ℝ F.U
  set bV := stdOrthonormalBasis ℝ F.V
  set v := F.V.orthogonalProjectionOnto x
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [trace_eq_sum_inner (adaptedBasis F bU bV he)]
  simp only [inner_L_normalFormCubic]
  rw [sum_adaptedBasis F bU bV he (fun w => normalFormValue F Q x w w)]
  have htr := hQ.trace_eq_zero (by omega) v
  rw [trace_eq_sum_inner bU] at htr
  have hbU : ∀ i, ⟪bU i, bU i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, bU.orthonormal.1 i]; norm_num
  have hbV : ∀ k, ⟪bV k, bV k⟫ = 1 := fun k => by
    rw [real_inner_self_eq_norm_sq, bV.orthonormal.1 k]; norm_num
  have h0 : normalFormValue F Q x e e = ⟪e, x⟫ := by
    simp only [normalFormValue, projU_e, projV_e,
      map_zero,
      LinearMap.zero_apply, inner_zero_right, mul_zero, add_zero,
      sub_zero, hee]
    ring
  have h1 : ∀ i, normalFormValue F Q x (bU i) (bU i) =
      1 / 2 * ⟪e, x⟫ + Real.sqrt 3 / 2 * ⟪bU i, Q v (bU i)⟫ := fun i => by
    simp only [normalFormValue, projV_coe_U, inner_e_coe_U,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      LinearMap.zero_apply, inner_zero_right, mul_zero, zero_mul, add_zero,
      zero_add, sub_zero, hbU, real_inner_comm (bU i)]
    ring
  have h2 : ∀ k, normalFormValue F Q x (bV k) (bV k) = -⟪e, x⟫ := fun k => by
    simp only [normalFormValue, projU_coe_V,
      inner_e_coe_V, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      inner_zero_right, mul_zero, zero_mul, add_zero,
      hbV]
    ring
  simp only [h0, h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum, htr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, hU, hV, nsmul_eq_mul]
  push_cast
  ring

/-- **The vector square of the normal-form cubic** (paper, proof of Lemma 5.7):
`‖C(x,x)‖² = ‖x‖⁴`. In the adapted basis `C(x,x)` has components `s² + ‖u‖²/2 − ‖v‖²`,
`su + √3 Q(v)u` and `−2sv + (√3/2)γ(u)`, where `γ(u)` is the gradient of `v ↦ ⟪Q(v)u,u⟫`, of
norm `‖u‖²` by the Hurwitz–Parseval identity; the mixed terms cancel. -/
theorem norm_squareMap_normalFormCubic (hQ : ExactPencil Q) (he : ‖e‖ = 1) {m : ℕ}
    (hU : finrank ℝ F.U = 2 * m) (hV : finrank ℝ F.V = m + 1) (hm : 0 < m) (x : E) :
    ‖(normalFormCubic F hQ.isSymmetric).squareMap x‖ ^ 2 = ‖x‖ ^ 4 := by
  set bU := stdOrthonormalBasis ℝ F.U
  set bV := stdOrthonormalBasis ℝ F.V
  set b := adaptedBasis F bU bV he
  set s := ⟪e, x⟫ with hs
  set u := F.U.orthogonalProjectionOnto x with hu
  set v := F.V.orthogonalProjectionOnto x with hv
  obtain ⟨γ, hγ, hγn⟩ := hQ.exists_gradient hm hU hV u
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  -- the norm of `x` in the adapted basis
  have hcU : ∀ i, ⟪(bU i : E), x⟫ = ⟪bU i, u⟫ := fun i =>
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bU i) x).symm
  have hcV : ∀ k, ⟪(bV k : E), x⟫ = ⟪bV k, v⟫ := fun k =>
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bV k) x).symm
  have hx : ‖x‖ ^ 2 = s ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [← b.sum_sq_inner_right x, sum_adaptedBasis F bU bV he (fun w => ⟪w, x⟫ ^ 2),
      ← bU.sum_sq_inner_right u, ← bV.sum_sq_inner_right v]
    simp only [hcU, hcV]
    rfl
  -- the three components of `C(x,x)`
  have h0 : normalFormValue F Q x x e = s ^ 2 + 1 / 2 * ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
    simp only [normalFormValue, projU_e, projV_e,
      map_zero,
      LinearMap.zero_apply, inner_zero_left, inner_zero_right, mul_zero, add_zero,
      zero_add, hee, real_inner_self_eq_norm_sq]
    ring
  have h1 : ∀ i, normalFormValue F Q x x (bU i) = ⟪bU i, s • u + Real.sqrt 3 • Q v u⟫ :=
    fun i => by
      simp only [normalFormValue, projV_coe_U, inner_e_coe_U,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      LinearMap.zero_apply, inner_zero_left, inner_zero_right, mul_zero, zero_mul, add_zero,
      zero_add, sub_zero, inner_add_right, real_inner_smul_right,
        real_inner_comm (bU i)]
      ring
  have h2 : ∀ k, normalFormValue F Q x x (bV k) =
      ⟪bV k, (-2 * s) • v + (Real.sqrt 3 / 2) • γ⟫ := fun k => by
    simp only [normalFormValue, projU_coe_V,
      inner_e_coe_V, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      inner_zero_right, mul_zero, zero_mul, add_zero,
      zero_add, inner_add_right, real_inner_smul_right,
      real_inner_comm (bV k), ← hs, ← hu, ← hv, hγ (bV k)]
    ring
  rw [← b.sum_sq_inner_right, sum_adaptedBasis F bU bV he
    (fun w => ⟪w, (normalFormCubic F hQ.isSymmetric).squareMap x⟫ ^ 2)]
  simp only [inner_squareMap_normalFormCubic, h0, h1, h2, bU.sum_sq_inner_right,
    bV.sum_sq_inner_right]
  -- expand the two norms
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hγv : ⟪u, Q v u⟫ = ⟪v, γ⟫ := by rw [real_inner_comm, hγ v, real_inner_comm]
  have hn1 : ‖s • u + Real.sqrt 3 • Q v u‖ ^ 2 =
      s ^ 2 * ‖u‖ ^ 2 + 2 * s * Real.sqrt 3 * ⟪v, γ⟫ + 3 * (‖v‖ ^ 2 * ‖u‖ ^ 2) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hγv, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, h3,
      hQ.norm_apply_sq]
    ring
  have hn2 : ‖(-2 * s) • v + (Real.sqrt 3 / 2) • γ‖ ^ 2 =
      4 * s ^ 2 * ‖v‖ ^ 2 - 2 * s * Real.sqrt 3 * ⟪v, γ⟫ + 3 / 4 * ‖u‖ ^ 4 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, div_pow, h3, hγn]
    ring
  rw [hn1, hn2]
  have h4 : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
  rw [h4, hx]
  ring

/-- **Lemma 5.7.** For an exact pencil with `dim U = 2m`, `dim V = m + 1`, `m > 0`, the
normal-form cubic lies in the Cartan orbit: it is harmonic with `‖C(x,x)‖² = ‖x‖⁴` in dimension
`3m + 2 ≥ 5`, so Cartan's classification (`eikonal_traceFree_classification`; Cartan 1939,
Tkachev 2010, Theorem 1.1) identifies it with one of the four model cubics. -/
theorem normalFormCubic_mem_orbit (hQ : ExactPencil Q) (he : ‖e‖ = 1) {m : ℕ}
    (hU : finrank ℝ F.U = 2 * m) (hV : finrank ℝ F.V = m + 1) (hm : 0 < m) :
    normalFormCubic F hQ.isSymmetric ∈ orbit E := by
  have hn := F.finrank_add_finrank_add_one (e := e) (by rintro rfl; simp at he)
  rcases eikonal_traceFree_classification (by omega) _
      (normalFormCubic_traceFree F hQ he hU hV hm)
      (norm_squareMap_normalFormCubic F hQ he hU hV hm) with
    ⟨_, I, h⟩ | ⟨_, I, h⟩ | ⟨_, I, h⟩ | ⟨_, I, h⟩
  · exact Or.inl ⟨I, h⟩
  · exact Or.inr (Or.inl ⟨I, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨I, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨I, h⟩))

end ExactCubic

end

end CubicRigidity
