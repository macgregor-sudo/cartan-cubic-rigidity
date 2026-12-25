module

public import CubicRigidity.Rigidity.ExactCubic.NormalForm

/-!
# The exact cubic and its distance from `T` (Lemma 5.7, (5.10))

This module proves the statement `ExactCubicRule`. For a unit vector `e` with a frame
`e⊥ = U ⊕ V`, `dim U = 2m`, `dim V = m + 1`, `m > 0`, and an exact pencil `Q`:

* a cubic `C` with diagonal `normalFormPoly F Q` exists (`normalFormCubic`), every such cubic
  equals it by polarization, and it lies in the Cartan orbit (Lemma 5.7);
* (5.10): if `T(e,e) = a e` with `a = f_T(e)`, then in any orthonormal bases `(uᵢ)`, `(vⱼ)`
  of `U`, `V`,
  `‖T − C‖² = (a − 1)² + 3‖A − A₀‖² + ‖S‖² + (9/4) Σⱼ ‖P(vⱼ) − Q(vⱼ)‖²`.

## Method

The Frobenius norm is the sum of the squared coefficients in the adapted basis `e, (uᵢ), (vⱼ)`
(`ThirteenPlanes.SymmetricCubic.tensorPairing_eq_sum`). The 27 index blocks are sorted by
symmetry into the ten block types `eee, eeU, eeV, eUU, eVV, eUV, UUU, UUV, UVV, VVV` with their
placement counts `1, 3, 3, 3, 3, 6, 1, 3, 3, 1` (`norm_sq_eq_blocks`). On the frame, the blocks
`eeU, eeV, eUV` of `T − C` vanish, `eUU` and `eVV` are `A − ½` and `A + 1`, the block `UUV` is
`(√3/2)(P − Q)`, and `C` has no `UUU, UVV, VVV` part.

## Main results

* `CubicRigidity.ExactCubic.norm_sq_eq_blocks`: the block expansion of `‖D‖²` for any cubic.
* `CubicRigidity.ExactCubic.costcubic`: (5.10).
* `CubicRigidity.exactCubicRule`: the statement `ExactCubicRule` (Lemma 5.7 and (5.10)).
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

/-- **Block expansion of the Frobenius norm** in the adapted basis `e, (uᵢ), (vⱼ)`: the 27
blocks of coefficients reduce by symmetry to ten block types, counted with the number of their
placements. -/
theorem norm_sq_eq_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] (bU : OrthonormalBasis ι ℝ F.U)
    (bV : OrthonormalBasis κ ℝ F.V) (he : ‖e‖ = 1) (D : SymmetricCubic E) :
    ‖D‖ ^ 2 =
      D.apply e e e ^ 2 + 3 * ∑ i, D.apply e e (bU i) ^ 2 + 3 * ∑ k, D.apply e e (bV k) ^ 2 +
      3 * ∑ i, ∑ j, D.apply e (bU i) (bU j) ^ 2 + 3 * ∑ k, ∑ l, D.apply e (bV k) (bV l) ^ 2 +
      6 * ∑ i, ∑ k, D.apply e (bU i) (bV k) ^ 2 +
      ∑ i, ∑ j, ∑ k, D.apply (bU i) (bU j) (bU k) ^ 2 +
      3 * ∑ i, ∑ j, ∑ k, D.apply (bU i) (bU j) (bV k) ^ 2 +
      3 * ∑ i, ∑ j, ∑ k, D.apply (bU i) (bV j) (bV k) ^ 2 +
      ∑ i, ∑ j, ∑ k, D.apply (bV i) (bV j) (bV k) ^ 2 := by
  -- sorting rules: `e` before `U` before `V`
  have r1 : ∀ (i : ι) z, D.apply (bU i) e z = D.apply e (bU i) z := fun i z =>
    D.apply_swap₁₂ _ _ _
  have r2 : ∀ (k : κ) z, D.apply (bV k) e z = D.apply e (bV k) z := fun k z =>
    D.apply_swap₁₂ _ _ _
  have r3 : ∀ x (i : ι), D.apply x (bU i) e = D.apply x e (bU i) := fun x i =>
    D.apply_swap₂₃ _ _ _
  have r4 : ∀ x (k : κ), D.apply x (bV k) e = D.apply x e (bV k) := fun x k =>
    D.apply_swap₂₃ _ _ _
  have r5 : ∀ (k : κ) (i : ι) z, D.apply (bV k) (bU i) z = D.apply (bU i) (bV k) z :=
    fun k i z => D.apply_swap₁₂ _ _ _
  have r6 : ∀ x (k : κ) (i : ι), D.apply x (bV k) (bU i) = D.apply x (bU i) (bV k) :=
    fun x k i => D.apply_swap₂₃ _ _ _
  rw [← real_inner_self_eq_norm_sq, inner_eq_tensorPairing,
    tensorPairing_eq_sum (adaptedBasis F bU bV he)]
  simp only [coefficient, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    adaptedBasis_inl, adaptedBasis_inr_inl, adaptedBasis_inr_inr, r1, r2, r3, r4, r5, r6,
    ← sq, Finset.sum_add_distrib]
  -- reorder the sums of the mixed blocks
  have c1 : ∑ k, ∑ i, D.apply e (bU i) (bV k) ^ 2 = ∑ i, ∑ k, D.apply e (bU i) (bV k) ^ 2 :=
    Finset.sum_comm
  have c2 : ∑ k, ∑ i, ∑ l, D.apply (bU i) (bV k) (bV l) ^ 2 =
      ∑ i, ∑ k, ∑ l, D.apply (bU i) (bV k) (bV l) ^ 2 := Finset.sum_comm
  have c3 : ∑ k, ∑ l, ∑ i, D.apply (bU i) (bV k) (bV l) ^ 2 =
      ∑ i, ∑ k, ∑ l, D.apply (bU i) (bV k) (bV l) ^ 2 := by
    rw [← c2]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have d1 : ∑ i, ∑ k, ∑ j, D.apply (bU i) (bU j) (bV k) ^ 2 =
      ∑ i, ∑ j, ∑ k, D.apply (bU i) (bU j) (bV k) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have d2 : ∑ k, ∑ i, ∑ j, D.apply (bU i) (bU j) (bV k) ^ 2 =
      ∑ i, ∑ j, ∑ k, D.apply (bU i) (bU j) (bV k) ^ 2 := by
    rw [Finset.sum_comm, d1]
  linarith

variable {F}

/-- **Equation (5.10)** (paper, proof of Theorem 5.9). If `T(e,e) = a e` with `a = f_T(e)`, then for the
normal-form cubic `C` of any symmetric pencil `Q` and all orthonormal bases `(uᵢ)` of `U` and
`(vⱼ)` of `V`,
`‖T − C‖² = (a − 1)² + 3‖A − A₀‖² + ‖S‖² + (9/4) Σⱼ ‖P(vⱼ) − Q(vⱼ)‖²`, where `A₀ = ½ ⊕ (−1)`,
`S` collects the blocks `UUU, UVV, VVV` with all placements and `P` is the pencil of (5.4).
The blocks `eeU`, `eeV` vanish because `T(e,e) = a e`, the block `eUV` vanishes because `A`
preserves `U`, and the block `UUV` of `T − C` is `(√3/2)(P − Q)`, counted three times. -/
theorem costcubic (he : ‖e‖ = 1) {Q : F.V →ₗ[ℝ] Module.End ℝ F.U}
    (hQ : ∀ v, (Q v).IsSymmetric) (hsq : T.squareMap e = cubicForm T e • e)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (bU : OrthonormalBasis ι ℝ F.U)
    (bV : OrthonormalBasis κ ℝ F.V) :
    ‖T - normalFormCubic F hQ‖ ^ 2 =
      (cubicForm T e - 1) ^ 2 +
      3 * (∑ i, ‖(F.AU - (1 / 2 : ℝ) • 1) (bU i)‖ ^ 2 +
        ∑ j, ‖(F.AV + 1) (bV j)‖ ^ 2) +
      (∑ i, ∑ j, ∑ k, T.apply (bU i) (bU j) (bU k) ^ 2 +
        3 * ∑ i, ∑ j, ∑ k, T.apply (bU i) (bV j) (bV k) ^ 2 +
        ∑ i, ∑ j, ∑ k, T.apply (bV i) (bV j) (bV k) ^ 2) +
      9 / 4 * ∑ j, ∑ i, ‖(F.pencil (bV j) - Q (bV j)) (bU i)‖ ^ 2 := by
  set C := normalFormCubic F hQ
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hTee : ∀ w, T.apply e e w = cubicForm T e * ⟪e, w⟫ := fun w => by
    change ⟪T.squareMap e, w⟫ = _
    rw [hsq, real_inner_smul_left]
  -- the blocks of `T − C`
  have v1 : (T - C).apply e e e = cubicForm T e - 1 := by
    rw [apply_sub_cubic, apply_normalFormCubic]
    simp only [normalFormValue, projU_e, projV_e,
      map_zero,
      inner_zero_right, mul_zero, add_zero,
      sub_zero, hee]
    simp only [cubicForm]
    ring
  have v2 : ∀ i, (T - C).apply e e (bU i) = 0 := fun i => by
    rw [apply_sub_cubic, apply_normalFormCubic, hTee]
    simp only [normalFormValue, projU_e, projV_e, projV_coe_U, inner_e_coe_U,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      inner_zero_left, inner_zero_right, mul_zero, add_zero,
      sub_zero]
  have v3 : ∀ k, (T - C).apply e e (bV k) = 0 := fun k => by
    rw [apply_sub_cubic, apply_normalFormCubic, hTee]
    simp only [normalFormValue, projU_e, projV_e, projU_coe_V,
      inner_e_coe_V, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      inner_zero_left, inner_zero_right, mul_zero, add_zero,
      sub_zero]
  have v4 : ∀ i j, (T - C).apply e (bU i) (bU j) =
      ⟪(F.AU - (1 / 2 : ℝ) • 1) (bU i), bU j⟫ := fun i j => by
    rw [apply_sub_cubic, apply_normalFormCubic, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, inner_sub_left, real_inner_smul_left, Submodule.coe_inner,
      F.AU_apply]
    change ⟪T.L e _, _⟫ - _ = _
    simp only [normalFormValue, projU_e, projV_e, projV_coe_U, inner_e_coe_U,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      LinearMap.zero_apply, inner_zero_left, inner_zero_right, mul_zero, add_zero,
      zero_add, sub_zero, hee]
    ring
  have v5 : ∀ k l, (T - C).apply e (bV k) (bV l) = ⟪(F.AV + 1) (bV k), bV l⟫ := fun k l => by
    rw [apply_sub_cubic, apply_normalFormCubic, LinearMap.add_apply, one_apply_eq_self,
      inner_add_left, Submodule.coe_inner, F.AV_apply]
    change ⟪T.L e _, _⟫ - _ = _
    simp only [normalFormValue, projU_e, projV_e, projU_coe_V,
      inner_e_coe_V, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      inner_zero_left, inner_zero_right, mul_zero, add_zero,
      hee]
    ring
  have v6 : ∀ i k, (T - C).apply e (bU i) (bV k) = 0 := fun i k => by
    rw [apply_sub_cubic, apply_normalFormCubic]
    have : T.apply e (bU i) (bV k) = 0 :=
      F.inner_of_mem_U_of_mem_V (F.mapsTo_U _ (bU i).2) (bV k).2
    rw [this]
    simp only [normalFormValue, projU_e, projV_e, projU_coe_V, projV_coe_U, inner_e_coe_U,
      inner_e_coe_V, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      LinearMap.zero_apply, inner_zero_left, inner_zero_right, mul_zero, add_zero,
      sub_zero]
  have v7 : ∀ i j k, (T - C).apply (bU i) (bU j) (bU k) = T.apply (bU i) (bU j) (bU k) :=
    fun i j k => by
      rw [apply_sub_cubic, apply_normalFormCubic]
      simp only [normalFormValue, projV_coe_U, inner_e_coe_U,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      LinearMap.zero_apply, inner_zero_left, inner_zero_right, mul_zero, zero_mul, add_zero,
      sub_zero]
  have v8 : ∀ i j k, (T - C).apply (bU i) (bU j) (bV k) =
      Real.sqrt 3 / 2 * ⟪(F.pencil (bV k) - Q (bV k)) (bU i), bU j⟫ := fun i j k => by
    rw [apply_sub_cubic, apply_normalFormCubic, LinearMap.sub_apply, inner_sub_left,
      F.inner_pencil]
    simp only [normalFormValue, projU_coe_V, projV_coe_U, inner_e_coe_U,
      inner_e_coe_V, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      LinearMap.zero_apply, inner_zero_left, inner_zero_right, mul_zero, zero_mul, add_zero,
      zero_add, sub_zero]
    field_simp
  have v9 : ∀ i j k, (T - C).apply (bU i) (bV j) (bV k) = T.apply (bU i) (bV j) (bV k) :=
    fun i j k => by
      rw [apply_sub_cubic, apply_normalFormCubic]
      simp only [normalFormValue, projU_coe_V, projV_coe_U, inner_e_coe_U,
      inner_e_coe_V, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      inner_zero_left, inner_zero_right, mul_zero, zero_mul, add_zero,
      sub_zero]
  have v10 : ∀ i j k, (T - C).apply (bV i) (bV j) (bV k) = T.apply (bV i) (bV j) (bV k) :=
    fun i j k => by
      rw [apply_sub_cubic, apply_normalFormCubic]
      simp only [normalFormValue, projU_coe_V,
      inner_e_coe_V, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero,
      inner_zero_right, mul_zero, zero_mul, add_zero,
      sub_zero]
  rw [norm_sq_eq_blocks F bU bV he (T - C)]
  simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, bU.sum_sq_inner_left, bV.sum_sq_inner_left]
  -- the pencil block: reorder the sums and apply Parseval in `U`
  have hP : ∑ i, ∑ j, ∑ k,
      (Real.sqrt 3 / 2 * ⟪(F.pencil (bV k) - Q (bV k)) (bU i), bU j⟫) ^ 2 =
      3 / 4 * ∑ k, ∑ i, ‖(F.pencil (bV k) - Q (bV k)) (bU i)‖ ^ 2 := by
    calc _ = ∑ i, ∑ j, ∑ k,
          3 / 4 * ⟪(F.pencil (bV k) - Q (bV k)) (bU i), bU j⟫ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => ?_
            rw [mul_pow, div_pow, h3]
            norm_num
      _ = ∑ i, ∑ k, ∑ j, 3 / 4 * ⟪(F.pencil (bV k) - Q (bV k)) (bU i), bU j⟫ ^ 2 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, 3 / 4 * ⟪(F.pencil (bV k) - Q (bV k)) (bU i), bU j⟫ ^ 2 :=
            Finset.sum_comm
      _ = _ := by
            simp only [← Finset.mul_sum, bU.sum_sq_inner_left]
  rw [hP]
  simp
  ring

end ExactCubic

open ExactCubic in
/-- **The statement `ExactCubicRule`** (paper, Lemma 5.7 and (5.10)). For a unit
vector `e` with a frame `e⊥ = U ⊕ V`, `dim U = 2m`, `dim V = m + 1`, `m > 0`, and an exact
pencil `Q`, a cubic with diagonal `normalFormPoly F Q` exists; every such cubic lies in the
Cartan orbit, and, when `T(e,e) = f_T(e) e`, its distance to `T` is given by (5.10). -/
theorem exactCubicRule : ExactCubicRule := by
  intro E _ _ _ T e F m Q he hm hU hV hQ
  refine ⟨⟨normalFormCubic F hQ.isSymmetric, cubicForm_normalFormCubic F hQ.isSymmetric⟩, ?_⟩
  intro C hC
  obtain rfl : C = normalFormCubic F hQ.isSymmetric :=
    eq_of_cubicForm_eq fun x => by rw [hC, cubicForm_normalFormCubic]
  exact ⟨normalFormCubic_mem_orbit F hQ he hU hV hm,
    fun hsq ι κ _ _ bU bV => costcubic he hQ.isSymmetric hsq bU bV⟩

end

end CubicRigidity
