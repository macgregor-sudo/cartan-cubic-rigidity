module

public import CubicRigidity.Floor.Axial
public import CubicRigidity.Tools.Banach
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Two singular slices of a ternary cubic

For a symmetric cubic `T` on a real inner product space of dimension three, with
`M = sup_{‖u‖=1} |T(u,u,u)|` (Banach's constant `diagSup T`, so `‖T(x,y)‖ ≤ M‖x‖‖y‖`), the
determinant of the slice `B_x = T(x,·)` is an odd continuous function of `x`. It vanishes at a
unit vector `e₁` and again at a unit vector `e₂ ⊥ e₁`. Completing to an orthonormal basis
`(e₁,e₂,e₃)`, the two singular slices have squared Frobenius norm (subscript `HS`) at most `2M²` each, so
`‖T‖² ≤ 4M² + ‖B_{e₃}‖²_HS ≤ 7M²`. Proposition 3.7 cites Agrachev, Kozhasov and Uschmajew,
Theorem 1.2, for the bound and gives the rank argument in the equality case.

## Main results

* `CubicRigidity.exists_unit_mem_eq_zero_of_odd`: an odd continuous function vanishes on the unit
  sphere of every subspace of dimension at least two.
* `CubicRigidity.sum_norm_sq_le_of_apply_eq_zero`: the Frobenius norm bound for a bounded
  operator with a unit kernel vector.
* `CubicRigidity.exists_frame_norm_sq_le`: an orthonormal basis `c` with
  `‖T‖² ≤ 4M² + Σⱼ ‖T(c₂, cⱼ)‖²`.
* `CubicRigidity.norm_sq_le_seven_mul_diagSup_sq`: `‖T‖² ≤ 7M²`.

## References

* Banach (1938), §3, Hilfssatz 2, through `CubicRigidity.norm_L_le_diagSup`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A subspace of positive dimension contains a unit vector. -/
theorem exists_unit_mem_of_finrank_pos (W : Submodule ℝ E) (hW : 0 < finrank ℝ W) :
    ∃ x ∈ W, ‖x‖ = 1 := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hW
  obtain ⟨w, hw⟩ := exists_norm_eq W (zero_le_one' ℝ)
  exact ⟨w, w.2, hw⟩

/-- **An odd continuous function has a zero on every great sphere of dimension at least one.**
If `f` is continuous with `f(−x) = −f(x)` and `W` has dimension at least two, some unit vector of
`W` is a zero of `f` (the unit sphere of `W` is connected; apply the intermediate value theorem
between `w` and `−w`). -/
theorem exists_unit_mem_eq_zero_of_odd {f : E → ℝ} (hf : Continuous f)
    (hodd : ∀ x, f (-x) = -f x) (W : Submodule ℝ E) (hW : 2 ≤ finrank ℝ W) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ f x = 0 := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (show 0 < finrank ℝ W by omega)
  have hrank : 1 < Module.rank ℝ W := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < finrank ℝ W by omega)
  have hconn := (isConnected_sphere hrank (0 : W) (zero_le_one' ℝ)).isPreconnected
  obtain ⟨w, hw⟩ := exists_norm_eq W (zero_le_one' ℝ)
  have hws : w ∈ Metric.sphere (0 : W) 1 := by simpa using hw
  have hws' : -w ∈ Metric.sphere (0 : W) 1 := by simpa using hw
  let g : W → ℝ := fun v => f v
  have hg : Continuous g := hf.comp continuous_subtype_val
  have hgodd : g (-w) = -g w := by simp [g, hodd]
  have key : ∃ v ∈ Metric.sphere (0 : W) 1, g v = 0 := by
    rcases le_total (g w) 0 with h | h
    · exact hconn.intermediate_value₂ hws hws' hg.continuousOn continuousOn_const h
        (by rw [hgodd]; linarith)
    · exact hconn.intermediate_value₂ hws' hws hg.continuousOn continuousOn_const
        (by rw [hgodd]; linarith) h
  obtain ⟨v, hv, hv0⟩ := key
  exact ⟨v, v.2, by simpa using hv, hv0⟩

/-- The determinant of the slice `x ↦ det T(x,·)` is continuous. -/
theorem continuous_det_L (T : SymmetricCubic E) :
    Continuous fun x => LinearMap.det (T.L x) := by
  classical
  let b := (stdOrthonormalBasis ℝ E).toBasis
  have h : (fun x => LinearMap.det (T.L x)) =
      fun x => ((LinearMap.toMatrix b b).toLinearMap.comp T.L x).det := by
    funext x
    exact (LinearMap.det_toMatrix b (T.L x)).symm
  rw [h]
  exact ((LinearMap.toMatrix b b).toLinearMap.comp T.L).continuous_of_finiteDimensional.matrix_det

omit [FiniteDimensional ℝ E] in
/-- In dimension three the determinant of the slice is odd: `det T(−x,·) = −det T(x,·)`. -/
theorem det_L_neg (T : SymmetricCubic E) (h3 : finrank ℝ E = 3) (x : E) :
    LinearMap.det (T.L (-x)) = -LinearMap.det (T.L x) := by
  rw [map_neg, show -T.L x = (-1 : ℝ) • T.L x by simp, LinearMap.det_smul, h3]
  ring

omit [FiniteDimensional ℝ E] in
/-- A singular slice has a unit kernel vector. -/
theorem exists_unit_L_eq_zero (T : SymmetricCubic E) {x : E} (hx : LinearMap.det (T.L x) = 0) :
    ∃ k : E, ‖k‖ = 1 ∧ T.L x k = 0 := by
  have hker := LinearMap.bot_lt_ker_of_det_eq_zero hx
  obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker.ne'
  refine ⟨‖k‖⁻¹ • k, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk0)]
  · rw [map_smul, LinearMap.mem_ker.mp hk, smul_zero]

omit [FiniteDimensional ℝ E] in
/-- **Frobenius norm bound for a bounded operator with a unit kernel vector.** If
`‖B v‖ ≤ D‖v‖` for all `v` and `B k = 0` for a unit `k`, then for every orthonormal basis `b`,
`Σⱼ ‖B bⱼ‖² ≤ D²(card − 1)`. -/
theorem sum_norm_sq_le_of_apply_eq_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (B : E →ₗ[ℝ] E) {D : ℝ} (hB : ∀ v, ‖B v‖ ≤ D * ‖v‖) {k : E} (hk : ‖k‖ = 1) (hBk : B k = 0) :
    ∑ j, ‖B (b j)‖ ^ 2 ≤ D ^ 2 * ((Fintype.card ι : ℝ) - 1) := by
  have hj : ∀ j, ‖B (b j)‖ ^ 2 ≤ D ^ 2 * (1 - ⟪k, b j⟫ ^ 2) := by
    intro j
    have hBj : B (b j) = B (b j - ⟪k, b j⟫ • k) := by
      rw [map_sub, map_smul, hBk, smul_zero, sub_zero]
    have hn : ‖b j - ⟪k, b j⟫ • k‖ ^ 2 = 1 - ⟪k, b j⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hk, b.orthonormal.1 j,
        real_inner_comm k (b j)]
      ring
    rw [hBj, ← hn, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2
  calc ∑ j, ‖B (b j)‖ ^ 2 ≤ ∑ j, D ^ 2 * (1 - ⟪k, b j⟫ ^ 2) := Finset.sum_le_sum fun j _ => hj j
    _ = D ^ 2 * ((Fintype.card ι : ℝ) - 1) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, b.sum_sq_inner_left, hk]
      simp

omit [FiniteDimensional ℝ E] in
/-- The trivial Frobenius norm bound `Σⱼ ‖B bⱼ‖² ≤ D² card` for `‖B v‖ ≤ D‖v‖`. -/
theorem sum_norm_sq_le_of_norm_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (B : E →ₗ[ℝ] E) {D : ℝ} (hB : ∀ v, ‖B v‖ ≤ D * ‖v‖) :
    ∑ j, ‖B (b j)‖ ^ 2 ≤ D ^ 2 * (Fintype.card ι : ℝ) := by
  calc ∑ j, ‖B (b j)‖ ^ 2 ≤ ∑ _j : ι, D ^ 2 := Finset.sum_le_sum fun j _ => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hB (b j)) 2
        rwa [b.orthonormal.1 j, mul_one] at this
    _ = D ^ 2 * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- **Two singular slices** (equality case of Proposition 3.7). In dimension three
there is an orthonormal basis `c = (e₁, e₂, e₃)` whose first two slices are singular, so that
`‖T‖² ≤ 4M² + Σⱼ ‖T(e₃, cⱼ)‖²` with `M = diagSup T`. -/
theorem exists_frame_norm_sq_le (T : SymmetricCubic E) (h3 : finrank ℝ E = 3) :
    ∃ c : OrthonormalBasis (Fin 3) ℝ E,
      ‖T‖ ^ 2 ≤ 4 * diagSup T ^ 2 + ∑ j, ‖T.L (c 2) (c j)‖ ^ 2 := by
  have hodd := det_L_neg T h3
  have hcont := continuous_det_L T
  -- First singular slice: on the whole sphere.
  obtain ⟨e₁, -, he₁, hd₁⟩ :=
    exists_unit_mem_eq_zero_of_odd hcont hodd ⊤ (by rw [finrank_top, h3]; norm_num)
  -- Second singular slice: on the great circle perpendicular to `e₁`.
  have he₁0 : e₁ ≠ 0 := by rintro rfl; simp at he₁
  have hW : finrank ℝ (ℝ ∙ e₁)ᗮ = 2 := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₁)
    rw [finrank_span_singleton he₁0, h3] at this
    omega
  obtain ⟨e₂, he₂W, he₂, hd₂⟩ := exists_unit_mem_eq_zero_of_odd hcont hodd _ hW.ge
  have h12 : ⟪e₁, e₂⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self e₁) he₂W
  -- A unit vector perpendicular to both.
  let K := Submodule.span ℝ (Set.range ![e₁, e₂])
  have hK : finrank ℝ K ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) ![e₁, e₂]
    simpa [Set.finrank] using this
  have hKo : 0 < finrank ℝ Kᗮ := by
    have := Submodule.finrank_add_finrank_orthogonal K
    omega
  obtain ⟨e₃, he₃K, he₃⟩ := exists_unit_mem_of_finrank_pos _ hKo
  have h13 : ⟪e₁, e₃⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (show e₁ ∈ K from Submodule.subset_span ⟨0, rfl⟩) he₃K
  have h23 : ⟪e₂, e₃⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (show e₂ ∈ K from Submodule.subset_span ⟨1, rfl⟩) he₃K
  -- The orthonormal basis `(e₁, e₂, e₃)`.
  have hon : Orthonormal ℝ ![e₁, e₂, e₃] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [he₁, he₂, he₃, h12, h13, h23, real_inner_comm e₁,
        real_inner_comm e₂]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![e₁, e₂, e₃]) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [h3])).ge
  let c := OrthonormalBasis.mk hon hspan
  have hc : ∀ i, c i = ![e₁, e₂, e₃] i := fun i => by simp [c]
  refine ⟨c, ?_⟩
  -- The slice bound `‖T(x,v)‖ ≤ M‖v‖` at unit `x`.
  have hop : ∀ x : E, ‖x‖ = 1 → ∀ v, ‖T.L x v‖ ≤ diagSup T * ‖v‖ := fun x hx v => by
    simpa [hx] using norm_L_le_diagSup T x v
  have hsing : ∀ x : E, ‖x‖ = 1 → LinearMap.det (T.L x) = 0 →
      ∑ j, ‖T.L x (c j)‖ ^ 2 ≤ 2 * diagSup T ^ 2 := fun x hx hd => by
    obtain ⟨k, hk, hk0⟩ := exists_unit_L_eq_zero T hd
    have := sum_norm_sq_le_of_apply_eq_zero c (T.L x) (hop x hx) hk hk0
    norm_num at this
    linarith
  rw [norm_sq_eq_sum_norm_L_sq c, Fin.sum_univ_three]
  have b1 := hsing e₁ he₁ hd₁
  have b2 := hsing e₂ he₂ hd₂
  rw [hc 0, hc 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
  linarith

/-- **The ternary Frobenius bound** (used in Proposition 3.7): in dimension three,
`‖T‖² ≤ 7M²` with `M = sup_{‖u‖=1} |T(u,u,u)|`. -/
theorem norm_sq_le_seven_mul_diagSup_sq (T : SymmetricCubic E) (h3 : finrank ℝ E = 3) :
    ‖T‖ ^ 2 ≤ 7 * diagSup T ^ 2 := by
  obtain ⟨c, hc⟩ := exists_frame_norm_sq_le T h3
  have := sum_norm_sq_le_of_norm_le c (T.L (c 2)) (D := diagSup T) fun v => by
    simpa [c.orthonormal.1 2] using norm_L_le_diagSup T (c 2) v
  simp at this
  linarith

end

end CubicRigidity
