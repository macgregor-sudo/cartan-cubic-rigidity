module

public import CubicRigidity.Floor.Ternary.Slices
public import CubicRigidity.Contracts.Rigidity

/-!
# The equality case of the ternary bound

At equality in the ternary bound the third slice `J = T(e,·)` of the basis of
`CubicRigidity.exists_frame_norm_sq_le` is an isometry up to the factor `M = diagSup T`. This file
shows that an isometric slice at a unit vector `e`, together with Banach's bound
`‖T(x,x)‖ ≤ M‖x‖²`, forces `T` to be ternary in dimension three. With `y = T(e,e)`, averaging the
bound at `e ± x` for unit `x ⊥ e` gives `T(x,x) = −y`; polarizing on `e⊥` gives
`T(x,z) = −⟪x,z⟫ y`, and the symmetry of `T` then forces `y ⊥ e⊥`. Expanding `f_T(s e + u)` gives
`f_T(x) = a(4⟪e,x⟫³ − 3⟪e,x⟫‖x‖²)` with `a = ⟪y, e⟫ ≠ 0`.

This is the equality argument of Proposition 3.7.

## Main results

* `CubicRigidity.eq_of_forall_cubicForm_eq`: a cubic is determined by its cubic form.
* `CubicRigidity.norm_sq_apply_eq_of_norm_basis_eq`: a bounded operator with `‖B cⱼ‖ = D` on an
  orthonormal basis satisfies `‖B v‖² = D²‖v‖²`.
* `CubicRigidity.isTernary_of_isometric_slice`.

## Source credit

Earlier AI-generated work of the author: [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes),
Apache-2.0, commit `1757cc7c89275ab7add4f8bbde4ca7171422bbc4`.
The proof of `six_mul_apply_eq_diagonal` matches `ThirteenPlanes.Peirce.diagonal_polarization`
(`src/ThirteenPlanes/Peirce/SlotTransport.lean`, lines 112–123), with a public name and the space
parameter `E`. The calculation also appears as `diagonal_polarize` in
`src/ThirteenPlanes/Peirce/CartanTrilinear.lean`, lines 49–61.

Thanks to the author and contributors of that formalization.
“If I have seen further it is by standing on the sholders of Giants.” — Isaac Newton, letter to
Robert Hooke, 1676.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarization of a symmetric trilinear form from its diagonal. -/
theorem six_mul_apply_eq_diagonal (h : SymmetricCubic E) (x y z : E) :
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

/-- A symmetric cubic is determined by its cubic form `f_T(x) = T(x,x,x)` (polarization). -/
theorem eq_of_forall_cubicForm_eq {C D : SymmetricCubic E}
    (h : ∀ x, cubicForm C x = cubicForm D x) : C = D := by
  apply SymmetricCubic.ext
  intro x y z
  have hC := six_mul_apply_eq_diagonal C x y z
  have hD := six_mul_apply_eq_diagonal D x y z
  simp only [cubicForm] at h
  rw [h, h, h, h, h, h, h] at hC
  linarith

/-- **An operator isometric on a basis is isometric.** If `‖B v‖ ≤ D‖v‖` for all `v` and
`‖B cⱼ‖² = D²` on an orthonormal basis `c`, then `‖B v‖² = D²‖v‖²` for all `v`. (The quadratic
form `D²‖v‖² − ‖Bv‖²` is nonnegative and vanishes on the basis, so its polar form vanishes
against each basis vector.) -/
theorem norm_sq_apply_eq_of_norm_basis_eq {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ E)
    (B : E →ₗ[ℝ] E) {D : ℝ} (hB : ∀ v, ‖B v‖ ≤ D * ‖v‖) (hc : ∀ j, ‖B (c j)‖ ^ 2 = D ^ 2)
    (v : E) : ‖B v‖ ^ 2 = D ^ 2 * ‖v‖ ^ 2 := by
  have hsq : ∀ w, ‖B w‖ ^ 2 ≤ D ^ 2 * ‖w‖ ^ 2 := fun w => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hB w) 2
  -- The polar form vanishes against each basis vector.
  have hpol : ∀ j z, ⟪B (c j), B z⟫ = D ^ 2 * ⟪c j, z⟫ := by
    intro j z
    set β := D ^ 2 * ⟪c j, z⟫ - ⟪B (c j), B z⟫ with hβ
    set γ := D ^ 2 * ‖z‖ ^ 2 - ‖B z‖ ^ 2 with hγ
    have hγ0 : 0 ≤ γ := by linarith [hsq z]
    have ht : ∀ t : ℝ, 0 ≤ 2 * t * β + t ^ 2 * γ := by
      intro t
      have h1 := hsq (c j + t • z)
      have hcj : ‖c j‖ = 1 := c.orthonormal.1 j
      rw [map_add, map_smul, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h1
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hcj, hc j] at h1
      rw [real_inner_comm (B (c j)) (B z), real_inner_comm (c j) z] at h1
      rw [hβ, hγ]
      nlinarith [h1]
    have hu : 0 < γ + 1 := by linarith
    have h2 := mul_nonneg (ht (-β / (γ + 1))) (sq_nonneg (γ + 1))
    have h3 : (2 * (-β / (γ + 1)) * β + (-β / (γ + 1)) ^ 2 * γ) * (γ + 1) ^ 2 =
        -(β ^ 2 * (γ + 2)) := by
      field_simp
      ring
    rw [h3] at h2
    have : β ^ 2 = 0 := by nlinarith [sq_nonneg β]
    have : β = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  -- Expand `v` in the basis in the first argument only.
  have hexp : ⟪B v, B v⟫ = ∑ j, ⟪c j, v⟫ * ⟪B (c j), B v⟫ := by
    conv_lhs => arg 2; rw [← c.sum_repr' v]
    rw [map_sum, sum_inner]
    simp only [map_smul, inner_smul_left, RCLike.conj_to_real]
  rw [← real_inner_self_eq_norm_sq, hexp, ← c.sum_sq_inner_left v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpol, real_inner_comm v (c j)]
  ring

/-- Expansion of the vector square of a sum. -/
theorem squareMap_add_eq_add_two_smul_L (T : SymmetricCubic E) (x z : E) :
    T.squareMap (x + z) = T.squareMap x + (2 : ℝ) • T.L x z + T.squareMap z := by
  simp only [SymmetricCubic.squareMap, map_add, LinearMap.add_apply, T.L_comm z x]
  module

variable [FiniteDimensional ℝ E]

/-- **An isometric slice forces the ternary cubic** (paper, Proposition 3.7, equality case; the
averaging route). In dimension three, let `e` be a unit vector with `‖T(e,v)‖² = D²‖v‖²` for all
`v`, and suppose `‖T(x,x)‖ ≤ D‖x‖²` for all `x`. If `T ≠ 0` then `T` is ternary:
`f_T(x) = a(4⟪e,x⟫³ − 3⟪e,x⟫‖x‖²)` with `a = f_T(e) ≠ 0`. -/
theorem isTernary_of_isometric_slice (h3 : finrank ℝ E = 3) {T : SymmetricCubic E} (hT : T ≠ 0)
    {e : E} (he : ‖e‖ = 1) {D : ℝ} (hJ : ∀ v, ‖T.L e v‖ ^ 2 = D ^ 2 * ‖v‖ ^ 2)
    (hsq : ∀ v, ‖T.squareMap v‖ ≤ D * ‖v‖ ^ 2) : IsTernary T := by
  set y := T.squareMap e with hy
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  -- (a) Averaging the bound at `e ± x`: `T(x,x) = −y` for unit `x ⊥ e`.
  have ha : ∀ x : E, ⟪e, x⟫ = 0 → ‖x‖ = 1 → T.squareMap x = -y := by
    intro x hx hx1
    have hn : ∀ σ : ℝ, σ ^ 2 = 1 → ‖e + σ • x‖ ^ 2 = 2 := by
      intro σ hσ
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hee, hx, real_inner_comm e x, real_inner_self_eq_norm_sq, hx1]
      nlinarith [hσ]
    have hb : ∀ σ : ℝ, σ ^ 2 = 1 →
        ‖(y + T.squareMap x) + σ • ((2 : ℝ) • T.L e x)‖ ^ 2 ≤ 4 * D ^ 2 := by
      intro σ hσ
      have h1 := hsq (e + σ • x)
      rw [hn σ hσ, squareMap_add_eq_add_two_smul_L, squareMap_smul_vector, hσ, one_smul, map_smul,
        ← hy] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have heq : y + (2 : ℝ) • σ • T.L e x + T.squareMap x =
          (y + T.squareMap x) + σ • ((2 : ℝ) • T.L e x) := by module
      rw [heq] at h2
      nlinarith [h2]
    have hp := hb 1 (by norm_num)
    have hm := hb (-1) (by norm_num)
    rw [one_smul] at hp
    rw [neg_one_smul, ← sub_eq_add_neg] at hm
    have hpar := parallelogram_law_with_norm ℝ (y + T.squareMap x) ((2 : ℝ) • T.L e x)
    have hJx : ‖(2 : ℝ) • T.L e x‖ ^ 2 = 4 * D ^ 2 := by
      rw [norm_smul, mul_pow, hJ x, hx1]; norm_num
    have h0 : ‖y + T.squareMap x‖ ^ 2 ≤ 0 := by
      nlinarith [hpar, hp, hm, hJx, sq_nonneg ‖y + T.squareMap x‖]
    have : y + T.squareMap x = 0 := by
      rw [← norm_eq_zero]; nlinarith [norm_nonneg (y + T.squareMap x)]
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact this
  -- (b) Homogeneity: `T(u,u) = −‖u‖² y` for `u ⊥ e`.
  have hb : ∀ u : E, ⟪e, u⟫ = 0 → T.squareMap u = (-‖u‖ ^ 2) • y := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp [squareMap_zero_vector]
    have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    have hw : ⟪e, ‖u‖⁻¹ • u⟫ = 0 := by rw [inner_smul_right, hu, mul_zero]
    have hw1 : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun]
    have hsplit : u = ‖u‖ • (‖u‖⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ hun, one_smul]
    conv_lhs => rw [hsplit]
    rw [squareMap_smul_vector, ha _ hw hw1, smul_neg, neg_smul]
  -- (c) Polarization on `e⊥`: `T(u,w) = −⟪u,w⟫ y`.
  have hc : ∀ u w : E, ⟪e, u⟫ = 0 → ⟪e, w⟫ = 0 → T.L u w = (-⟪u, w⟫) • y := by
    intro u w hu hw
    have huw : ⟪e, u + w⟫ = 0 := by rw [inner_add_right, hu, hw, add_zero]
    have h := hb (u + w) huw
    rw [squareMap_add_eq_add_two_smul_L, hb u hu, hb w hw, norm_add_sq_real] at h
    have h2 : (2 : ℝ) • T.L u w = (2 : ℝ) • ((-⟪u, w⟫) • y) := by
      rw [← sub_eq_zero]
      rw [← sub_eq_zero] at h
      rw [← h]
      module
    exact smul_right_injective E (two_ne_zero) h2
  -- (d) Symmetry forces `y ⊥ e⊥`.
  have hd : ∀ w : E, ⟪e, w⟫ = 0 → ⟪y, w⟫ = 0 := by
    intro w hw
    let K := Submodule.span ℝ (Set.range ![e, w])
    have hK : finrank ℝ K ≤ 2 := by
      have := finrank_range_le_card (R := ℝ) ![e, w]
      simpa [Set.finrank] using this
    have hKo : 0 < finrank ℝ Kᗮ := by
      have := Submodule.finrank_add_finrank_orthogonal K
      omega
    obtain ⟨x, hxK, hx1⟩ := exists_unit_mem_of_finrank_pos _ hKo
    have hex : ⟪e, x⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
      (show e ∈ K from Submodule.subset_span ⟨0, rfl⟩) hxK
    have hwx : ⟪w, x⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
      (show w ∈ K from Submodule.subset_span ⟨1, rfl⟩) hxK
    have hLxw : T.L x w = 0 := by
      rw [hc x w hex hw, real_inner_comm, hwx, neg_zero, zero_smul]
    have h1 : ⟪T.squareMap x, w⟫ = ⟪T.L x w, x⟫ := T.apply_swap₂₃ x x w
    rw [hLxw, inner_zero_left, ha x hex hx1, inner_neg_left] at h1
    linarith
  -- (e) Expansion of the cubic form.
  set a := ⟪y, e⟫ with ha'
  have hf : ∀ x : E, cubicForm T x = a * (4 * ⟪e, x⟫ ^ 3 - 3 * ⟪e, x⟫ * ‖x‖ ^ 2) := by
    intro x
    set s := ⟪e, x⟫ with hs
    set u := x - s • e with hu
    have heu : ⟪e, u⟫ = 0 := by
      rw [hu, inner_sub_right, inner_smul_right, hee, ← hs]; ring
    have hx : x = s • e + u := by rw [hu]; abel
    have hyu : ⟪y, u⟫ = 0 := hd u heu
    have hun : ‖u‖ ^ 2 = ‖x‖ ^ 2 - s ^ 2 := by
      rw [hx, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hee, heu, real_inner_comm e u, real_inner_self_eq_norm_sq]
      ring
    have hJue : ⟪T.L e u, e⟫ = 0 := by
      rw [T.L_isSymmetric e u e, real_inner_comm]
      exact hyu
    have hJuu : ⟪T.L e u, u⟫ = -‖u‖ ^ 2 * a := by
      have : ⟪T.L e u, u⟫ = ⟪T.squareMap u, e⟫ :=
        (T.apply_swap₁₂ e u u).trans (T.apply_swap₂₃ u e u)
      rw [this, hb u heu, inner_smul_left, RCLike.conj_to_real]
    have hue : ⟪T.squareMap u, e⟫ = -‖u‖ ^ 2 * a := by
      rw [hb u heu, inner_smul_left, RCLike.conj_to_real]
    have huu : ⟪T.squareMap u, u⟫ = 0 := by
      rw [hb u heu, inner_smul_left, hyu, mul_zero]
    rw [cubicForm_eq_inner, hx, squareMap_add_eq_add_two_smul_L, squareMap_smul_vector, ← hy, map_smul,
      LinearMap.smul_apply]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hJue, hJuu, hue, huu, hyu, ← ha']
    rw [← hx, hun]
    ring
  -- (f) The coefficient is nonzero since `T ≠ 0`.
  have ha0 : a ≠ 0 := by
    intro h0
    apply hT
    apply eq_of_forall_cubicForm_eq
    intro x
    rw [hf x, h0, zero_mul, cubicForm]
    simp
  exact ⟨e, a, he, ha0, hf⟩

end

end CubicRigidity
