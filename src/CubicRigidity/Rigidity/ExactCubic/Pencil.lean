module

public import CubicRigidity.Contracts.Rigidity

/-!
# Exact pencils

An exact pencil is a linear map `Q : V → End U` into symmetric operators with
`Q(v)² = ‖v‖² I` (paper, Lemma 5.7). This file proves the three algebraic facts about
exact pencils that the normal-form cubic needs.

## Main results

* `ExactPencil.anticomm`: `Q(a)Q(b) + Q(b)Q(a) = 2⟪a,b⟫ I` (polarization of the square law).
* `ExactPencil.trace_eq_zero`: if `dim V ≥ 2`, each `Q(v)` has trace zero (conjugation by a
  generator orthogonal to `v` negates `Q(v)`).
* `ExactPencil.exists_gradient`: if `dim U = 2m` and `dim V = m + 1` with `m > 0`, the gradient
  `γ ∈ V` of `v ↦ ⟪Q(v)u, u⟫` has `‖γ‖ = ‖u‖²`; equivalently (`ExactPencil.sum_inner_sq`)
  `Σᵢ ⟪Q(vᵢ)u, u⟫² = ‖u‖⁴` for every orthonormal basis `(vᵢ)` of `V`.

## Method

For the last item, as in the printed proof of Lemma 5.7: fix a unit `v₀ ∈ V`, split
`U = U₊ ⊕ U₋` into the eigenspaces of the involution `J = Q(v₀)`, and write `u = x + y`. Every
`Q(z)` with `z ⊥ v₀` anticommutes with `J`, so it exchanges `U₊` and `U₋`; this forces
`dim U₊ = dim U₋ = m`. For `x ≠ 0` the map `z ↦ Q(z)x` from `v₀⊥` to `U₋` multiplies lengths by
`‖x‖`, hence is onto, so `y = Q(z₀)x`, and then `γ = (‖x‖² − ‖y‖²)v₀ + 2‖x‖² z₀`.

## References

* A. Hurwitz (1898) and J. Radon (1922): exact pencils are representations of Clifford algebras;
  only the elementary consequences above are used.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

namespace ExactPencil

variable {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Q : V →ₗ[ℝ] Module.End ℝ U}

/-- **Anticommutation** (polarization of `Q(v)² = ‖v‖² I`):
`Q(a)Q(b) + Q(b)Q(a) = 2⟪a,b⟫ I`. -/
theorem anticomm (hQ : ExactPencil Q) (a b : V) :
    Q a * Q b + Q b * Q a = (2 * ⟪a, b⟫ : ℝ) • (1 : Module.End ℝ U) := by
  have h := hQ.2 (a + b)
  rw [map_add, add_mul, mul_add, mul_add, hQ.2 a, hQ.2 b, norm_add_sq_real, add_smul,
    add_smul] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

/-- The values of an exact pencil are symmetric operators. -/
theorem isSymmetric (hQ : ExactPencil Q) (v : V) : (Q v).IsSymmetric := hQ.1 v

/-- Each `Q(v)` is symmetric, in the swapped form `⟪Q(v)a, b⟫ = ⟪Q(v)b, a⟫`. -/
theorem inner_swap (hQ : ExactPencil Q) (v : V) (a b : U) : ⟪Q v a, b⟫ = ⟪Q v b, a⟫ := by
  rw [hQ.1 v a b, real_inner_comm]

/-- The values of an exact pencil at a fixed vector are proportional to an isometry:
`⟪Q(a)x, Q(b)x⟫ = ⟪a,b⟫ ‖x‖²`. -/
theorem inner_apply_apply (hQ : ExactPencil Q) (a b : V) (x : U) :
    ⟪Q a x, Q b x⟫ = ⟪a, b⟫ * ‖x‖ ^ 2 := by
  have h := congrArg (fun M : Module.End ℝ U => ⟪M x, x⟫) (hQ.anticomm a b)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  have h1 : ⟪Q a (Q b x), x⟫ = ⟪Q a x, Q b x⟫ := by rw [hQ.1 a]; exact real_inner_comm _ _
  have h2 : ⟪Q b (Q a x), x⟫ = ⟪Q a x, Q b x⟫ := by rw [hQ.1 b]
  linarith

/-- `‖Q(v)x‖² = ‖v‖² ‖x‖²`. -/
theorem norm_apply_sq (hQ : ExactPencil Q) (v : V) (x : U) :
    ‖Q v x‖ ^ 2 = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hQ.inner_apply_apply, real_inner_self_eq_norm_sq]

/-- `Q(v)` applied twice is multiplication by `‖v‖²`. -/
theorem apply_apply (hQ : ExactPencil Q) (v : V) (x : U) : Q v (Q v x) = ‖v‖ ^ 2 • x := by
  rw [← mul_apply_eq_comp, hQ.2 v, LinearMap.smul_apply, one_apply_eq_self]

/-- Generators that are orthogonal anticommute. -/
theorem anticomm_of_inner_eq_zero (hQ : ExactPencil Q) {a b : V} (h : ⟪a, b⟫ = 0) :
    Q a * Q b = -(Q b * Q a) := by
  have h' := hQ.anticomm a b
  rw [h, mul_zero, zero_smul] at h'
  exact eq_neg_of_add_eq_zero_left h'

/-- In dimension at least two, every vector has a unit vector orthogonal to it. -/
theorem _root_.CubicRigidity.exists_unit_inner_eq_zero [FiniteDimensional ℝ V]
    (hV : 2 ≤ finrank ℝ V) (w : V) : ∃ z : V, ‖z‖ = 1 ∧ ⟪w, z⟫ = 0 := by
  by_cases hw : w = 0
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨z, hz⟩ := exists_norm_eq V zero_le_one
    exact ⟨z, hz, by simp [hw]⟩
  · have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
    rw [finrank_span_singleton hw] at h1
    have : Nontrivial (ℝ ∙ w)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨z, hz⟩ := exists_norm_eq (ℝ ∙ w)ᗮ zero_le_one
    exact ⟨z, by simpa using hz, Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2⟩

/-- **The trace of an exact pencil vanishes** when `dim V ≥ 2`: with `z ⊥ w` a unit vector,
`tr Q(w) = tr(Q(w)Q(z)Q(z)) = tr(Q(z)Q(w)Q(z)) = −tr Q(w)` (paper, proof of Lemma 5.7). -/
theorem trace_eq_zero [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (hQ : ExactPencil Q)
    (hV : 2 ≤ finrank ℝ V) (w : V) : LinearMap.trace ℝ U (Q w) = 0 := by
  obtain ⟨z, hz, hwz⟩ := exists_unit_inner_eq_zero hV w
  have hzz : Q z * Q z = 1 := by rw [hQ.2 z, hz]; simp
  have hac : Q z * Q w = -(Q w * Q z) :=
    hQ.anticomm_of_inner_eq_zero (by rw [real_inner_comm]; exact hwz)
  have h : LinearMap.trace ℝ U (Q w) = -LinearMap.trace ℝ U (Q w) := by
    calc LinearMap.trace ℝ U (Q w) = LinearMap.trace ℝ U (Q w * Q z * Q z) := by
          rw [mul_assoc, hzz, mul_one]
      _ = LinearMap.trace ℝ U (Q z * (Q w * Q z)) := LinearMap.trace_mul_comm ℝ _ _
      _ = LinearMap.trace ℝ U (-(Q w * Q z) * Q z) := by rw [← mul_assoc, hac]
      _ = -LinearMap.trace ℝ U (Q w) := by rw [neg_mul, map_neg, mul_assoc, hzz, mul_one]
  linarith

/-- **The Hurwitz–Parseval identity for an exact pencil** (paper, proof of Lemma 5.7).
If `dim U = 2m` and `dim V = m + 1` with `m > 0`, then for every `u ∈ U` the gradient
`γ ∈ V` of the quadratic functional `v ↦ ⟪Q(v)u, u⟫` satisfies `‖γ‖² = ‖u‖⁴`.

In the sign splitting `u = x + y` of `J = Q(v₀)` for a unit `v₀`, the map `z ↦ Q(z)x` from
`v₀⊥` onto the negative space is `‖x‖` times an isometry between spaces of dimension `m`, so
`y = Q(z₀)x`, and `γ = (‖x‖² − ‖y‖²)v₀ + 2‖x‖² z₀`. -/
theorem exists_gradient [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (hQ : ExactPencil Q)
    {m : ℕ} (hm : 0 < m) (hU : finrank ℝ U = 2 * m) (hV : finrank ℝ V = m + 1) (u : U) :
    ∃ γ : V, (∀ w, ⟪Q w u, u⟫ = ⟪γ, w⟫) ∧ ‖γ‖ ^ 2 = ‖u‖ ^ 4 := by
  -- a unit generator `v₀`, the involution `J = Q(v₀)` and the complement `Z = v₀⊥`
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq V zero_le_one
  have hv₀0 : v₀ ≠ 0 := by rintro rfl; simp at hv₀
  set J := Q v₀ with hJ
  have hJJu : ∀ w, J (J w) = w := fun w => by rw [hJ, hQ.apply_apply, hv₀]; simp
  have hJJ : J * J = 1 := LinearMap.ext fun w => hJJu w
  have hJs : J.IsSymmetric := hQ.1 v₀
  set Z : Submodule ℝ V := (ℝ ∙ v₀)ᗮ with hZ
  have hZdim : finrank ℝ Z = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
    rw [finrank_span_singleton hv₀0, hV, ← hZ] at h1
    omega
  have hZin : ∀ z ∈ Z, ⟪v₀, z⟫ = 0 := fun z hz =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz
  -- generators orthogonal to `v₀` anticommute with `J`
  have hanti : ∀ z ∈ Z, Q z * J = -(J * Q z) := fun z hz =>
    hQ.anticomm_of_inner_eq_zero (by rw [real_inner_comm]; exact hZin z hz)
  -- both sign spaces have dimension `m`
  set Up := posSpace J with hUp
  set Um := negSpace J with hUm
  obtain ⟨z₁, hz₁Z, hz₁⟩ : ∃ z₁ ∈ Z, ‖z₁‖ = 1 := by
    have : Nontrivial Z := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨z, hz⟩ := exists_norm_eq Z zero_le_one
    exact ⟨z, z.2, by simpa using hz⟩
  have hinj : Function.Injective (Q z₁) := fun a b h => by
    have := congrArg (Q z₁) h
    rwa [hQ.apply_apply, hQ.apply_apply, hz₁, one_pow, one_smul, one_smul] at this
  have hpm : ∀ a ∈ Up, Q z₁ a ∈ Um := fun a ha =>
    map_mem_negSpace_of_anticommute (hanti z₁ hz₁Z) ha
  have hmp : ∀ a ∈ Um, Q z₁ a ∈ Up := fun a ha =>
    map_mem_posSpace_of_anticommute (hanti z₁ hz₁Z) ha
  have h1 : finrank ℝ Up ≤ finrank ℝ Um :=
    LinearMap.finrank_le_finrank_of_injective (f := (Q z₁).restrict hpm)
      (fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)))
  have h2 : finrank ℝ Um ≤ finrank ℝ Up :=
    LinearMap.finrank_le_finrank_of_injective (f := (Q z₁).restrict hmp)
      (fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)))
  have hsum := Submodule.finrank_add_eq_of_isCompl (isCompl_posSpace_negSpace hJJ)
  have hUmdim : finrank ℝ Um = m := by rw [← hUp, ← hUm] at hsum; omega
  -- the sign splitting `u = x + y`
  set x : U := (1 / 2 : ℝ) • (u + J u) with hx
  set y : U := (1 / 2 : ℝ) • (u - J u) with hy
  have hxP : x ∈ Up := by
    rw [mem_posSpace, hx, map_smul, map_add, hJJu, add_comm]
  have hyM : y ∈ Um := by
    rw [mem_negSpace, hy, map_smul, map_sub, hJJu, ← smul_neg, neg_sub]
  have hu : u = x + y := by rw [hx, hy]; module
  have hJu : J u = x - y := by rw [hx, hy]; module
  clear_value x y
  have horth : ∀ a ∈ Up, ∀ b ∈ Um, ⟪a, b⟫ = 0 := fun a ha b hb =>
    Submodule.isOrtho_iff_inner_eq.mp (posSpace_isOrtho_negSpace hJs) a ha b hb
  have hxy : ⟪x, y⟫ = 0 := horth x hxP y hyM
  have hnu : ‖u‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [hu, norm_add_sq_real, hxy]; ring
  -- `y = Q(z₀)x` for some `z₀ ⊥ v₀` (trivially if `x = 0`)
  obtain ⟨z₀, hz₀Z, hz₀in, hz₀n⟩ : ∃ z₀ ∈ Z, (∀ z ∈ Z, ⟪Q z x, y⟫ = ‖x‖ ^ 2 * ⟪z₀, z⟫) ∧
      ‖x‖ ^ 4 * ‖z₀‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    by_cases hx0 : x = 0
    · exact ⟨0, Z.zero_mem, fun z _ => by simp [hx0], by simp [hx0]⟩
    · let L : Z →ₗ[ℝ] Um :=
        { toFun := fun z => ⟨Q z x, map_mem_negSpace_of_anticommute (hanti z z.2) hxP⟩
          map_add' := fun a b => by ext; simp
          map_smul' := fun c a => by ext; simp }
      have hLinj : Function.Injective L := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        have h0 : Q z x = 0 := congrArg Subtype.val hz
        have hn := hQ.norm_apply_sq z x
        rw [h0, norm_zero] at hn
        have hxpos : 0 < ‖x‖ ^ 2 := by positivity
        have : ‖(z : V)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(z : V)‖]
        exact Subtype.ext (by simpa using this)
      have hLsurj : Function.Surjective L :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [hZdim, hUmdim])).mp hLinj
      obtain ⟨z₀, hz₀⟩ := hLsurj ⟨y, hyM⟩
      have hQz₀ : Q z₀ x = y := congrArg Subtype.val hz₀
      refine ⟨z₀, z₀.2, fun z _ => ?_, ?_⟩
      · rw [← hQz₀, hQ.inner_apply_apply, real_inner_comm]; ring
      · rw [← hQz₀, hQ.norm_apply_sq]; ring
  refine ⟨(‖x‖ ^ 2 - ‖y‖ ^ 2) • v₀ + (2 * ‖x‖ ^ 2) • z₀, fun w => ?_, ?_⟩
  · -- split `w = ⟪v₀,w⟫ v₀ + z` with `z ⊥ v₀`
    set z := w - ⟪v₀, w⟫ • v₀ with hzdef
    have hzZ : z ∈ Z := by
      rw [hZ, Submodule.mem_orthogonal_singleton_iff_inner_right, hzdef, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hv₀]
      ring
    have hw : w = ⟪v₀, w⟫ • v₀ + z := by rw [hzdef]; abel
    have hz₀v : ⟪z₀, v₀⟫ = 0 := by rw [real_inner_comm]; exact hZin z₀ hz₀Z
    have hz₀w : ⟪z₀, w⟫ = ⟪z₀, z⟫ := by
      rw [hzdef, inner_sub_right, real_inner_smul_right, hz₀v]; ring
    clear_value z
    have hQzx : Q z x ∈ Um := map_mem_negSpace_of_anticommute (hanti z hzZ) hxP
    have hQzy : Q z y ∈ Up := map_mem_posSpace_of_anticommute (hanti z hzZ) hyM
    have hzu : ⟪Q z u, u⟫ = 2 * (‖x‖ ^ 2 * ⟪z₀, z⟫) := by
      have a1 : ⟪Q z x, x⟫ = 0 := by rw [real_inner_comm]; exact horth x hxP _ hQzx
      have a2 : ⟪Q z y, y⟫ = 0 := horth _ hQzy y hyM
      rw [← hz₀in z hzZ, hu, map_add, inner_add_left, inner_add_right, inner_add_right, a1, a2,
        hQ.inner_swap z y x]
      ring
    have hJuu : ⟪J u, u⟫ = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
      rw [hJu, hu, inner_sub_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      simp only [real_inner_comm y x]
      ring
    calc ⟪Q w u, u⟫ = ⟪v₀, w⟫ * ⟪J u, u⟫ + ⟪Q z u, u⟫ := by
          conv_lhs => rw [hw]
          rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
            real_inner_smul_left]
      _ = _ := by
          rw [hzu, hJuu, inner_add_left, real_inner_smul_left, real_inner_smul_left, hz₀w]
          ring
  · have hz₀v : ⟪v₀, z₀⟫ = 0 := hZin z₀ hz₀Z
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hz₀v, hv₀, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    have : ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
    rw [this, hnu]
    linear_combination 4 * hz₀n

/-- **The Hurwitz–Parseval identity in a basis** (paper, proof of Lemma 5.7): for every
orthonormal basis `(vᵢ)` of `V`, `Σᵢ ⟪Q(vᵢ)u, u⟫² = ‖u‖⁴`. -/
theorem sum_inner_sq [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (hQ : ExactPencil Q)
    {m : ℕ} (hm : 0 < m) (hU : finrank ℝ U = 2 * m) (hV : finrank ℝ V = m + 1)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V) (u : U) :
    ∑ k, ⟪Q (b k) u, u⟫ ^ 2 = ‖u‖ ^ 4 := by
  obtain ⟨γ, hγ, hγn⟩ := hQ.exists_gradient hm hU hV u
  simp_rw [hγ]
  rw [b.sum_sq_inner_left, hγn]

end ExactPencil

end

end CubicRigidity
