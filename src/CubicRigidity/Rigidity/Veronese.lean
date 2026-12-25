module

public import CubicRigidity.Rigidity.Spine
public import CubicRigidity.Floor.Classification
public import CubicRigidity.Tools.Hurwitz

/-!
# The splitting at a maximum of a Cartan cubic

The equality case `δ = 0` of the splitting chain (paper, Remark 5.8). Let `C` lie in the
Cartan orbit and let `e` be a unit maximizer of `f_C`. Then the frame `e⊥ = U ⊕ V` produced by
Lemma 5.1 satisfies:

* `f_C(e) = 1` and `C(e,e) = e`;
* `A = C(e,·)` is exactly `1/2` on `U` and `−1` on `V`;
* `dim U = 2m`, `dim V = m + 1` with `m ∈ {1, 2, 4, 8}`;
* the second derivative at `e` of the restriction of `f_C` to the unit sphere is `6A − 3I` on
  `e⊥`: it vanishes on `U` and equals `−9` on `V` (along great circles through `e`);
* for every unit `v₀ ∈ V`, the projected product `(z, x) ↦ π₋ P(z) x` of Lemma 5.5, on
  `v₀⊥ ∩ V` times the positive sign space of `P(v₀)`, multiplies lengths exactly and is the
  product of `ℝ`, `ℂ`, `ℍ` or the octonions up to three linear isometries (Hurwitz's theorem).

## Main results

* `CubicRigidity.hasDerivAt_deriv_cubicForm_circle`: along `t ↦ cos t e + sin t y` the second
  derivative of `f_T` at `t = 0` is `6 T(e,y,y) − 3 f_T(e)`.
* `CubicRigidity.veronese_splitting`: the statement of the remark for `C ∈ orbit E`.

## References

* Tkachev (2019), arXiv:1901.02765v3, proof of Proposition 3.5, (49): the splitting at an idempotent.
* Fox and Tkachev (2026), arXiv:2611.41364v1, Theorems A and B(i)–(ii): the maximum sets and
  their tangent spaces
  (commentary in the paper, not formalized here).
* Hurwitz (1898): the classification of length-multiplying products, used through
  `CubicRigidity.hurwitz_isotopy`.
-/

@[expose] public section

open scoped RealInnerProductSpace Quaternion ThirteenPlanes.MarkedPlane.NativeOctonionEuclidean
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.MarkedPlane

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The second derivative along a great circle -/

omit [FiniteDimensional ℝ E] in
/-- Expansion of the cubic form on a combination of two vectors. -/
theorem cubicForm_smul_add_smul (T : SymmetricCubic E) (p q : ℝ) (e y : E) :
    cubicForm T (p • e + q • y) =
      p ^ 3 * cubicForm T e + 3 * p ^ 2 * q * T.apply e e y +
        3 * p * q ^ 2 * T.apply e y y + q ^ 3 * cubicForm T y := by
  have h1 : T.apply e y e = T.apply e e y := T.apply_swap₂₃ _ _ _
  have h2 : T.apply y e e = T.apply e e y := (T.apply_swap₁₂ _ _ _).trans h1
  have h3 : T.apply y e y = T.apply e y y := T.apply_swap₁₂ _ _ _
  have h4 : T.apply y y e = T.apply e y y := (T.apply_swap₂₃ _ _ _).trans h3
  simp only [cubicForm, apply_add₁, apply_add₂, apply_add₃, apply_smul₁, apply_smul₂,
    apply_smul₃, h1, h2, h3, h4]
  ring

omit [FiniteDimensional ℝ E] in
/-- **The sphere Hessian along a great circle** (paper, Remark 5.8, the formula
`6A − 3I`). For vectors `e, y` let `g(t) = f_T(cos t · e + sin t · y)`. Then the second
derivative of `g` at `t = 0` is `6 T(e,y,y) − 3 f_T(e)`. For a unit `e` and a unit `y ⊥ e` the
curve is the great circle through `e` in direction `y`, so this is the second derivative at `e` of
the restriction of `f_T` to the unit sphere, `⟪(6A − 3a I) y, y⟫` with `A = T(e,·)`,
`a = f_T(e)`. -/
theorem hasDerivAt_deriv_cubicForm_circle (T : SymmetricCubic E) (e y : E) :
    HasDerivAt (deriv fun t : ℝ => cubicForm T (Real.cos t • e + Real.sin t • y))
      (6 * T.apply e y y - 3 * cubicForm T e) 0 := by
  set a := cubicForm T e
  set b := T.apply e e y
  set c := T.apply e y y
  set d := cubicForm T y
  have hg : (fun t : ℝ => cubicForm T (Real.cos t • e + Real.sin t • y)) = fun t =>
      a * Real.cos t ^ 3 + 3 * b * (Real.cos t ^ 2 * Real.sin t) +
        3 * c * (Real.cos t * Real.sin t ^ 2) + d * Real.sin t ^ 3 := by
    funext t
    rw [cubicForm_smul_add_smul]
    ring
  -- first derivative, written as a polynomial in `cos t`, `sin t`
  let g' : ℝ → ℝ := fun t =>
    -3 * a * (Real.cos t ^ 2 * Real.sin t) +
      3 * b * (Real.cos t ^ 3 - 2 * (Real.cos t * Real.sin t ^ 2)) +
      3 * c * (2 * (Real.cos t ^ 2 * Real.sin t) - Real.sin t ^ 3) +
      3 * d * (Real.sin t ^ 2 * Real.cos t)
  have hd1 : ∀ t, HasDerivAt (fun t : ℝ => a * Real.cos t ^ 3 + 3 * b * (Real.cos t ^ 2 * Real.sin t) +
        3 * c * (Real.cos t * Real.sin t ^ 2) + d * Real.sin t ^ 3) (g' t) t := by
    intro t
    have hc := Real.hasDerivAt_cos t
    have hs := Real.hasDerivAt_sin t
    have := ((((hc.pow 3).const_mul a).add (((hc.pow 2).mul hs).const_mul (3 * b))).add
      ((hc.mul (hs.pow 2)).const_mul (3 * c))).add ((hs.pow 3).const_mul d)
    convert this using 1
    simp only [g', Pi.pow_apply]
    push_cast
    ring
  have hderiv : deriv (fun t : ℝ => cubicForm T (Real.cos t • e + Real.sin t • y)) = g' := by
    rw [hg]
    funext t
    exact (hd1 t).deriv
  rw [hderiv]
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  have := ((((((hc.pow 2).mul hs).const_mul (-3 * a)).add
    (((hc.pow 3).sub (((hc.mul (hs.pow 2))).const_mul 2)).const_mul (3 * b))).add
    (((((hc.pow 2).mul hs).const_mul 2).sub (hs.pow 3)).const_mul (3 * c))).add
    (((hs.pow 2).mul hc).const_mul (3 * d)))
  convert this using 1
  simp only [Pi.pow_apply, Real.cos_zero, Real.sin_zero]
  push_cast
  ring

/-! ### The exact splitting at a maximum -/

/-- **The splitting at a maximum of a Cartan cubic** (paper, Remark 5.8). Let `C` lie in
the Cartan orbit and `e` be a unit maximizer of `f_C`. There are a frame `e⊥ = U ⊕ V` and
`m ∈ {1, 2, 4, 8}` such that:

* `dim U = 2m`, `dim V = m + 1` (Lemma 5.5 with `δ = 0`);
* `a = f_C(e) = 1` and `C(e,e) = e` (Lemma 5.1 with `δ = 0`);
* `A = C(e,·)` is `1/2` on `U` and `−1` on `V`;
* the sphere Hessian `6A − 3I` vanishes on `U` and is `−9` on `V`, both as the quadratic form
  `6⟪Ay, y⟫ − 3‖y‖²` and as the second derivative along every great circle through `e` with
  unit direction in `U` or `V`;
* for every unit `v₀ ∈ V`, with `J = sign P(v₀)` for the pencil `P` of Lemma 5.4, the projected
  product `ν(z, x) = π₋ P(z) x` from `v₀⊥ ∩ V` times the `+1` space of `J` to the `−1` space of
  `J` (all three of dimension `m`) satisfies `‖ν(z, x)‖ = ‖z‖ ‖x‖`, and is carried by three
  linear isometries to the product of `ℝ`, `ℂ`, `ℍ` or the octonions, according to `m`
  (Hurwitz's theorem). -/
theorem veronese_splitting {C : SymmetricCubic E} (hC : C ∈ orbit E) {e : E}
    (he : UnitMax C e) :
    ∃ (F : Frame C e) (m : ℕ), (m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8) ∧
      finrank ℝ F.U = 2 * m ∧ finrank ℝ F.V = m + 1 ∧
      cubicForm C e = 1 ∧ C.squareMap e = e ∧
      (∀ u ∈ F.U, C.L e u = (1 / 2 : ℝ) • u) ∧
      (∀ v ∈ F.V, C.L e v = -v) ∧
      (∀ u ∈ F.U, 6 * ⟪C.L e u, u⟫ - 3 * ‖u‖ ^ 2 = 0) ∧
      (∀ v ∈ F.V, 6 * ⟪C.L e v, v⟫ - 3 * ‖v‖ ^ 2 = -9 * ‖v‖ ^ 2) ∧
      (∀ u ∈ F.U, ‖u‖ = 1 →
        HasDerivAt (deriv fun t : ℝ => cubicForm C (Real.cos t • e + Real.sin t • u)) 0 0) ∧
      (∀ v ∈ F.V, ‖v‖ = 1 →
        HasDerivAt (deriv fun t : ℝ => cubicForm C (Real.cos t • e + Real.sin t • v)) (-9) 0) ∧
      ∀ v₀ : F.V, ‖v₀‖ = 1 →
        finrank ℝ (posSpace (signOp (F.pencil v₀))) = m ∧
        finrank ℝ (negSpace (signOp (F.pencil v₀))) = m ∧
        finrank ℝ (ℝ ∙ v₀)ᗮ = m ∧
        ∃ ν : (ℝ ∙ v₀)ᗮ →ₗ[ℝ] posSpace (signOp (F.pencil v₀)) →ₗ[ℝ]
            negSpace (signOp (F.pencil v₀)),
          (∀ z x, (ν z x : F.U) =
            (negSpace (signOp (F.pencil v₀))).starProjection (F.pencil (z : F.V) (x : F.U))) ∧
          (∀ z x, ‖ν z x‖ = ‖z‖ * ‖x‖) ∧
          ((m = 1 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℝ => a * b))) ∨
            (m = 2 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℂ => a * b))) ∨
            (m = 4 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℍ[ℝ] => a * b))) ∨
            (m = 8 ∧ Nonempty (HurwitzIsotopy ν AlbertSequential.octonionMul))) := by
  -- the standing hypotheses hold with `δ = 0`
  have hn : allowed (finrank ℝ E) := allowed_of_mem_orbit hC
  have h4 : 4 ≤ finrank ℝ E := by
    rcases hn with h | h | h | h <;> omega
  have hS : Standing C 0 :=
    ⟨h4, norm_sq_of_mem_orbit hC, (deviation_of_mem_orbit hC).le, by norm_num⟩
  obtain ⟨-, hall⟩ := spineRule E C 0 hS
  obtain ⟨F, hsplit, -, -, -, hprod⟩ := hall e he
  obtain ⟨hsq, -, ha, -, -, -, hU, hV, -⟩ := hsplit
  obtain ⟨m, hm0, hUd, hVd, -, hm, -, hprodv⟩ := hprod
  -- Lemma 5.1 with `δ = 0`: `a = 1` and exact eigenvalues
  have ha1 : cubicForm C e = 1 := by
    have h0 : |cubicForm C e - 1| ≤ 0 := by simpa using ha
    linarith [abs_nonpos_iff.mp h0]
  have hUe : ∀ u ∈ F.U, C.L e u = (1 / 2 : ℝ) • u := by
    intro u hu
    have h0 : (F.AU - (1 / 2 : ℝ) • 1) ⟨u, hu⟩ = 0 :=
      norm_le_zero_iff.mp (by simpa using hU ⟨u, hu⟩)
    have h1 := congrArg (fun w : F.U => (w : E)) h0
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Submodule.coe_sub, Submodule.coe_smul, Frame.AU_apply, ZeroMemClass.coe_zero] at h1
    exact sub_eq_zero.mp h1
  have hVe : ∀ v ∈ F.V, C.L e v = -v := by
    intro v hv
    have h0 : (F.AV + 1) ⟨v, hv⟩ = 0 :=
      norm_le_zero_iff.mp (by simpa using hV ⟨v, hv⟩)
    have h1 := congrArg (fun w : F.V => (w : E)) h0
    simp only [LinearMap.add_apply, one_apply_eq_self, Submodule.coe_add, Frame.AV_apply,
      ZeroMemClass.coe_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hUq : ∀ u ∈ F.U, 6 * ⟪C.L e u, u⟫ - 3 * ‖u‖ ^ 2 = 0 := by
    intro u hu
    rw [hUe u hu, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hVq : ∀ v ∈ F.V, 6 * ⟪C.L e v, v⟫ - 3 * ‖v‖ ^ 2 = -9 * ‖v‖ ^ 2 := by
    intro v hv
    rw [hVe v hv, inner_neg_left, real_inner_self_eq_norm_sq]
    ring
  refine ⟨F, m, hm, hUd, hVd, ha1, by rw [hsq, ha1, one_smul], hUe, hVe, hUq, hVq, ?_, ?_, ?_⟩
  · -- the sphere Hessian vanishes along `U`
    intro u hu hu1
    have h := hasDerivAt_deriv_cubicForm_circle C e u
    have hq := hUq u hu
    rw [hu1] at hq
    convert h using 1
    change (0 : ℝ) = 6 * ⟪C.L e u, u⟫ - 3 * cubicForm C e
    rw [ha1]
    linarith
  · -- the sphere Hessian is `−9` along `V`
    intro v hv hv1
    have h := hasDerivAt_deriv_cubicForm_circle C e v
    have hq := hVq v hv
    rw [hv1] at hq
    convert h using 1
    change (-9 : ℝ) = 6 * ⟪C.L e v, v⟫ - 3 * cubicForm C e
    rw [ha1]
    linarith
  · -- the projected product of Lemma 5.5 is exact, hence Hurwitz
    intro v₀ hv₀
    obtain ⟨h1, h2, h3, hz⟩ := hprodv v₀ hv₀
    set J := signOp (F.pencil v₀)
    refine ⟨h1, h2, h3, ?_⟩
    let ν : (ℝ ∙ v₀)ᗮ →ₗ[ℝ] posSpace J →ₗ[ℝ] negSpace J :=
      LinearMap.mk₂ ℝ
        (fun z x => (negSpace J).orthogonalProjectionOnto (F.pencil (z : F.V) (x : F.U)))
        (fun z z' x => by simp) (fun c z x => by simp) (fun z x x' => by simp)
        (fun c z x => by simp)
    have hν_coe : ∀ z x, (ν z x : F.U) =
        (negSpace J).starProjection (F.pencil (z : F.V) (x : F.U)) := by
      intro z x
      rw [Submodule.starProjection_apply]
      rfl
    have hν : ∀ z x, ‖ν z x‖ = ‖z‖ * ‖x‖ := by
      intro z x
      obtain ⟨⟨hlo, hhi⟩, -⟩ := hz (z : F.V) (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        z.property) (x : F.U) x.property
      have hsq' : ‖ν z x‖ ^ 2 = (‖z‖ * ‖x‖) ^ 2 := by
        have hn' : ‖ν z x‖ = ‖(negSpace J).starProjection (F.pencil (z : F.V) (x : F.U))‖ := by
          rw [← hν_coe]
          rfl
        rw [hn', mul_pow]
        simp only [mul_zero, zero_div, sub_zero, one_mul, add_zero] at hlo hhi
        exact le_antisymm hhi hlo
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq'
    exact ⟨ν, hν_coe, hν, (hurwitz_isotopy ν hν hm0 h3 h1 h2).2⟩

end

end CubicRigidity
