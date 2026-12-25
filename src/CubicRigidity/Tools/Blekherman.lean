module

public import ThirteenPlanes.SphereMoments.Energy
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Blekherman's bound for nonnegative quartic forms

A nonnegative quartic form `P` on a real inner product space of dimension `n` satisfies
`P(x₀) ≤ (n(n+1)/2) · 𝔼 P` at every unit vector `x₀`, where `𝔼` is the average over the unit
sphere. This is the case of degree four of G. Blekherman, *Convexity properties of the cone
of nonnegative polynomials*, Discrete Comput. Geom. 32 (2004), Theorem 6.3, quoted in the paper as
Theorem 3.8.

## Main results

* `CubicRigidity.quarticForms V`: the real span of products of four linear forms
  `x ↦ ⟪a₀,x⟫⟪a₁,x⟫⟪a₂,x⟫⟪a₃,x⟫`, i.e. the homogeneous quartic forms on `V`; it contains
  `x ↦ ‖x‖⁴` and `x ↦ ‖T(x,x)‖²` for every symmetric cubic `T`.
* `CubicRigidity.sphereAverage_eq_radau`: the two-node Radau identity
  `𝔼 P = P(x₀)/D + (1 − 1/D) · 𝔼_{y ∈ x₀⊥} P(x₀/√(n+2) + √((n+1)/(n+2)) y)`, `D = n(n+1)/2`.
* `CubicRigidity.apply_le_mul_sphereAverage_of_nonneg` (Theorem 3.8): the bound above.
* `CubicRigidity.norm_squareMap_sq_le_mul_sphereAverage`: its specialization to
  `P(x) = ‖T(x,x)‖²`.

## Method

The Radau identity is checked on one product of four linear forms, using the fourth-moment
formula on the sphere of `V` and on the sphere of the hyperplane `x₀⊥`; odd moments vanish.
The nodes `x₀/√(n+2) + √((n+1)/(n+2)) y` are unit vectors, so nonnegativity of `P` on the unit
sphere makes the second term nonnegative.
-/

open scoped RealInnerProductSpace BigOperators

@[expose] public section

namespace CubicRigidity

open ThirteenPlanes

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sphere average of a nonnegative function on the unit sphere is nonnegative. -/
theorem sphereAverage_nonneg {f : E → ℝ} (hf : ∀ x, ‖x‖ = 1 → 0 ≤ f x) :
    0 ≤ sphereAverage f := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  rw [sphereAverage_eq]
  refine mul_nonneg (inv_nonneg.2 MeasureTheory.measureReal_nonneg) ?_
  refine MeasureTheory.integral_nonneg fun u => hf u ?_
  simp

/-- Third moments vanish: the sphere average of `⟪a,x⟫⟪b,x⟫⟪c,x⟫` is zero. -/
theorem sphereAverage_inner_three [Nontrivial E] (a b c : E) :
    sphereAverage (fun x => ⟪a, x⟫ * ⟪b, x⟫ * ⟪c, x⟫) = 0 := by
  have h := sphereAverage_prod_inner_odd (V := E) 1 ![a, b, c]
  simpa [Fin.prod_univ_succ, mul_assoc] using h

/-- The sphere average of a product of four affine functions `c k + ⟪q k, y⟫`: the constant
term, plus the paired second moments over `m = dim E`, plus the fourth moment over `m(m+2)`. -/
theorem sphereAverage_prod_const_add_inner [Nontrivial E] (c : Fin 4 → ℝ) (q : Fin 4 → E) :
    sphereAverage (fun y => ∏ k, (c k + ⟪q k, y⟫)) =
      c 0 * c 1 * c 2 * c 3 +
        (c 2 * c 3 * ⟪q 0, q 1⟫ + c 1 * c 3 * ⟪q 0, q 2⟫ + c 1 * c 2 * ⟪q 0, q 3⟫ +
          c 0 * c 3 * ⟪q 1, q 2⟫ + c 0 * c 2 * ⟪q 1, q 3⟫ + c 0 * c 1 * ⟪q 2, q 3⟫) /
          Module.finrank ℝ E +
        (⟪q 0, q 1⟫ * ⟪q 2, q 3⟫ + ⟪q 0, q 2⟫ * ⟪q 1, q 3⟫ + ⟪q 0, q 3⟫ * ⟪q 1, q 2⟫) /
          (Module.finrank ℝ E * (Module.finrank ℝ E + 2)) := by
  -- Expand the product into its sixteen monomials.
  have hexp : (fun y => ∏ k, (c k + ⟪q k, y⟫)) = fun y =>
      c 0 * c 1 * c 2 * c 3 +
      c 1 * c 2 * c 3 * ⟪q 0, y⟫ + c 0 * c 2 * c 3 * ⟪q 1, y⟫ +
      c 0 * c 1 * c 3 * ⟪q 2, y⟫ + c 0 * c 1 * c 2 * ⟪q 3, y⟫ +
      c 2 * c 3 * (⟪q 0, y⟫ * ⟪q 1, y⟫) + c 1 * c 3 * (⟪q 0, y⟫ * ⟪q 2, y⟫) +
      c 1 * c 2 * (⟪q 0, y⟫ * ⟪q 3, y⟫) + c 0 * c 3 * (⟪q 1, y⟫ * ⟪q 2, y⟫) +
      c 0 * c 2 * (⟪q 1, y⟫ * ⟪q 3, y⟫) + c 0 * c 1 * (⟪q 2, y⟫ * ⟪q 3, y⟫) +
      c 3 * (⟪q 0, y⟫ * ⟪q 1, y⟫ * ⟪q 2, y⟫) + c 2 * (⟪q 0, y⟫ * ⟪q 1, y⟫ * ⟪q 3, y⟫) +
      c 1 * (⟪q 0, y⟫ * ⟪q 2, y⟫ * ⟪q 3, y⟫) + c 0 * (⟪q 1, y⟫ * ⟪q 2, y⟫ * ⟪q 3, y⟫) +
      1 * (⟪q 0, y⟫ * ⟪q 1, y⟫ * ⟪q 2, y⟫ * ⟪q 3, y⟫) := by
    funext y
    rw [Fin.prod_univ_four]
    ring
  rw [hexp]
  -- Split the average term by term (every term is continuous).
  repeat rw [sphereAverage_add (by fun_prop) (by fun_prop)]
  simp only [sphereAverage_const_mul, sphereAverage_const, sphereAverage_inner_odd,
    sphereAverage_inner_mul_inner, sphereAverage_inner_three, sphereAverage_inner_four]
  ring

end General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- The homogeneous quartic forms on `V`: the real span of the products of four linear forms
`x ↦ ⟪a₀,x⟫⟪a₁,x⟫⟪a₂,x⟫⟪a₃,x⟫`. -/
def quarticForms : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ (Set.range fun a : Fin 4 → V => fun x : V => ∏ k, ⟪a k, x⟫)

omit [FiniteDimensional ℝ V] in
theorem prod_inner_mem_quarticForms (a : Fin 4 → V) :
    (fun x : V => ∏ k, ⟪a k, x⟫) ∈ quarticForms V :=
  Submodule.subset_span ⟨a, rfl⟩

/-- A quartic form given by a coefficient array in an orthonormal basis is a quartic form. -/
theorem quarticForm_mem_quarticForms {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (T : ι → ι → ι → ι → ℝ) : quarticForm e T ∈ quarticForms V := by
  classical
  have h : quarticForm e T =
      ∑ i : Fin 4 → ι, T (i 0) (i 1) (i 2) (i 3) • fun x : V => ∏ k, ⟪e (i k), x⟫ := by
    funext x
    rw [quarticForm_eq_pi, Finset.sum_apply]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (prod_inner_mem_quarticForms fun k => e (i k))

/-- `x ↦ ‖x‖⁴` is a quartic form. -/
theorem norm_pow_four_mem_quarticForms : (fun x : V => ‖x‖ ^ 4) ∈ quarticForms V := by
  let e := stdOrthonormalBasis ℝ V
  have h : (fun x : V => ‖x‖ ^ 4) =
      ∑ a, ∑ b, fun x : V => ∏ k, ⟪(![e a, e a, e b, e b] : Fin 4 → V) k, x⟫ := by
    funext x
    simp only [Finset.sum_apply]
    rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) * (‖x‖ ^ 2) by ring, ← e.sum_sq_inner_right x,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [Fin.prod_univ_four]
    ring
  rw [h]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    prod_inner_mem_quarticForms _

/-- For a symmetric cubic `T`, `x ↦ ‖T(x,x)‖²` is a quartic form. -/
theorem norm_squareMap_sq_mem_quarticForms (T : SymmetricCubic V) :
    (fun x : V => ‖T.squareMap x‖ ^ 2) ∈ quarticForms V := by
  let e := stdOrthonormalBasis ℝ V
  have h : (fun x : V => ‖T.squareMap x‖ ^ 2) = quarticForm e (T.squareArray e) := by
    funext x
    exact SymmetricCubic.norm_squareMap_sq e T x
  rw [h]
  exact quarticForm_mem_quarticForms e _

omit [FiniteDimensional ℝ V] in
/-- Quartic forms are continuous. -/
theorem continuous_of_mem_quarticForms {P : V → ℝ} (hP : P ∈ quarticForms V) : Continuous P := by
  induction hP using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    fun_prop
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul r f _ hf => exact hf.const_smul r

/-- The second Radau node over `x₀`: `x₀/√(n+2) + √((n+1)/(n+2)) y`, `n = dim V`. For a unit
`x₀` and a unit `y ⊥ x₀` it is a unit vector. -/
def radauNode (x₀ y : V) : V :=
  (Real.sqrt ((Module.finrank ℝ V : ℝ) + 2))⁻¹ • x₀ +
    Real.sqrt (((Module.finrank ℝ V : ℝ) + 1) / ((Module.finrank ℝ V : ℝ) + 2)) • y

omit [FiniteDimensional ℝ V] in
theorem continuous_radauNode (x₀ : V) : Continuous (radauNode x₀) := by
  unfold radauNode; fun_prop

omit [FiniteDimensional ℝ V] in
/-- The Radau nodes over a unit `x₀` at unit `y ⊥ x₀` are unit vectors. -/
theorem norm_radauNode {x₀ y : V} (hx₀ : ‖x₀‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x₀, y⟫ = 0) :
    ‖radauNode x₀ y‖ = 1 := by
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hα : (Real.sqrt (n + 2))⁻¹ ^ 2 = 1 / (n + 2) := by
    rw [inv_pow, Real.sq_sqrt (by linarith), one_div]
  have hβ : Real.sqrt ((n + 1) / (n + 2)) ^ 2 = (n + 1) / (n + 2) :=
    Real.sq_sqrt (by positivity)
  have h2 : ‖radauNode x₀ y‖ ^ 2 = 1 := by
    rw [radauNode, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, hxy, hx₀, hy, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, hα, hβ]
    have : n + 2 ≠ 0 := by linarith
    field_simp
    ring
  have h0 := norm_nonneg (radauNode x₀ y)
  nlinarith

/-- **Radau identity on one product of four linear forms.** -/
theorem sphereAverage_prod_inner_eq_radau (a : Fin 4 → V) {x₀ : V} (hx₀ : ‖x₀‖ = 1) :
    sphereAverage (fun x => ∏ k, ⟪a k, x⟫) =
      (∏ k, ⟪a k, x₀⟫) / ((Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 1) / 2) +
        (1 - 1 / ((Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 1) / 2)) *
          sphereAverage (fun y : ↥(ℝ ∙ x₀)ᗮ => ∏ k, ⟪a k, radauNode x₀ (y : V)⟫) := by
  set n : ℝ := (Module.finrank ℝ V : ℝ) with hn_def
  have hx0 : x₀ ≠ 0 := by rintro rfl; simp at hx₀
  have : Nontrivial V := ⟨⟨x₀, 0, hx0⟩⟩
  -- The hyperplane `W = x₀⊥` has dimension `n - 1`.
  have hW : (Module.finrank ℝ ↥(ℝ ∙ x₀)ᗮ : ℝ) = n - 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x₀)
    rw [finrank_span_singleton hx0] at h1
    rw [hn_def, ← h1]; push_cast; ring
  -- Split each `a k` as `u k • x₀ + p k` with `p k ⊥ x₀`.
  set u : Fin 4 → ℝ := fun k => ⟪a k, x₀⟫ with hu
  have hp_mem : ∀ k, a k - u k • x₀ ∈ (ℝ ∙ x₀)ᗮ := fun k => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hx₀, hu, real_inner_comm]
    ring
  set p : Fin 4 → ↥(ℝ ∙ x₀)ᗮ := fun k => ⟨a k - u k • x₀, hp_mem k⟩ with hp
  have hdecomp : ∀ i j, ⟪a i, a j⟫ = u i * u j + ⟪(p i : V), (p j : V)⟫ := by
    intro i j
    simp only [hp]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx₀]
    simp only [hu, real_inner_comm x₀]
    ring
  -- The average over the sphere of `V` (fourth-moment formula).
  have hL : sphereAverage (fun x => ∏ k, ⟪a k, x⟫) =
      (⟪a 0, a 1⟫ * ⟪a 2, a 3⟫ + ⟪a 0, a 2⟫ * ⟪a 1, a 3⟫ + ⟪a 0, a 3⟫ * ⟪a 1, a 2⟫) /
        (n * (n + 2)) := by
    simp only [Fin.prod_univ_four]
    exact sphereAverage_inner_four _ _ _ _
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ ↥(ℝ ∙ x₀)ᗮ) with hW0 | hWpos
  · -- Dimension one: every `p k` vanishes and both sides equal `∏ u k`.
    have : Subsingleton ↥(ℝ ∙ x₀)ᗮ := Module.finrank_zero_iff.mp hW0
    have hp0 : ∀ k, (p k : V) = 0 := fun k => by
      rw [Subsingleton.elim (p k) 0]; rfl
    have hn1 : n = 1 := by
      have h := hW
      rw [hW0] at h
      push_cast at h
      linarith
    rw [hL]
    simp only [hdecomp, hp0, inner_zero_left, Fin.prod_univ_four, hn1]
    ring
  · -- Dimension at least two: the fourth-moment formula on `x₀⊥`.
    have : Nontrivial ↥(ℝ ∙ x₀)ᗮ := Module.nontrivial_of_finrank_pos hWpos
    set α : ℝ := (Real.sqrt (n + 2))⁻¹ with hα_def
    set β : ℝ := Real.sqrt ((n + 1) / (n + 2)) with hβ_def
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hα : α ^ 2 = 1 / (n + 2) := by
      rw [hα_def, inv_pow, Real.sq_sqrt (by linarith), one_div]
    have hβ : β ^ 2 = (n + 1) / (n + 2) := Real.sq_sqrt (by positivity)
    have hα4 : α ^ 4 = (1 / (n + 2)) ^ 2 := by rw [← hα]; ring
    have hβ4 : β ^ 4 = ((n + 1) / (n + 2)) ^ 2 := by rw [← hβ]; ring
    have hfun : (fun y : ↥(ℝ ∙ x₀)ᗮ => ∏ k, ⟪a k, radauNode x₀ (y : V)⟫) =
        fun y => ∏ k, (α * u k + ⟪β • p k, y⟫) := by
      funext y
      refine Finset.prod_congr rfl fun k _ => ?_
      have hy : ⟪x₀, (y : V)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
      rw [radauNode, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, Submodule.coe_inner]
      simp only [hp, inner_sub_left, real_inner_smul_left, hy, hu]
      ring
    rw [hfun, sphereAverage_prod_const_add_inner, hL, hW]
    simp only [real_inner_smul_left, real_inner_smul_right, Submodule.coe_inner, hdecomp,
      Fin.prod_univ_four, Submodule.coe_smul]
    have hn1 : n - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ Module.finrank ℝ ↥(ℝ ∙ x₀)ᗮ := by exact_mod_cast hWpos
      linarith
    ring_nf
    simp only [hα, hβ, hα4, hβ4]
    have : n + 2 ≠ 0 := by linarith
    have : n + 1 ≠ 0 := by linarith
    have : n ≠ 0 := by linarith
    have : -1 + n ≠ 0 := by intro h; apply hn1; linarith
    have : -1 + n ^ 2 ≠ 0 := by
      rw [show -1 + n ^ 2 = (n - 1) * (n + 1) by ring]; exact mul_ne_zero hn1 (by linarith)
    field_simp
    ring

/-- **Radau identity** for quartic forms. With `D = n(n+1)/2` and a unit vector `x₀`,
`𝔼_{S(V)} P = P(x₀)/D + (1 − 1/D) 𝔼_{y ∈ S(x₀⊥)} P(x₀/√(n+2) + √((n+1)/(n+2)) y)`.
This two-node (Gauss–Radau) quadrature is exact on quartics. -/
theorem sphereAverage_eq_radau {P : V → ℝ} (hP : P ∈ quarticForms V) {x₀ : V} (hx₀ : ‖x₀‖ = 1) :
    sphereAverage P =
      P x₀ / ((Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 1) / 2) +
        (1 - 1 / ((Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 1) / 2)) *
          sphereAverage (fun y : ↥(ℝ ∙ x₀)ᗮ => P (radauNode x₀ (y : V))) := by
  -- Both sides are linear in `P`; check them on the spanning products.
  have hnode : Continuous fun y : ↥(ℝ ∙ x₀)ᗮ => radauNode x₀ (y : V) :=
    (continuous_radauNode x₀).comp continuous_subtype_val
  induction hP using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    exact sphereAverage_prod_inner_eq_radau a hx₀
  | zero =>
    have h0 : ∀ (E : Type _) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], sphereAverage (fun _ : E => (0 : ℝ)) = 0 := fun E _ _ _ => by
      simpa using sphereAverage_const_mul (V := E) 0 (fun _ => 0)
    change sphereAverage (fun _ : V => (0 : ℝ)) = 0 / _ + _ *
      sphereAverage (fun _ : ↥(ℝ ∙ x₀)ᗮ => (0 : ℝ))
    rw [h0, h0]
    ring
  | add f g hf hg ihf ihg =>
    have cf := continuous_of_mem_quarticForms hf
    have cg := continuous_of_mem_quarticForms hg
    change sphereAverage (fun x => f x + g x) = (f x₀ + g x₀) / _ + _ *
      sphereAverage (fun y : ↥(ℝ ∙ x₀)ᗮ => f (radauNode x₀ (y : V)) + g (radauNode x₀ (y : V)))
    rw [sphereAverage_add cf cg,
      sphereAverage_add (f := fun y : ↥(ℝ ∙ x₀)ᗮ => f (radauNode x₀ (y : V)))
        (g := fun y : ↥(ℝ ∙ x₀)ᗮ => g (radauNode x₀ (y : V))) (cf.comp hnode) (cg.comp hnode),
      ihf, ihg]
    ring
  | smul r f _ ih =>
    change sphereAverage (fun x => r * f x) = (r * f x₀) / _ + _ *
      sphereAverage (fun y : ↥(ℝ ∙ x₀)ᗮ => r * f (radauNode x₀ (y : V)))
    rw [sphereAverage_const_mul, sphereAverage_const_mul, ih]
    ring

/-- **Blekherman's bound in degree four** (paper Theorem 3.8; G. Blekherman 2004, Theorem 6.3
with `k = 2`). If a quartic form `P` is nonnegative on the unit sphere of `V`, `n = dim V`, then
at every unit vector `x₀`, `P(x₀) ≤ (n(n+1)/2) · 𝔼 P`, where `𝔼` is the sphere average. -/
theorem apply_le_mul_sphereAverage_of_nonneg {P : V → ℝ} (hP : P ∈ quarticForms V)
    (hnonneg : ∀ x, ‖x‖ = 1 → 0 ≤ P x) {x₀ : V} (hx₀ : ‖x₀‖ = 1) :
    P x₀ ≤ (Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 1) / 2 * sphereAverage P := by
  have hx0 : x₀ ≠ 0 := by rintro rfl; simp at hx₀
  have : Nontrivial V := ⟨⟨x₀, 0, hx0⟩⟩
  have hn : (1 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := V)
  set D : ℝ := (Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 1) / 2 with hD_def
  have hD : 1 ≤ D := by rw [hD_def]; nlinarith
  -- The second Radau node is a unit vector, so the second term is nonnegative.
  have hS : 0 ≤ sphereAverage (fun y : ↥(ℝ ∙ x₀)ᗮ => P (radauNode x₀ (y : V))) :=
    sphereAverage_nonneg fun y hy => hnonneg _ (norm_radauNode hx₀ hy
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2))
  have hc : 0 ≤ 1 - 1 / D := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hD
  rw [sphereAverage_eq_radau hP hx₀, ← hD_def, mul_add, mul_div_cancel₀ _ (by linarith : D ≠ 0)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D) (mul_nonneg hc hS)]

/-- Blekherman's bound for the squared length `‖T(x,x)‖²`: for every symmetric cubic `T` and
unit `x₀`, `‖T(x₀,x₀)‖² ≤ (n(n+1)/2) · 𝔼 ‖T(x,x)‖²`. -/
theorem norm_squareMap_sq_le_mul_sphereAverage (T : SymmetricCubic V) {x₀ : V}
    (hx₀ : ‖x₀‖ = 1) :
    ‖T.squareMap x₀‖ ^ 2 ≤ (Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 1) / 2 *
      sphereAverage (fun x => ‖T.squareMap x‖ ^ 2) :=
  apply_le_mul_sphereAverage_of_nonneg (P := fun x => ‖T.squareMap x‖ ^ 2)
    (norm_squareMap_sq_mem_quarticForms T) (fun _ _ => sq_nonneg _) hx₀

end

end CubicRigidity
