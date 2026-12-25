module

public import CubicRigidity.Contracts.Rigidity
public import CubicRigidity.Tools.Banach

/-!
# Block bounds at a maximizer (5.3)

At a unit maximizer `e` of the cubic form, with a frame `e⊥ = U ⊕ V` satisfying the splitting
specification (Lemma 5.1, Lemma 5.2), the three blocks `UUU`, `UVV`, `VVV` of the cubic are
small:
`‖T_UUU‖_× ≤ 2.5δ`, `‖T_UVV‖_× ≤ 2.5δ`, `‖T_VVV‖_× ≤ 1.1δ` (paper, equation (5.3)).

## Method

As in the paper, apply Banach's theorem with constant one (Banach 1938, §3, Hilfssatz 2;
`abs_trilinear_le_of_abs_diag_le`) to the symmetrization
`S(x,y,z) = (T(Ax,y,z) + T(x,Ay,z) + T(x,y,Az))/3` of `T(A·,·,·)`, where `A = T(e,·)`. To work on
all of the ambient space, the three arguments are first projected onto `e⊥`; the diagonal of `S`
is then `T(Ay,y,y)` with `y ⊥ e`, bounded by `δ‖y‖³` by (5.1). On a block, replacing `A`
by its model eigenvalue (`1/2` on `U`, `−1` on `V`) costs `1.26δ` times the block norm, because
`A` preserves `U` and `V`. This gives a self-improving inequality for the best block constant,
which is solved through the infimum of all valid constants (no compactness argument needed).

## Main results

* `CubicRigidity.blocksRule`: the statement `BlocksRule` (5.3).
* `CubicRigidity.Blocks.blockBound_of_step`: a block bound that improves itself by a contraction
  `c ↦ α + βc` holds with the fixed-point constant `α/(1 − β)`.
* `CubicRigidity.Blocks.abs_symmetrized_le`: Banach's bound for the symmetrized slice form.

## References

* S. Banach, *Über homogene Polynome in (L²)*, Studia Math. 7 (1938), §3, Hilfssatz 2.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

namespace Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### A self-improving block bound -/

omit [FiniteDimensional ℝ E] in
/-- **Fixed point of a self-improving block bound.** If some constant bounds the block
`T_{S₁S₂S₃}`, and every nonnegative valid constant `c` yields the valid constant `α + βc` with
`α ≥ 0` and `0 ≤ β < 1`, then `α/(1 − β)` is a valid constant. The proof takes the infimum of
all nonnegative valid constants, which is itself valid and below `α + β·(itself)`. -/
theorem blockBound_of_step (T : SymmetricCubic E) (S₁ S₂ S₃ : Submodule ℝ E) {K₀ α β : ℝ}
    (hK₀ : 0 ≤ K₀) (h₀ : BlockBound T S₁ S₂ S₃ K₀) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hstep : ∀ c, 0 ≤ c → BlockBound T S₁ S₂ S₃ c → BlockBound T S₁ S₂ S₃ (α + β * c)) :
    BlockBound T S₁ S₂ S₃ (α / (1 - β)) := by
  set S : Set ℝ := {c | 0 ≤ c ∧ BlockBound T S₁ S₂ S₃ c} with hS
  have hne : S.Nonempty := ⟨K₀, hK₀, h₀⟩
  have hbdd : BddBelow S := ⟨0, fun c hc => hc.1⟩
  set K := sInf S with hKdef
  have hK0 : 0 ≤ K := le_csInf hne fun c hc => hc.1
  -- The infimum is itself a valid constant.
  have hKvalid : BlockBound T S₁ S₂ S₃ K := by
    intro x hx y hy z hz
    have hm : 0 ≤ ‖x‖ * ‖y‖ * ‖z‖ := by positivity
    rcases hm.lt_or_eq with hm | hm
    · have : |T.apply x y z| / (‖x‖ * ‖y‖ * ‖z‖) ≤ K :=
        le_csInf hne fun c hc => (div_le_iff₀ hm).2 (hc.2 x hx y hy z hz)
      exact (div_le_iff₀ hm).1 this
    · have := h₀ x hx y hy z hz
      rw [← hm, mul_zero] at this ⊢
      exact this
  -- Hence `K ≤ α + βK`, so `K ≤ α/(1 − β)`.
  have hKle : K ≤ α + β * K :=
    csInf_le hbdd ⟨by positivity, hstep K hK0 hKvalid⟩
  have hpos : 0 < 1 - β := by linarith
  have hKfix : K ≤ α / (1 - β) := by
    rw [le_div_iff₀ hpos]; nlinarith
  intro x hx y hy z hz
  have hm : 0 ≤ ‖x‖ * ‖y‖ * ‖z‖ := by positivity
  exact (hKvalid x hx y hy z hz).trans (mul_le_mul_of_nonneg_right hKfix hm)

/-! ### The symmetrized slice form and Banach's bound -/

/-- The trilinear form `(x, y, z) ↦ T(Px, Qy, Rz)` for linear maps `P, Q, R`. -/
def compTrilinear (T : SymmetricCubic E) (P Q R : E →ₗ[ℝ] E) :
    E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  ((T.trilinear.comp P).compl₂ Q).compr₂ (LinearMap.lcomp ℝ ℝ R)

omit [FiniteDimensional ℝ E] in
theorem compTrilinear_apply (T : SymmetricCubic E) (P Q R : E →ₗ[ℝ] E) (x y z : E) :
    compTrilinear T P Q R x y z = T.apply (P x) (Q y) (R z) := rfl

/-- The symmetrization of `T(A·,·,·)` on the projections to `e⊥`:
`S(x,y,z) = (T(Ax',y',z') + T(x',Ay',z') + T(x',y',Az'))/3` with `x' = π x` etc., `π` the
orthogonal projection onto `e⊥` and `A = T(e,·)`. -/
def symmetrized (T : SymmetricCubic E) (e : E) : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  let π : E →ₗ[ℝ] E := ((ℝ ∙ e)ᗮ.starProjection : E →L[ℝ] E)
  let Aπ : E →ₗ[ℝ] E := T.L e ∘ₗ π
  (1 / 3 : ℝ) • (compTrilinear T Aπ π π + compTrilinear T π Aπ π + compTrilinear T π π Aπ)

omit [FiniteDimensional ℝ E] in
theorem symmetrized_apply (T : SymmetricCubic E) (e x y z : E) :
    symmetrized T e x y z =
      (1 / 3 : ℝ) *
        (T.apply (T.L e ((ℝ ∙ e)ᗮ.starProjection x)) ((ℝ ∙ e)ᗮ.starProjection y)
            ((ℝ ∙ e)ᗮ.starProjection z) +
          T.apply ((ℝ ∙ e)ᗮ.starProjection x) (T.L e ((ℝ ∙ e)ᗮ.starProjection y))
            ((ℝ ∙ e)ᗮ.starProjection z) +
          T.apply ((ℝ ∙ e)ᗮ.starProjection x) ((ℝ ∙ e)ᗮ.starProjection y)
            (T.L e ((ℝ ∙ e)ᗮ.starProjection z))) := by
  simp only [symmetrized, LinearMap.smul_apply, LinearMap.add_apply, compTrilinear_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- On vectors of `e⊥` the symmetrized form is `(T(Ax,y,z) + T(x,Ay,z) + T(x,y,Az))/3`. -/
theorem symmetrized_apply_of_orthogonal (T : SymmetricCubic E) {e x y z : E}
    (hx : ⟪e, x⟫ = 0) (hy : ⟪e, y⟫ = 0) (hz : ⟪e, z⟫ = 0) :
    symmetrized T e x y z =
      (1 / 3 : ℝ) * (T.apply (T.L e x) y z + T.apply x (T.L e y) z + T.apply x y (T.L e z)) := by
  have px : (ℝ ∙ e)ᗮ.starProjection x = x :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hx)
  have py : (ℝ ∙ e)ᗮ.starProjection y = y :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hy)
  have pz : (ℝ ∙ e)ᗮ.starProjection z = z :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hz)
  rw [symmetrized_apply, px, py, pz]

/-- **Banach's bound for the symmetrized slice form** (paper, §5.2, first step of (5.3)).
If `|T(Ay,y,y)| ≤ δ` for unit `y ⊥ e`, then `|S(x,y,z)| ≤ δ‖x‖‖y‖‖z‖` for all `x, y, z`, by
Banach's theorem with constant one (Banach 1938, §3, Hilfssatz 2). -/
theorem abs_symmetrized_le (T : SymmetricCubic E) (e : E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiag : ∀ y : E, ⟪e, y⟫ = 0 → ‖y‖ = 1 → |T.apply (T.L e y) y y| ≤ δ) (x y z : E) :
    |symmetrized T e x y z| ≤ δ * ‖x‖ * ‖y‖ * ‖z‖ := by
  apply abs_trilinear_le_of_abs_diag_le
  · intro x y z
    rw [symmetrized_apply, symmetrized_apply]
    set a := (ℝ ∙ e)ᗮ.starProjection x
    set b := (ℝ ∙ e)ᗮ.starProjection y
    set c := (ℝ ∙ e)ᗮ.starProjection z
    linarith [T.apply_swap₁₂ (T.L e a) b c, T.apply_swap₁₂ a (T.L e b) c,
      T.apply_swap₁₂ a b (T.L e c)]
  · intro x y z
    rw [symmetrized_apply, symmetrized_apply]
    set a := (ℝ ∙ e)ᗮ.starProjection x
    set b := (ℝ ∙ e)ᗮ.starProjection y
    set c := (ℝ ∙ e)ᗮ.starProjection z
    linarith [T.apply_swap₂₃ (T.L e a) b c, T.apply_swap₂₃ a (T.L e b) c,
      T.apply_swap₂₃ a b (T.L e c)]
  · intro u
    set w := (ℝ ∙ e)ᗮ.starProjection u with hw
    have hwe : ⟪e, w⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (Submodule.starProjection_apply_mem _ u)
    have hwu : ‖w‖ ≤ ‖u‖ := Submodule.norm_starProjection_apply_le _ u
    -- The diagonal of `S` is `T(Aw,w,w)`.
    have hdiag_eq : symmetrized T e u u u = T.apply (T.L e w) w w := by
      rw [symmetrized_apply, ← hw, T.apply_swap₁₂ w (T.L e w), T.apply_swap₂₃ w w (T.L e w),
        T.apply_swap₁₂ w (T.L e w)]
      ring
    rw [hdiag_eq]
    -- Homogeneity: `|T(Aw,w,w)| ≤ δ‖w‖³ ≤ δ‖u‖³`.
    have hw3 : |T.apply (T.L e w) w w| ≤ δ * ‖w‖ ^ 3 := by
      rcases eq_or_ne w 0 with h0 | h0
      · simp [h0, apply]
      · have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
        set w₁ := ‖w‖⁻¹ • w with hw₁
        have hw₁n : ‖w₁‖ = 1 := by
          rw [hw₁, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
        have hw₁e : ⟪e, w₁⟫ = 0 := by rw [hw₁, inner_smul_right, hwe, mul_zero]
        have hwdec : w = ‖w‖ • w₁ := by
          rw [hw₁, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
        have key : T.apply (T.L e w) w w = ‖w‖ ^ 3 * T.apply (T.L e w₁) w₁ w₁ := by
          conv_lhs => rw [hwdec]
          simp only [map_smul, apply_smul₁, apply_smul₂, apply_smul₃]
          ring
        rw [key, abs_mul, abs_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hdiag w₁ hw₁e hw₁n) (by positivity)
    exact hw3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwu 3) hδ)

/-! ### One improvement step on a block -/

omit [FiniteDimensional ℝ E] in
/-- **One improvement step on a block.** Suppose `A = T(e,·)` acts on each of `S₁, S₂, S₃` as
`lᵢ` up to `ε` (`Ax − lᵢx ∈ Sᵢ`, `‖Ax − lᵢx‖ ≤ ε‖x‖`), and the sum
`T(Ax,y,z) + T(x,Ay,z) + T(x,y,Az)` is at most `3δ‖x‖‖y‖‖z‖` on the block. If `c ≥ 0` bounds the
block, then `|l₁ + l₂ + l₃| |T(x,y,z)| ≤ (3δ + 3εc)‖x‖‖y‖‖z‖` on the block. -/
theorem abs_block_step (T : SymmetricCubic E) (e : E) (S₁ S₂ S₃ : Submodule ℝ E)
    {δ ε c l₁ l₂ l₃ : ℝ} (hc : 0 ≤ c)
    (hsym : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃,
      |T.apply (T.L e x) y z + T.apply x (T.L e y) z + T.apply x y (T.L e z)| ≤
        3 * δ * (‖x‖ * ‖y‖ * ‖z‖))
    (h₁ : ∀ x ∈ S₁, T.L e x - l₁ • x ∈ S₁ ∧ ‖T.L e x - l₁ • x‖ ≤ ε * ‖x‖)
    (h₂ : ∀ x ∈ S₂, T.L e x - l₂ • x ∈ S₂ ∧ ‖T.L e x - l₂ • x‖ ≤ ε * ‖x‖)
    (h₃ : ∀ x ∈ S₃, T.L e x - l₃ • x ∈ S₃ ∧ ‖T.L e x - l₃ • x‖ ≤ ε * ‖x‖)
    (hB : BlockBound T S₁ S₂ S₃ c) :
    ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃,
      |l₁ + l₂ + l₃| * |T.apply x y z| ≤ (3 * δ + 3 * ε * c) * (‖x‖ * ‖y‖ * ‖z‖) := by
  intro x hx y hy z hz
  obtain ⟨m₁, n₁⟩ := h₁ x hx
  obtain ⟨m₂, n₂⟩ := h₂ y hy
  obtain ⟨m₃, n₃⟩ := h₃ z hz
  set w₁ := T.L e x - l₁ • x
  set w₂ := T.L e y - l₂ • y
  set w₃ := T.L e z - l₃ • z
  have d₁ : T.L e x = l₁ • x + w₁ := by simp [w₁]
  have d₂ : T.L e y = l₂ • y + w₂ := by simp [w₂]
  have d₃ : T.L e z = l₃ • z + w₃ := by simp [w₃]
  -- The three error terms, each bounded by the block constant.
  have e₁ : |T.apply w₁ y z| ≤ c * (ε * (‖x‖ * ‖y‖ * ‖z‖)) := by
    refine (hB w₁ m₁ y hy z hz).trans ?_
    have : ‖w₁‖ * ‖y‖ * ‖z‖ ≤ ε * ‖x‖ * ‖y‖ * ‖z‖ := by gcongr
    nlinarith
  have e₂ : |T.apply x w₂ z| ≤ c * (ε * (‖x‖ * ‖y‖ * ‖z‖)) := by
    refine (hB x hx w₂ m₂ z hz).trans ?_
    have : ‖x‖ * ‖w₂‖ * ‖z‖ ≤ ‖x‖ * (ε * ‖y‖) * ‖z‖ := by gcongr
    nlinarith
  have e₃ : |T.apply x y w₃| ≤ c * (ε * (‖x‖ * ‖y‖ * ‖z‖)) := by
    refine (hB x hx y hy w₃ m₃).trans ?_
    have : ‖x‖ * ‖y‖ * ‖w₃‖ ≤ ‖x‖ * ‖y‖ * (ε * ‖z‖) := by gcongr
    nlinarith
  have hsum : T.apply (T.L e x) y z + T.apply x (T.L e y) z + T.apply x y (T.L e z) =
      (l₁ + l₂ + l₃) * T.apply x y z +
        (T.apply w₁ y z + T.apply x w₂ z + T.apply x y w₃) := by
    rw [d₁, d₂, d₃]
    simp only [apply_add₁, apply_add₂, apply_add₃, apply_smul₁, apply_smul₂, apply_smul₃]
    ring
  have hs := hsym x hx y hy z hz
  rw [hsum] at hs
  rw [← abs_mul]
  have tri := abs_sub_abs_le_abs_sub ((l₁ + l₂ + l₃) * T.apply x y z)
    (-(T.apply w₁ y z + T.apply x w₂ z + T.apply x y w₃))
  rw [sub_neg_eq_add, abs_neg] at tri
  have := abs_add_three (T.apply w₁ y z) (T.apply x w₂ z) (T.apply x y w₃)
  nlinarith

end Blocks

open Blocks in
/-- **Equation (5.3)** (paper, §5.2). For every unit maximizer `e` and every frame `e⊥ = U ⊕ V`
satisfying the splitting specification, `‖T_UUU‖_× ≤ 2.5δ`, `‖T_UVV‖_× ≤ 2.5δ` and
`‖T_VVV‖_× ≤ 1.1δ`. Proof: Banach's theorem with constant one (Banach 1938, §3, Hilfssatz 2)
bounds the symmetrization of `T(A·,·,·)` on `e⊥` by `δ`; on each block, replacing `A` by the
multipliers `1/2` on `U` and `−1` on `V` costs `1.26δ` times the block norm, and the resulting
self-improving bound is solved for its fixed point. -/
theorem blocksRule : BlocksRule := by
  intro E _ _ _ T δ e F hstand _hmax hsplit
  obtain ⟨_, _, ha, _, _, hdiag, hU, hV, -⟩ := hsplit
  have hδ0 : 0 ≤ δ := by
    have := abs_nonneg (cubicForm T e - 1); linarith
  have hδ14 : δ ≤ 1 / 14 := hstand.2.2.2
  -- Unit form of the second estimate of (5.1).
  have hdiag1 : ∀ y : E, ⟪e, y⟫ = 0 → ‖y‖ = 1 → |T.apply (T.L e y) y y| ≤ δ := by
    intro y hy hn
    simpa [hn] using hdiag y hy
  -- Banach: the symmetrized sum is at most `3δ‖x‖‖y‖‖z‖` on `e⊥`.
  have hperp : ∀ x : E, x ∈ F.U ⊔ F.V → ⟪e, x⟫ = 0 := by
    intro x hx
    rw [F.sup_eq] at hx
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hx
  have hUe : ∀ x ∈ F.U, ⟪e, x⟫ = 0 := fun x hx => hperp x (Submodule.mem_sup_left hx)
  have hVe : ∀ x ∈ F.V, ⟪e, x⟫ = 0 := fun x hx => hperp x (Submodule.mem_sup_right hx)
  have hsym : ∀ x y z : E, ⟪e, x⟫ = 0 → ⟪e, y⟫ = 0 → ⟪e, z⟫ = 0 →
      |T.apply (T.L e x) y z + T.apply x (T.L e y) z + T.apply x y (T.L e z)| ≤
        3 * δ * (‖x‖ * ‖y‖ * ‖z‖) := by
    intro x y z hx hy hz
    have h := abs_symmetrized_le T e hδ0 hdiag1 x y z
    rw [symmetrized_apply_of_orthogonal T hx hy hz, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
    nlinarith
  -- `A` acts on `U` as `1/2` and on `V` as `−1`, up to `1.26δ`.
  have hUstep : ∀ x ∈ F.U, T.L e x - (1 / 2 : ℝ) • x ∈ F.U ∧
      ‖T.L e x - (1 / 2 : ℝ) • x‖ ≤ 126 / 100 * δ * ‖x‖ := by
    intro x hx
    have h := hU ⟨x, hx⟩
    have hcoe : (((F.AU - (1 / 2 : ℝ) • 1) ⟨x, hx⟩ : F.U) : E) = T.L e x - (1 / 2 : ℝ) • x := by
      simp [F.AU_apply]
    refine ⟨hcoe ▸ ((F.AU - (1 / 2 : ℝ) • 1) ⟨x, hx⟩).2, ?_⟩
    rw [← hcoe]
    simpa using h
  have hVstep : ∀ x ∈ F.V, T.L e x - (-1 : ℝ) • x ∈ F.V ∧
      ‖T.L e x - (-1 : ℝ) • x‖ ≤ 126 / 100 * δ * ‖x‖ := by
    intro x hx
    have h := hV ⟨x, hx⟩
    have hcoe : (((F.AV + 1) ⟨x, hx⟩ : F.V) : E) = T.L e x - (-1 : ℝ) • x := by
      simp [F.AV_apply]
    refine ⟨hcoe ▸ ((F.AV + 1) ⟨x, hx⟩).2, ?_⟩
    rw [← hcoe]
    simpa using h
  -- A starting constant for every block: the supremum of `|T(u,u,u)|` over unit `u`.
  have hstart : ∀ S₁ S₂ S₃ : Submodule ℝ E, BlockBound T S₁ S₂ S₃ (diagSup T) := by
    intro S₁ S₂ S₃ x _ y _ z _
    have := abs_apply_le_diagSup T x y z
    linarith [this, show diagSup T * ‖x‖ * ‖y‖ * ‖z‖ = diagSup T * (‖x‖ * ‖y‖ * ‖z‖) by ring]
  -- Turn one step into a block bound with the fixed-point constant.
  have solve : ∀ (S₁ S₂ S₃ : Submodule ℝ E) (lam : ℝ), 0 < lam →
      (∀ c, 0 ≤ c → BlockBound T S₁ S₂ S₃ c → ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃,
        lam * |T.apply x y z| ≤ (3 * δ + 3 * (126 / 100 * δ) * c) * (‖x‖ * ‖y‖ * ‖z‖)) →
      3 * (126 / 100 * δ) / lam < 1 →
      BlockBound T S₁ S₂ S₃ (3 * δ / lam / (1 - 3 * (126 / 100 * δ) / lam)) := by
    intro S₁ S₂ S₃ lam hlam hst hβ1
    refine blockBound_of_step T S₁ S₂ S₃ (diagSup_nonneg T) (hstart S₁ S₂ S₃) (by positivity)
      (by positivity) hβ1 ?_
    intro c hc hB x hx y hy z hz
    have h := hst c hc hB x hx y hy z hz
    have hm : 0 ≤ ‖x‖ * ‖y‖ * ‖z‖ := by positivity
    calc |T.apply x y z| = lam * |T.apply x y z| / lam := by field_simp
      _ ≤ (3 * δ + 3 * (126 / 100 * δ) * c) * (‖x‖ * ‖y‖ * ‖z‖) / lam := by gcongr
      _ = (3 * δ / lam + 3 * (126 / 100 * δ) / lam * c) * (‖x‖ * ‖y‖ * ‖z‖) := by ring
  have mono : ∀ (S₁ S₂ S₃ : Submodule ℝ E) (c c' : ℝ), c ≤ c' → BlockBound T S₁ S₂ S₃ c →
      BlockBound T S₁ S₂ S₃ c' := by
    intro S₁ S₂ S₃ c c' hcc' hB x hx y hy z hz
    exact (hB x hx y hy z hz).trans (mul_le_mul_of_nonneg_right hcc' (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · -- `UUU`: multipliers `1/2, 1/2, 1/2`.
    refine mono _ _ _ _ _ ?_ (solve F.U F.U F.U (3 / 2) (by norm_num) ?_ ?_)
    · rw [div_le_iff₀ (by nlinarith)]; nlinarith
    · intro c hc hB x hx y hy z hz
      have := abs_block_step T e F.U F.U F.U hc
        (fun x hx y hy z hz => hsym x y z (hUe x hx) (hUe y hy) (hUe z hz))
        hUstep hUstep hUstep hB x hx y hy z hz
      norm_num at this ⊢; linarith
    · nlinarith
  · -- `UVV`: multipliers `1/2, −1, −1`.
    refine mono _ _ _ _ _ ?_ (solve F.U F.V F.V (3 / 2) (by norm_num) ?_ ?_)
    · rw [div_le_iff₀ (by nlinarith)]; nlinarith
    · intro c hc hB x hx y hy z hz
      have := abs_block_step T e F.U F.V F.V hc
        (fun x hx y hy z hz => hsym x y z (hUe x hx) (hVe y hy) (hVe z hz))
        hUstep hVstep hVstep hB x hx y hy z hz
      norm_num at this ⊢; linarith
    · nlinarith
  · -- `VVV`: multipliers `−1, −1, −1`.
    refine mono _ _ _ _ _ ?_ (solve F.V F.V F.V 3 (by norm_num) ?_ ?_)
    · rw [div_le_iff₀ (by nlinarith)]; nlinarith
    · intro c hc hB x hx y hy z hz
      have := abs_block_step T e F.V F.V F.V hc
        (fun x hx y hy z hz => hsym x y z (hVe x hx) (hVe y hy) (hVe z hz))
        hVstep hVstep hVstep hB x hx y hy z hz
      norm_num at this ⊢; linarith
    · nlinarith

end

end CubicRigidity
