module

public import CubicRigidity.Flow.Coarse.FrameBasis

/-!
# Entries of the quartic residual along the maximizer

In the proof of Lemma 6.6 (paper, §6) the entries of `G = F(T) − R` with at least one index
equal to the maximizer `e` are computed in an eigenbasis of the tangent operator `A = T(e,·)`,
where `T(e,e) = a e`:

* `fourDefect_eeee`: `G(e,e,e,e) = a² − 1`;
* `fourDefect_ee_of_eig`: `3 G(e,e,x,y) = (2λλ' + aλ − 1)⟪x,y⟫` for eigenvectors `x, y ⊥ e`
  (so `3 G_eeWW = 2A² + aA − I`);
* `fourDefect_e_of_eig`: `G(e,x,y,z) = ((λ_x + λ_y + λ_z)/3) T(x,y,z)` (the mean eigenvalue
  multiplies each entry of `T` orthogonal to `e`).

From these, in an adapted basis of eigenvectors:

* `sum_sq_fourDefect_ee`: `Σ G(e,e,w,w')² = (1/9) Σ_w (2λ_w² + aλ_w − 1)²`;
* `sum_sq_fourDefect_e_ge`: with eigenvalues within `0.09` of `1/2` on `U` and of `−1` on `V`,
  `0.1681 (L² + 3J²) + 0.8281 K² ≤ Σ G(e,w₁,w₂,w₃)²`, where `L, J, K` are the Frobenius norms
  of the blocks `UUU, UVV, VVV` (the multipliers `0.41, 0.41, 0.91` of the paper);
* `tangent_factor_bound`: the factorization `2λ² + λ − 1 = (2λ − 1)(λ + 1)` bound
  `2.82 ‖A − A₀‖ ≤ ‖2A² + aA − I‖ + |1 − a| (3.61 + ‖A − A₀‖)`.
-/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : SymmetricCubic E}
  {e : E}

/-- `⟪e, T(x,y)⟫ = λ⟪x,y⟫` when `T(e,x) = λx`. -/
theorem inner_e_L_of_eig {x y : E} {l : ℝ} (hx : T.L e x = l • x) :
    ⟪e, T.L x y⟫ = l * ⟪x, y⟫ := by
  have : ⟪e, T.L x y⟫ = ⟪T.L e x, y⟫ := by
    rw [real_inner_comm]
    change T.apply x y e = T.apply e x y
    rw [T.apply_swap₂₃, T.apply_swap₁₂]
  rw [this, hx, real_inner_smul_left]

/-- **`G(e,e,e,e) = a² − 1`** at a unit vector with `T(e,e) = a e`. -/
theorem fourDefect_eeee (he : ‖e‖ = 1) (hsq : T.squareMap e = cubicForm T e • e) :
    fourDefect T e e e e = cubicForm T e ^ 2 - 1 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hL : T.L e e = cubicForm T e • e := hsq
  unfold fourDefect
  rw [hL, real_inner_smul_left, real_inner_smul_right, hee]
  ring

/-- **`3 G(e,e,x,y) = (2λλ' + aλ − 1)⟪x,y⟫`** for eigenvectors `x, y` of `A = T(e,·)`
orthogonal to `e`. -/
theorem fourDefect_ee_of_eig (he : ‖e‖ = 1) (hsq : T.squareMap e = cubicForm T e • e)
    {x y : E} {l l' : ℝ} (hex : ⟪e, x⟫ = 0) (hey : ⟪e, y⟫ = 0) (hx : T.L e x = l • x)
    (hy : T.L e y = l' • y) :
    fourDefect T e e x y = (2 * l * l' + cubicForm T e * l - 1) * ⟪x, y⟫ / 3 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hL : T.L e e = cubicForm T e • e := hsq
  unfold fourDefect
  rw [hL, real_inner_smul_left, inner_e_L_of_eig hx, hx, hy, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hee, hex, hey,
    real_inner_comm y x]
  ring

/-- **The mean eigenvalue multiplies the entries of `T` orthogonal to `e`:**
`G(e,x,y,z) = ((λ_x + λ_y + λ_z)/3) T(x,y,z)` for eigenvectors orthogonal to `e`. -/
theorem fourDefect_e_of_eig {x y z : E} {lx ly lz : ℝ} (hex : ⟪e, x⟫ = 0) (hey : ⟪e, y⟫ = 0)
    (hez : ⟪e, z⟫ = 0) (hx : T.L e x = lx • x) (hy : T.L e y = ly • y)
    (hz : T.L e z = lz • z) :
    fourDefect T e x y z = (lx + ly + lz) / 3 * T.apply x y z := by
  unfold fourDefect
  rw [hx, hy, hz, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hex, hey,
    hez]
  have h1 : ⟪x, T.L y z⟫ = T.apply x y z := by
    rw [real_inner_comm]; change T.apply y z x = _
    rw [T.apply_swap₂₃, T.apply_swap₁₂]
  have h2 : ⟪y, T.L x z⟫ = T.apply x y z := by
    rw [real_inner_comm]; change T.apply x z y = _
    rw [T.apply_swap₂₃]
  have h3 : ⟪z, T.L x y⟫ = T.apply x y z := by
    rw [real_inner_comm]; rfl
  rw [h1, h2, h3]
  ring

/-! ### In an adapted basis of eigenvectors -/

section Frame

variable (F : Frame T e) {κU κV : Type*} [Fintype κU] [Fintype κV] [DecidableEq κU]
  [DecidableEq κV] (bU : OrthonormalBasis κU ℝ F.U) (bV : OrthonormalBasis κV ℝ F.V)
  (lamU : κU → ℝ) (lamV : κV → ℝ)

/-- The eigenvalue attached to each vector of the joint basis of `e⊥`. -/
def frameEig : κU ⊕ κV → ℝ := Sum.elim lamU lamV

variable {F bU bV lamU lamV}

theorem inner_e_frameVec_inr (w : κU ⊕ κV) : ⟪e, frameVec F bU bV (.inr w)⟫ = 0 := by
  rcases w with a | i
  · exact F.inner_e_of_mem_U (bU a).2
  · exact F.inner_e_of_mem_V (bV i).2

theorem L_frameVec_inr (hU : ∀ a, T.L e (bU a) = lamU a • (bU a : E))
    (hV : ∀ i, T.L e (bV i) = lamV i • (bV i : E)) (w : κU ⊕ κV) :
    T.L e (frameVec F bU bV (.inr w)) =
      frameEig lamU lamV w • frameVec F bU bV (.inr w) := by
  rcases w with a | i
  · exact hU a
  · exact hV i

theorem inner_frameVec_inr (he : ‖e‖ = 1) (w w' : κU ⊕ κV) :
    ⟪frameVec F bU bV (.inr w), frameVec F bU bV (.inr w')⟫ = if w = w' then 1 else 0 := by
  rw [orthonormal_iff_ite.mp (orthonormal_frameVec F bU bV he)]
  simp only [Sum.inr.injEq]

/-- `Σ_{w,w'} G(e,e,w,w')² = (1/9) Σ_w (2λ_w² + aλ_w − 1)²`: in an eigenbasis the operator
`3 G_eeWW = 2A² + aA − I` is diagonal. -/
theorem sum_sq_fourDefect_ee (he : ‖e‖ = 1) (hsq : T.squareMap e = cubicForm T e • e)
    (hU : ∀ a, T.L e (bU a) = lamU a • (bU a : E))
    (hV : ∀ i, T.L e (bV i) = lamV i • (bV i : E)) :
    ∑ w, ∑ w', fourDefect T e e (frameVec F bU bV (.inr w)) (frameVec F bU bV (.inr w')) ^ 2 =
      1 / 9 * ∑ w, (2 * frameEig lamU lamV w ^ 2 + cubicForm T e * frameEig lamU lamV w - 1) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [fourDefect_ee_of_eig he hsq (inner_e_frameVec_inr w) (inner_e_frameVec_inr _)
    (L_frameVec_inr hU hV w) (L_frameVec_inr hU hV _), inner_frameVec_inr he]
  rw [Finset.sum_eq_single w (fun w' _ hw' => by rw [if_neg (Ne.symm hw')]; ring)
    (fun h => absurd (Finset.mem_univ w) h)]
  rw [if_pos rfl]
  ring

/-- **The `eWWW` entries** (paper, proof of Lemma 6.6: `L² + 3J² ≤ (1.22β)²`, `K ≤ 0.55β`).
If the eigenvalues lie within `0.09` of `1/2` on `U` and of `−1` on `V`, then
`0.1681 (L² + 3J²) + 0.8281 K² ≤ Σ G(e,w₁,w₂,w₃)²`. -/
theorem sum_sq_fourDefect_e_ge (he : ‖e‖ = 1)
    (hU : ∀ a, T.L e (bU a) = lamU a • (bU a : E))
    (hV : ∀ i, T.L e (bV i) = lamV i • (bV i : E))
    (hlU : ∀ a, |lamU a - 1 / 2| ≤ 9 / 100) (hlV : ∀ i, |lamV i + 1| ≤ 9 / 100) :
    1681 / 10000 * ((∑ a, ∑ b, ∑ c, T.apply (bU a) (bU b) (bU c) ^ 2) +
        3 * ∑ a, ∑ i, ∑ j, T.apply (bU a) (bV i) (bV j) ^ 2) +
      8281 / 10000 * ∑ i, ∑ j, ∑ k, T.apply (bV i) (bV j) (bV k) ^ 2 ≤
    ∑ w₁, ∑ w₂, ∑ w₃, fourDefect T e (frameVec F bU bV (.inr w₁))
      (frameVec F bU bV (.inr w₂)) (frameVec F bU bV (.inr w₃)) ^ 2 := by
  have hmain := sum_sq_ge_of_symm_three
    (fun w₁ w₂ w₃ => fourDefect T e (frameVec F bU bV (.inr w₁)) (frameVec F bU bV (.inr w₂))
      (frameVec F bU bV (.inr w₃)))
    (fun _ _ _ => fourDefect_swap₂₃ _ _ _ _ _) (fun _ _ _ => fourDefect_swap₃₄ _ _ _ _ _)
  refine le_trans ?_ hmain
  have hval : ∀ w₁ w₂ w₃, fourDefect T e (frameVec F bU bV (.inr w₁))
      (frameVec F bU bV (.inr w₂)) (frameVec F bU bV (.inr w₃)) =
      (frameEig lamU lamV w₁ + frameEig lamU lamV w₂ + frameEig lamU lamV w₃) / 3 *
        T.apply (frameVec F bU bV (.inr w₁)) (frameVec F bU bV (.inr w₂))
          (frameVec F bU bV (.inr w₃)) := fun w₁ w₂ w₃ =>
    fourDefect_e_of_eig (inner_e_frameVec_inr w₁) (inner_e_frameVec_inr w₂)
      (inner_e_frameVec_inr w₃) (L_frameVec_inr hU hV w₁) (L_frameVec_inr hU hV w₂)
      (L_frameVec_inr hU hV w₃)
  simp only [hval]
  simp only [frameEig, frameVec, Sum.elim_inl, Sum.elim_inr, mul_pow]
  -- the multipliers on `UUU`, `UVV` and `VVV`
  have mU : ∀ a b c, 1681 / 10000 ≤ ((lamU a + lamU b + lamU c) / 3) ^ 2 := fun a b c => by
    have := hlU a; have := hlU b; have := hlU c
    rw [abs_le] at *
    nlinarith
  have mUV : ∀ a i j, 1681 / 10000 ≤ ((lamU a + lamV i + lamV j) / 3) ^ 2 := fun a i j => by
    have := hlU a; have := hlV i; have := hlV j
    rw [abs_le] at *
    nlinarith
  have mV : ∀ i j k, 8281 / 10000 ≤ ((lamV i + lamV j + lamV k) / 3) ^ 2 := fun i j k => by
    have := hlV i; have := hlV j; have := hlV k
    rw [abs_le] at *
    nlinarith
  have h1 : 1681 / 10000 * ∑ a, ∑ b, ∑ c, T.apply (bU a) (bU b) (bU c) ^ 2 ≤
      ∑ a, ∑ b, ∑ c, ((lamU a + lamU b + lamU c) / 3) ^ 2 *
        T.apply (bU a) (bU b) (bU c) ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum
      fun c _ => mul_le_mul_of_nonneg_right (mU a b c) (sq_nonneg _)
  have h2 : 1681 / 10000 * ∑ a, ∑ i, ∑ j, T.apply (bU a) (bV i) (bV j) ^ 2 ≤
      ∑ a, ∑ i, ∑ j, ((lamU a + lamV i + lamV j) / 3) ^ 2 *
        T.apply (bU a) (bV i) (bV j) ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum
      fun j _ => mul_le_mul_of_nonneg_right (mUV a i j) (sq_nonneg _)
  have h3 : 8281 / 10000 * ∑ i, ∑ j, ∑ k, T.apply (bV i) (bV j) (bV k) ^ 2 ≤
      ∑ i, ∑ j, ∑ k, ((lamV i + lamV j + lamV k) / 3) ^ 2 *
        T.apply (bV i) (bV j) (bV k) ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum
      fun k _ => mul_le_mul_of_nonneg_right (mV i j k) (sq_nonneg _)
  linarith

end Frame

/-! ### The factorization bound for `A − A₀` -/

section Factor

variable {κU κV : Type*} [Fintype κU] [Fintype κV]

/-- **Factorization bound** (paper, proof of Lemma 6.6, `‖A_e − A₀‖ ≤ 0.82 √(α² + ξ²)`).
Let `λ_a` be within `0.09` of `1/2` and `μ_i` within `0.09` of `−1`, with `p/4 + q ≤ 13` for
`p = |κU|`, `q = |κV|`, and let `r(λ) = 2λ² + aλ − 1`. With
`D = √(Σ (λ_a − 1/2)² + Σ (μ_i + 1)²)` and `R = √(Σ r(λ)²)` over all eigenvalues,
`2.82 D ≤ R + |1 − a| (3.61 + D)`: each eigenvalue of `2A² + A − I = (2A − I)(A + I)` lies at
distance at least `2.82` times its distance to `A₀`. -/
theorem tangent_factor_bound (lamU : κU → ℝ) (lamV : κV → ℝ) (a : ℝ)
    (hlU : ∀ i, |lamU i - 1 / 2| ≤ 9 / 100) (hlV : ∀ i, |lamV i + 1| ≤ 9 / 100)
    (hpq : (Fintype.card κU : ℝ) / 4 + Fintype.card κV ≤ 13) :
    282 / 100 * Real.sqrt (∑ i, (lamU i - 1 / 2) ^ 2 + ∑ i, (lamV i + 1) ^ 2) ≤
      Real.sqrt (∑ w, (2 * frameEig lamU lamV w ^ 2 + a * frameEig lamU lamV w - 1) ^ 2) +
        |1 - a| * (361 / 100 +
          Real.sqrt (∑ i, (lamU i - 1 / 2) ^ 2 + ∑ i, (lamV i + 1) ^ 2)) := by
  set l := frameEig lamU lamV
  set l0 : κU ⊕ κV → ℝ := Sum.elim (fun _ => 1 / 2) (fun _ => -1)
  have hD : ∑ i, (lamU i - 1 / 2) ^ 2 + ∑ i, (lamV i + 1) ^ 2 = ∑ w, (l w - l0 w) ^ 2 := by
    simp only [l, l0, frameEig, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_neg_eq_add]
  rw [hD]
  -- `2λ² + λ − 1 = r(λ) + (1 − a)λ`
  have hs := sqrt_sum_sq_add_le (fun w => 2 * l w ^ 2 + a * l w - 1) (fun w => (1 - a) * l w)
  have hl := sqrt_sum_sq_add_le l0 (fun w => l w - l0 w)
  simp only [mul_pow, ← Finset.mul_sum, add_sub_cancel] at hs hl
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at hs
  have hl0 : Real.sqrt (∑ w, l0 w ^ 2) ≤ 361 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    simp only [l0, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    nlinarith
  -- lower bound entrywise
  have hlow : 282 / 100 * Real.sqrt (∑ w, (l w - l0 w) ^ 2) ≤
      Real.sqrt (∑ w, (2 * l w ^ 2 + a * l w - 1 + (1 - a) * l w) ^ 2) := by
    rw [show (282 / 100 : ℝ) = Real.sqrt ((282 / 100) ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hfac : 2 * l w ^ 2 + a * l w - 1 + (1 - a) * l w = (2 * l w - 1) * (l w + 1) := by ring
    rw [hfac]
    rcases w with i | i
    · have := hlU i
      simp only [l, l0, frameEig, Sum.elim_inl] at *
      rw [abs_le] at this
      have h1 : (141 / 100) ^ 2 ≤ (lamU i + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (lamU i - 1 / 2))]
    · have := hlV i
      simp only [l, l0, frameEig, Sum.elim_inr] at *
      rw [abs_le] at this
      have h1 : (282 / 100) ^ 2 ≤ (2 * lamV i - 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (lamV i - -1))]
  have habs : 0 ≤ |1 - a| := abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hl habs, mul_le_mul_of_nonneg_left hl0 habs]

end Factor

end

end CubicRigidity
