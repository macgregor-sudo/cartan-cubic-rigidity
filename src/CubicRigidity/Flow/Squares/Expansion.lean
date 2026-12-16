module

public import CubicRigidity.Flow.Squares.Gradient

/-!
# Expansion of the residual and the pairing with the sphere gradient

The residual `E(Y)` of `CubicRigidity.residual` is a polynomial of degree two in the cubic `Y`.
Its expansion at a cubic `C` reads

`E(C + Y) = E(C) + D_C Y + Q(Y)`,

with `D_C` linear in `Y` and `Q(Y) = (F(Y), M(Y)/√6, 0)` quadratic. This file proves the expansion,
the bound `‖Q(Y)‖ ≤ √(7/6) ‖Y‖²` (both `F(Y)` and `M(Y)` have coefficient norm at most `‖Y‖²`;
paper, proof of Lemma 6.8), and the pairing identity `⟪∇_S X(T), w⟫ = 2⟪E(T), D_T w⟫` for
every tangent direction `w ⊥ T` (paper, proof of Lemma 6.8).

## Main results

* `residual_add`: `E(C + Y) = E(C) + D_C Y + Q(Y)`.
* `residualQuad_smul`: `Q(tY) = t² Q(Y)`.
* `norm_residualQuad_sq_le`, `norm_residualQuad_le`: `‖Q(Y)‖² ≤ (7/6)‖Y‖⁴`, `‖Q(Y)‖ ≤ √(7/6)‖Y‖²`.
* `inner_sphereGradX_eq`: `⟪∇_S X(T), w⟫ = 2⟪E(T), D_T w⟫` for `⟪T, w⟫ = 0`.
-/

@[expose] public section

open scoped RealInnerProductSpace BigOperators

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.Quartic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)

/-- Close an equation of finite sums whose summands agree by `ring`, descending through
nested `Finset.sum_congr`. -/
syntax "sum_ring" : tactic
macro_rules
  | `(tactic| sum_ring) =>
    `(tactic| first | ring1 | (refine Finset.sum_congr rfl fun _ _ => ?_; sum_ring))

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem coefficient_add' (C Y : SymmetricCubic V) (i j k : ι) :
    (C + Y).coefficient e i j k = C.coefficient e i j k + Y.coefficient e i j k := by
  simp [coefficient, apply, inner_add_left]

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem coefficient_smul' (t : ℝ) (Y : SymmetricCubic V) (i j k : ι) :
    (t • Y).coefficient e i j k = t * Y.coefficient e i j k := by
  simp [coefficient, apply, real_inner_smul_left]

/-! ### Definitions -/

/-- The polarization of `F`: `F(C + Y) = F(C) + responseBilin C Y + F(Y)`. -/
def responseBilin (C Y : SymmetricCubic V) (a b c d : ι) : ℝ :=
  (∑ m, (C.coefficient e a b m * Y.coefficient e c d m +
    Y.coefficient e a b m * C.coefficient e c d m +
    C.coefficient e a c m * Y.coefficient e b d m +
    Y.coefficient e a c m * C.coefficient e b d m +
    C.coefficient e a d m * Y.coefficient e b c m +
    Y.coefficient e a d m * C.coefficient e b c m)) / 3

/-- The polarization of `M`: `M(C + Y) = M(C) + mBilin C Y + M(Y)`. -/
def mBilin (C Y : SymmetricCubic V) (i j : ι) : ℝ :=
  ∑ k, ∑ l, (C.coefficient e i k l * Y.coefficient e j k l +
    Y.coefficient e i k l * C.coefficient e j k l)

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem responseBilin_add (C Y Z : SymmetricCubic V) (a b c d : ι) :
    responseBilin e C (Y + Z) a b c d =
      responseBilin e C Y a b c d + responseBilin e C Z a b c d := by
  simp only [responseBilin, coefficient_add']
  rw [← add_div, ← Finset.sum_add_distrib]; congr 1; sum_ring

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem responseBilin_smul (C Y : SymmetricCubic V) (t : ℝ) (a b c d : ι) :
    responseBilin e C (t • Y) a b c d = t * responseBilin e C Y a b c d := by
  simp only [responseBilin, coefficient_smul']
  rw [mul_div_assoc', Finset.mul_sum]; congr 1; sum_ring

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem mBilin_add (C Y Z : SymmetricCubic V) (i j : ι) :
    mBilin e C (Y + Z) i j = mBilin e C Y i j + mBilin e C Z i j := by
  simp only [mBilin, coefficient_add', ← Finset.sum_add_distrib]; sum_ring

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem mBilin_smul (C Y : SymmetricCubic V) (t : ℝ) (i j : ι) :
    mBilin e C (t • Y) i j = t * mBilin e C Y i j := by
  simp only [mBilin, coefficient_smul', Finset.mul_sum]; sum_ring

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem trVec_add' (Y Z : SymmetricCubic V) (i : ι) :
    trVec ((Y + Z).coefficient e) i = trVec (Y.coefficient e) i + trVec (Z.coefficient e) i := by
  simp only [trVec, coefficient_add', Finset.sum_add_distrib]

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem trVec_smul' (t : ℝ) (Y : SymmetricCubic V) (i : ι) :
    trVec ((t • Y).coefficient e) i = t * trVec (Y.coefficient e) i := by
  simp only [trVec, coefficient_smul', Finset.mul_sum]

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem responseArray_add (C Y : SymmetricCubic V) (a b c d : ι) :
    responseArray e (C + Y) a b c d =
      responseArray e C a b c d + responseBilin e C Y a b c d + responseArray e Y a b c d := by
  simp only [responseArray, responseBilin, sq4, coefficient_add']
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; sum_ring

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem responseArray_smul (t : ℝ) (Y : SymmetricCubic V) (a b c d : ι) :
    responseArray e (t • Y) a b c d = t ^ 2 * responseArray e Y a b c d := by
  simp only [responseArray, sq4, coefficient_smul']
  rw [mul_div_assoc', Finset.mul_sum]; congr 1; sum_ring

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem mMat_add (C Y : SymmetricCubic V) (i j : ι) :
    mMat ((C + Y).coefficient e) i j =
      mMat (C.coefficient e) i j + mBilin e C Y i j + mMat (Y.coefficient e) i j := by
  simp only [mMat, mBilin, coefficient_add', ← Finset.sum_add_distrib]; sum_ring

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem mMat_smul (t : ℝ) (Y : SymmetricCubic V) (i j : ι) :
    mMat ((t • Y).coefficient e) i j = t ^ 2 * mMat (Y.coefficient e) i j := by
  simp only [mMat, coefficient_smul', Finset.mul_sum]; sum_ring

/-- Coordinates of the derivative `D_C Y` of the residual at `C`. -/
def residualDerivCoord (C Y : SymmetricCubic V) : ResidualIndex ι → ℝ
  | .inl p => responseBilin e C Y p.1 p.2.1 p.2.2.1 p.2.2.2
  | .inr (.inl p) => mBilin e C Y p.1 p.2 / Real.sqrt 6
  | .inr (.inr i) => Real.sqrt (2 / 3) * trVec (Y.coefficient e) i

/-- The derivative `D_C` of the residual at `C`, a linear map in the direction `Y`. -/
def residualDeriv (C : SymmetricCubic V) : SymmetricCubic V →ₗ[ℝ] ResidualSpace ι where
  toFun Y := WithLp.toLp 2 (residualDerivCoord e C Y)
  map_add' Y Z := by
    ext s
    rcases s with p | p | i <;>
      simp only [residualDerivCoord, responseBilin_add, mBilin_add, trVec_add', PiLp.add_apply] <;>
      ring
  map_smul' t Y := by
    ext s
    rcases s with p | p | i <;>
      simp only [residualDerivCoord, responseBilin_smul, mBilin_smul, trVec_smul',
        PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
      ring

/-- Coordinates of the quadratic part `Q(Y) = (F(Y), M(Y)/√6, 0)`. -/
def residualQuadCoord (Y : SymmetricCubic V) : ResidualIndex ι → ℝ
  | .inl p => responseArray e Y p.1 p.2.1 p.2.2.1 p.2.2.2
  | .inr (.inl p) => mMat (Y.coefficient e) p.1 p.2 / Real.sqrt 6
  | .inr (.inr _) => 0

/-- The quadratic part `Q(Y) = (F(Y), M(Y)/√6, 0)` of the residual. -/
def residualQuad (Y : SymmetricCubic V) : ResidualSpace ι := WithLp.toLp 2 (residualQuadCoord e Y)

/-! ### The expansion -/

omit [FiniteDimensional ℝ V] in
/-- **Expansion of the residual**: `E(C + Y) = E(C) + D_C Y + Q(Y)`, with `D_C` linear
(`residualDeriv`) and `Q` quadratic (`residualQuad`). -/
theorem residual_add (C Y : SymmetricCubic V) :
    residual e (C + Y) = residual e C + residualDeriv e C Y + residualQuad e Y := by
  ext s
  rcases s with p | p | i <;>
    simp only [residual, residualDeriv, residualQuad, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, PiLp.add_apply, residualCoord, residualDerivCoord, residualQuadCoord,
      responseArray_add, mMat_add, trVec_add'] <;> ring

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
/-- `Q` is homogeneous of degree two. -/
theorem residualQuad_smul (t : ℝ) (Y : SymmetricCubic V) :
    residualQuad e (t • Y) = t ^ 2 • residualQuad e Y := by
  ext s
  rcases s with p | p | i <;>
    simp only [residualQuad, residualQuadCoord, responseArray_smul, mMat_smul, PiLp.toLp_apply,
      PiLp.smul_apply, smul_eq_mul, mul_zero]
  ring

/-! ### The bound on the quadratic part -/

omit [DecidableEq ι] in
/-- Cauchy–Schwarz for the coefficient pairing of quartic arrays. -/
theorem qinner_sq_le (A B : ι → ι → ι → ι → ℝ) : qinner A B ^ 2 ≤ qinner A A * qinner B B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι × ι × ι))
    (fun p => A p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p => B p.1 p.2.1 p.2.2.1 p.2.2.2)
  simp only [Fintype.sum_prod_type] at h
  simpa only [qinner, sq] using h

omit [DecidableEq ι] in
/-- The Gram bound `‖M(Y)‖² ≤ ‖Y‖⁴` for the double contraction of a cubic array. -/
theorem minner_mMat_le (c : ι → ι → ι → ℝ) : minner (mMat c) (mMat c) ≤ strength c ^ 2 := by
  set r : ι → ℝ := fun i => ∑ k, ∑ l, c i k l * c i k l
  have hr : ∀ i j, mMat c i j * mMat c i j ≤ r i * r j := by
    intro i j
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun p => c i p.1 p.2) (fun p => c j p.1 p.2)
    simp only [Fintype.sum_prod_type] at h
    simpa only [mMat, r, sq] using h
  calc minner (mMat c) (mMat c) ≤ ∑ i, ∑ j, r i * r j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hr i j
    _ = (∑ i, r i) * (∑ j, r j) := by rw [Finset.sum_mul_sum]
    _ = strength c ^ 2 := by rw [sq]; rfl

omit [DecidableEq ι] in
/-- `‖F(Y)‖² ≤ ‖Y‖⁴`: from `9‖F‖² = 3 tr M² + 6𝒫`, `𝒫 ≤ tr M²` (Cauchy–Schwarz) and the Gram
bound. -/
theorem qinner_responseArray_le (Y : SymmetricCubic V) :
    qinner (responseArray e Y) (responseArray e Y) ≤ (‖Y‖ ^ 2) ^ 2 := by
  have hc := coefficient_symm e Y
  set c := Y.coefficient e
  have h9 : qinner (responseArray e Y) (responseArray e Y) = qinner (sq4 c) (sq4 c) / 9 := by
    simp only [qinner, responseArray, Finset.sum_div]; sum_ring
  rw [h9, qinner_sq4 hc]
  -- The tetrahedron is a pairing of two arrays of norm `tr M²`.
  set A := pairT c
  have hAA : qinner A A = Coords.quadSum c c c c := qinner_pairT_eq_quadSum hc
  have hA'A' : qinner (fun i j k l => A i k j l) (fun i j k l => A i k j l) = qinner A A := by
    simp only [qinner]; exact (sum4_swap23 _).symm
  have hcs := qinner_sq_le A (fun i j k l => A i k j l)
  rw [qinner_pairT_cross_eq_tetSum hc, hA'A', hAA] at hcs
  have hq0 : 0 ≤ Coords.quadSum c c c c := by rw [← hAA]; exact qinner_self_nonneg _
  have htet : Coords.tetSum c c c c ≤ Coords.quadSum c c c c := by
    by_contra hlt
    have hlt := not_le.mp hlt
    nlinarith
  have hM : Coords.quadSum c c c c ≤ strength c ^ 2 := by
    rw [quadSum_eq_minner hc]; exact minner_mMat_le c
  rw [norm_sq_eq_strength e]
  nlinarith

omit [DecidableEq ι] in
/-- **Bound on the quadratic part**: `‖Q(Y)‖² ≤ (7/6)‖Y‖⁴` (paper, proof of Lemma 6.8). -/
theorem norm_residualQuad_sq_le (Y : SymmetricCubic V) :
    ‖residualQuad e Y‖ ^ 2 ≤ 7 / 6 * (‖Y‖ ^ 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsplit : ∑ s, (residualQuad e Y s) ^ 2 = qinner (responseArray e Y) (responseArray e Y) +
      minner (mMat (Y.coefficient e)) (mMat (Y.coefficient e)) / 6 := by
    simp only [residualQuad, PiLp.toLp_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      residualQuadCoord, qinner, minner, div_pow, h6, Finset.sum_div, ← sq]
    simp
  rw [hsplit]
  have hF := qinner_responseArray_le e Y
  have hM := minner_mMat_le (Y.coefficient e)
  rw [← norm_sq_eq_strength e] at hM
  linarith

omit [DecidableEq ι] in
/-- **Bound on the quadratic part**: `‖Q(Y)‖ ≤ √(7/6) ‖Y‖²`. -/
theorem norm_residualQuad_le (Y : SymmetricCubic V) :
    ‖residualQuad e Y‖ ≤ Real.sqrt (7 / 6) * ‖Y‖ ^ 2 := by
  rw [← Real.sqrt_sq (norm_nonneg (residualQuad e Y)),
    show Real.sqrt (7 / 6) * ‖Y‖ ^ 2 = Real.sqrt (7 / 6 * (‖Y‖ ^ 2) ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_le_sqrt (norm_residualQuad_sq_le e Y)

/-! ### Pairing with the sphere gradient -/

/-- **Pairing identity** (paper, proof of Lemma 6.8): for every tangent direction
`w ⊥ T`, `⟪∇_S X(T), w⟫ = 2⟪E(T), D_T w⟫`. -/
theorem inner_sphereGradX_eq (T : SymmetricCubic V) {w : SymmetricCubic V} (hw : ⟪T, w⟫ = 0) :
    ⟪sphereGradX T, w⟫ = 2 * ⟪residual e T, residualDeriv e T w⟫ := by
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  -- Along the line `T + t w`, the residual is an explicit quadratic in `t`.
  have hline : ∀ t : ℝ, residual e (T + t • w) =
      residual e T + t • residualDeriv e T w + t ^ 2 • residualQuad e w := by
    intro t
    rw [residual_add, map_smul, residualQuad_smul]
  have hcurve : HasDerivAt (fun t : ℝ => residual e T + t • residualDeriv e T w +
      t ^ 2 • residualQuad e w) (residualDeriv e T w) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const (residualDeriv e T w)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (residualQuad e w))).const_add (residual e T)
    convert h using 1
    · funext t; simp only [id, Pi.add_apply, add_assoc]
    · simp
  have h1 := hcurve.norm_sq
  simp only [zero_smul, add_zero, zero_pow two_ne_zero] at h1
  -- The same function through the sum of squares.
  have hnsq : HasDerivAt (fun t : ℝ => ‖T + t • w‖ ^ 2) (2 * ⟪T, w⟫) 0 := by
    have hl : HasDerivAt (fun t : ℝ => T + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add T
    simpa using hl.norm_sq
  have h2 := (((hasDerivAt_A4_line T w).const_mul (4 / 3 : ℝ)).sub
    (hnsq.const_mul ((n + 10) / 6))).add_const (n * (n + 2) * (n + 10) / 24)
  have hfun : (fun t : ℝ => ‖residual e T + t • residualDeriv e T w +
      t ^ 2 • residualQuad e w‖ ^ 2) =
      fun t => 4 / 3 * A4 (T + t • w) - (n + 10) / 6 * ‖T + t • w‖ ^ 2 +
        n * (n + 2) * (n + 10) / 24 := by
    funext t; rw [← hline, norm_residual_sq]
  rw [hfun] at h1
  have := h1.unique h2
  rw [inner_sphereGradX_of_inner_eq_zero T hw]
  rw [hw] at this
  linarith

end

end CubicRigidity
