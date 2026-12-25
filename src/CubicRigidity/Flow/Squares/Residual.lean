module

public import CubicRigidity.Core.Flow
public import ThirteenPlanes.Quartic
public import ThirteenPlanes.AllCubicSquares

/-!
# The residual of a cubic and the sum of squares

For a real symmetric cubic `Y` on an `n`-dimensional real inner product space, written in an
orthonormal basis `e`, the paper (§6.2) puts

`E(Y) = (F(Y) − R, (M(Y) − l I)/√6, √(2/3) h(Y))`,  `l = (n+2)/2`,

where `F(Y)` is the symmetric coefficient array of `‖Y(x,x)‖²` (one third of the symmetrized
array `S`), `R` that of `‖x‖⁴` (one third of the pairing array `Π`), `M(Y)` the double contraction
and `h(Y)` the trace vector. Here `E(Y)` takes values in the Euclidean space indexed by the
disjoint union of the three index sets, so that its squared norm is the sum of the squared
Frobenius norms of the three components.

## Main results

* `norm_residual_sq`: `‖E Y‖² = (4/3) A₄(Y) − ((n+10)/6)‖Y‖² + n(n+2)(n+10)/24`
  (paper, Lemma 6.3, first line of (6.2)).
* `norm_residual_sq_eq_aFunction`: `‖E Y‖² = (4/(3k⁴))(A(kY) − A*)` (6.2).
* `floorA_le_aFunction`: `A* ≤ A(κ)` for every cubic `κ`, zero included.
* `norm_residual_sq_eq_X`, `X_nonneg_of_norm_sq_eq`, `X_nonneg`: on `‖T‖² = N`, `‖E T‖² = X(T)`;
  hence `X ≥ 0` there and at every nonzero coupling.
* `deviation_le_sqrt_X`, `X_eq_zero_of_deviation_eq_sqrt_X`: (6.3), `δ(T) ≤ √X(T)` on
  `‖T‖² = N`, with equality only at `X(T) = 0`.

## References

Earlier AI-generated work of the author: the companion to
*On the planes of Cartan's cubics and the missing seven*,
Proposition 8.5(a). The sum of squares is `ThirteenPlanes.aFunction_sub_floor` in cartan-cubic-planes,
with `S = 3F` and `Π = 3R`.
-/

@[expose] public section

open scoped RealInnerProductSpace BigOperators

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.Quartic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)

/-! ### Definitions -/

/-- Index set of the residual: quartic coefficients, matrix entries and vector entries. -/
abbrev ResidualIndex (ι : Type*) : Type _ := (ι × ι × ι × ι) ⊕ (ι × ι) ⊕ ι

/-- The Euclidean (`L²`) direct sum of the three coefficient spaces carrying the residual. -/
abbrev ResidualSpace (ι : Type*) [Fintype ι] : Type _ := EuclideanSpace ℝ (ResidualIndex ι)

/-- The coefficient array `F(Y)` of the quartic `‖Y(x,x)‖²`, one third of the array `S` of cartan-cubic-planes. -/
def responseArray (Y : SymmetricCubic V) (a b c d : ι) : ℝ := sq4 (Y.coefficient e) a b c d / 3

/-- The coefficient array `R` of the quartic `‖x‖⁴`, one third of the pairing array `Π`. -/
def referenceArray (a b c d : ι) : ℝ := piT a b c d / 3

/-- The constant `l = (n+2)/2` of the paper. -/
def halfDim (n : ℕ) : ℝ := ((n : ℝ) + 2) / 2

/-- Coordinates of the residual `E(Y)` in the basis `e`. -/
def residualCoord (Y : SymmetricCubic V) : ResidualIndex ι → ℝ
  | .inl p => responseArray e Y p.1 p.2.1 p.2.2.1 p.2.2.2 - referenceArray p.1 p.2.1 p.2.2.1 p.2.2.2
  | .inr (.inl p) =>
      (mMat (Y.coefficient e) p.1 p.2 - halfDim (Module.finrank ℝ V) * dlt p.1 p.2) / Real.sqrt 6
  | .inr (.inr i) => Real.sqrt (2 / 3) * trVec (Y.coefficient e) i

/-- The residual `E(Y) = (F(Y) − R, (M(Y) − lI)/√6, √(2/3) h(Y))` of the paper (§6.2),
as a vector of the Euclidean direct sum. -/
def residual (Y : SymmetricCubic V) : ResidualSpace ι := WithLp.toLp 2 (residualCoord e Y)

/-! ### Coordinate identities -/

omit [DecidableEq ι] in
theorem norm_sq_eq_strength (Y : SymmetricCubic V) : ‖Y‖ ^ 2 = strength (Y.coefficient e) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_tensorPairing, tensorPairing_self_eq_strength e]

omit [FiniteDimensional ℝ V] in
/-- The squared norm of the residual is the sum of the squared Frobenius norms of its three
components. -/
theorem norm_residual_sq_eq_sum (Y : SymmetricCubic V) :
    ‖residual e Y‖ ^ 2 =
      qinner (fun a b c d => responseArray e Y a b c d - referenceArray a b c d)
          (fun a b c d => responseArray e Y a b c d - referenceArray a b c d) +
        minner (fun i j => mMat (Y.coefficient e) i j - halfDim (Module.finrank ℝ V) * dlt i j)
            (fun i j => mMat (Y.coefficient e) i j - halfDim (Module.finrank ℝ V) * dlt i j) / 6 +
        2 / 3 * vinner (trVec (Y.coefficient e)) (trVec (Y.coefficient e)) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [residual, PiLp.toLp_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    residualCoord, qinner, minner, vinner]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  simp only [div_pow, mul_pow, h6, h23, ← sq, Finset.sum_div, Finset.mul_sum]
  ring

/-- `‖F − R‖² = (|S|² − 2⟨S,Π⟩ + |Π|²)/9`, expanded through the contractions of cartan-cubic-planes:
`9‖F − R‖² = 3 tr M² + 6 𝒫 − 6(2‖Y‖² + |h|²) + 3n(n+2)`. -/
theorem qinner_response_sub_reference (Y : SymmetricCubic V) :
    qinner (fun a b c d => responseArray e Y a b c d - referenceArray a b c d)
        (fun a b c d => responseArray e Y a b c d - referenceArray a b c d) =
      (3 * Y.doubleTraceSq + 6 * Y.tetrahedron -
          6 * (2 * strength (Y.coefficient e) +
            vinner (trVec (Y.coefficient e)) (trVec (Y.coefficient e))) +
          3 * dim ι * (dim ι + 2)) / 9 := by
  set S := sq4 (Y.coefficient e)
  have hc := coefficient_symm e Y
  have expand : qinner (fun a b c d => responseArray e Y a b c d - referenceArray a b c d)
        (fun a b c d => responseArray e Y a b c d - referenceArray a b c d) =
      (qinner S S - 2 * qinner (piT (ι := ι)) S + qinner (piT (ι := ι)) piT) / 9 := by
    simp only [qinner, responseArray, referenceArray, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [expand, qinner_sq4_coefficient e, qinner_piT (sq4_symm hc), mtrace_contr_sq4 hc,
    qinner_piT_piT]
  ring

/-- `‖M − lI‖² = tr M² − 2l‖Y‖² + l²n`. -/
theorem minner_mMat_sub_halfDim (Y : SymmetricCubic V) (l : ℝ) :
    minner (fun i j => mMat (Y.coefficient e) i j - l * dlt i j)
        (fun i j => mMat (Y.coefficient e) i j - l * dlt i j) =
      Y.doubleTraceSq - 2 * l * strength (Y.coefficient e) + l ^ 2 * dim ι := by
  rw [doubleTraceSq_eq_minner e, ← mtrace_mMat]
  have hd : ∀ i j : ι, dlt i j * dlt i j = dlt i j := fun i j => by
    unfold dlt; split_ifs <;> norm_num
  have : ∀ i j,
      (mMat (Y.coefficient e) i j - l * dlt i j) * (mMat (Y.coefficient e) i j - l * dlt i j) =
        mMat (Y.coefficient e) i j * mMat (Y.coefficient e) i j -
          2 * l * (dlt i j * mMat (Y.coefficient e) i j) + l ^ 2 * dlt i j := by
    intro i j
    rw [show l ^ 2 * dlt i j = l ^ 2 * (dlt i j * dlt i j) by rw [hd]]; ring
  simp only [minner, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_dlt_mul, mtrace]
  simp only [dlt, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [show (Fintype.card ι : ℝ) = dim ι from rfl]

/-! ### The sum of squares -/

/-- **Sum of squares** (paper, Lemma 6.3, first line of (6.2)). For every cubic `Y`,
`‖E(Y)‖² = (4/3) A₄(Y) − ((n+10)/6)‖Y‖² + n(n+2)(n+10)/24`, `n = dim V`. -/
theorem norm_residual_sq (Y : SymmetricCubic V) :
    ‖residual e Y‖ ^ 2 =
      4 / 3 * A4 Y - ((Module.finrank ℝ V : ℝ) + 10) / 6 * ‖Y‖ ^ 2 +
        (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) + 2) *
          ((Module.finrank ℝ V : ℝ) + 10) / 24 := by
  rw [norm_residual_sq_eq_sum, qinner_response_sub_reference, minner_mMat_sub_halfDim,
    norm_sq_eq_strength e, dim_eq_finrank e, A4, halfDim]
  ring

/-- **Sum of squares, potential form** (paper, equation (6.2)). With `k = √(k²)`, `k² = 2/(n+10)`,
`‖E(Y)‖² = (4/(3k⁴))(A(kY) − A*)`. -/
theorem norm_residual_sq_eq_aFunction (Y : SymmetricCubic V) :
    ‖residual e Y‖ ^ 2 =
      4 / (3 * Real.sqrt (kSq (Module.finrank ℝ V)) ^ 4) *
        (aFunction (Real.sqrt (kSq (Module.finrank ℝ V)) • Y) - floorA (Module.finrank ℝ V)) := by
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  have hk2 : Real.sqrt (kSq (Module.finrank ℝ V)) ^ 2 = 2 / (n + 10) :=
    Real.sq_sqrt (kSq_pos _).le
  have hk4 : Real.sqrt (kSq (Module.finrank ℝ V)) ^ 4 = (2 / (n + 10)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hk2]
  have h10 : n + 10 ≠ 0 := by positivity
  rw [norm_residual_sq, aFunction_eq, A4_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hk2,
    hk4, floorA, N]
  field_simp
  ring

/-- **The floor** (paper, Lemma 6.3). `A* ≤ A(κ)` for every cubic `κ`, zero included. -/
theorem floorA_le_aFunction (κ : SymmetricCubic V) :
    floorA (Module.finrank ℝ V) ≤ aFunction κ := by
  set k := Real.sqrt (kSq (Module.finrank ℝ V))
  have hk : 0 < k := Real.sqrt_pos.mpr (kSq_pos _)
  have hY : k • (k⁻¹ • κ) = κ := by rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have h := norm_residual_sq_eq_aFunction (stdOrthonormalBasis ℝ V) (k⁻¹ • κ)
  rw [hY] at h
  have hpos : 0 < 4 / (3 * k ^ 4) := by positivity
  have h0 : 0 ≤ 4 / (3 * k ^ 4) * (aFunction κ - floorA (Module.finrank ℝ V)) := by
    rw [← h]; positivity
  have := nonneg_of_mul_nonneg_right (by linarith [h0] : 0 ≤ 4 / (3 * k ^ 4) *
    (aFunction κ - floorA (Module.finrank ℝ V))) hpos
  linarith [(mul_nonneg_iff_of_pos_left hpos).mp h0]

/-! ### On the sphere `‖T‖² = N` -/

/-- On the sphere `‖T‖² = N` the squared residual is the quartic excess: `‖E(T)‖² = X(T)`
(paper, Lemma 6.3). -/
theorem norm_residual_sq_eq_X {T : SymmetricCubic V}
    (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) : ‖residual e T‖ ^ 2 = X T := by
  rw [norm_residual_sq, X_of_norm_sq_eq hT, hT, N]
  ring

/-- `X(κ) = ‖E(shape κ)‖²` for every nonzero coupling. -/
theorem X_eq_norm_residual_shape_sq {κ : SymmetricCubic V} (hκ : κ ≠ 0) :
    X κ = ‖residual e (shape κ)‖ ^ 2 := by
  rw [norm_residual_sq_eq_X e (norm_shape_sq hκ), X, X, shape_eq_self (norm_shape_sq hκ)]

/-- On the sphere `‖T‖² = N`, `X(T) ≥ 0`. -/
theorem X_nonneg_of_norm_sq_eq {T : SymmetricCubic V}
    (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) : 0 ≤ X T := by
  rw [← norm_residual_sq_eq_X (stdOrthonormalBasis ℝ V) hT]; positivity

/-- `X(κ) ≥ 0` at every nonzero coupling. -/
theorem X_nonneg {κ : SymmetricCubic V} (hκ : κ ≠ 0) : 0 ≤ X κ := by
  rw [X_eq_norm_residual_shape_sq (stdOrthonormalBasis ℝ V) hκ]; positivity

/-! ### The deviation bound (6.3) -/

omit [DecidableEq ι] in
/-- The fourth tensor power `x^{⊗4}` has squared Frobenius norm `‖x‖⁸`. -/
theorem sum_sq_tensorPower_four (φ : ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (φ a * φ b * φ c * φ d) ^ 2 = vinner φ φ ^ 4 := by
  simp only [vinner, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [DecidableEq ι] in
/-- Cauchy–Schwarz against a tensor power: `D(φ,φ,φ,φ)² ≤ ‖D‖² |φ|⁸`. -/
theorem form4_sq_le (D : ι → ι → ι → ι → ℝ) (φ : ι → ℝ) :
    form4 D φ ^ 2 ≤ qinner D D * vinner φ φ ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι × ι × ι))
    (fun p => D p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => φ p.1 * φ p.2.1 * φ p.2.2.1 * φ p.2.2.2)
  simp only [Fintype.sum_prod_type] at h
  rw [sum_sq_tensorPower_four] at h
  convert h using 2
  · rfl
  · simp only [qinner, sq]

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem vinner_coords (x : V) : vinner (fun i => ⟪e i, x⟫) (fun i => ⟪e i, x⟫) = ‖x‖ ^ 2 := by
  rw [← e.sum_sq_inner_right]; simp only [vinner, sq]

/-- Testing `F(T) − R` on `x^{⊗4}` gives `‖T(x,x)‖² − ‖x‖⁴`. -/
theorem form4_response_sub_reference (T : SymmetricCubic V) (x : V) :
    form4 (fun a b c d => responseArray e T a b c d - referenceArray a b c d)
        (fun i => ⟪e i, x⟫) = ‖T.squareMap x‖ ^ 2 - ‖x‖ ^ 4 := by
  have h1 := norm_squareMap_sq_eq_form4 e T x
  have h2 := form4_piT (fun i => ⟪e i, x⟫)
  rw [vinner_coords] at h2
  have : form4 (fun a b c d => responseArray e T a b c d - referenceArray a b c d)
      (fun i => ⟪e i, x⟫) = form4 (sq4 (T.coefficient e)) (fun i => ⟪e i, x⟫) / 3 -
        form4 piT (fun i => ⟪e i, x⟫) / 3 := by
    simp only [form4, responseArray, referenceArray, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [this, h1, h2]; ring

omit [FiniteDimensional ℝ V] in
/-- The two remaining components of the residual are nonnegative. -/
theorem norm_residual_sq_ge_qinner (Y : SymmetricCubic V) :
    qinner (fun a b c d => responseArray e Y a b c d - referenceArray a b c d)
        (fun a b c d => responseArray e Y a b c d - referenceArray a b c d) ≤
      ‖residual e Y‖ ^ 2 := by
  rw [norm_residual_sq_eq_sum]
  have := minner_self_nonneg
    (fun i j => mMat (Y.coefficient e) i j - halfDim (Module.finrank ℝ V) * dlt i j)
  have := vinner_self_nonneg (trVec (Y.coefficient e))
  nlinarith

theorem reference_eq_one {T : SymmetricCubic V} (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V))
    (hn : 0 < Module.finrank ℝ V) : reference T = 1 := by
  rw [reference, hT, div_self (N_pos hn).ne']

/-- The pointwise form of (6.3): on `‖T‖² = N`, for unit `x`,
`|‖T(x,x)‖² − 1| ≤ ‖F(T) − R‖ ≤ √X(T)`. -/
theorem abs_norm_squareMap_sq_sub_one_le {T : SymmetricCubic V}
    (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) {x : V} (hx : ‖x‖ = 1) :
    |‖T.squareMap x‖ ^ 2 - 1| ≤ Real.sqrt (X T) := by
  let e := stdOrthonormalBasis ℝ V
  have hcs := form4_sq_le (fun a b c d => responseArray e T a b c d - referenceArray a b c d)
    (fun i => ⟪e i, x⟫)
  rw [form4_response_sub_reference, vinner_coords, hx] at hcs
  have hq := norm_residual_sq_ge_qinner e T
  rw [norm_residual_sq_eq_X e hT] at hq
  apply Real.abs_le_sqrt
  norm_num at hcs
  linarith

theorem eq_zero_of_finrank_eq_zero (hn : Module.finrank ℝ V = 0) (x : V) : x = 0 := by
  have : Subsingleton V := Module.finrank_zero_iff (R := ℝ) (M := V) |>.mp hn
  exact Subsingleton.elim _ _

/-- **Equation (6.3)** (paper, Lemma 6.3). On the sphere `‖T‖² = N`, `δ(T) ≤ √X(T)`. -/
theorem deviation_le_sqrt_X {T : SymmetricCubic V} (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) :
    deviation T ≤ Real.sqrt (X T) := by
  unfold deviation
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hn | hn
  · refine sphereSup_le (f := fun x : V => |‖T.squareMap x‖ ^ 2 / reference T - 1|)
      (Real.sqrt_nonneg _) fun x hx => ?_
    rw [eq_zero_of_finrank_eq_zero hn x, norm_zero] at hx; norm_num at hx
  refine sphereSup_le (f := fun x : V => |‖T.squareMap x‖ ^ 2 / reference T - 1|)
      (Real.sqrt_nonneg _) fun x hx => ?_
  rw [reference_eq_one hT hn, div_one]
  exact abs_norm_squareMap_sq_sub_one_le hT hx

/-- **Equality case of (6.3)** (paper, Lemma 6.3). On the sphere `‖T‖² = N`, if
`δ(T) = √X(T)` then `X(T) = 0`. -/
theorem X_eq_zero_of_deviation_eq_sqrt_X {T : SymmetricCubic V}
    (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) (hδ : deviation T = Real.sqrt (X T)) : X T = 0 := by
  have hX0 := X_nonneg_of_norm_sq_eq hT
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hn | hn
  · -- In dimension zero the deviation is a supremum over the empty sphere.
    have hle : deviation T ≤ 0 := by
      unfold deviation
      refine sphereSup_le (f := fun x : V => |‖T.squareMap x‖ ^ 2 / reference T - 1|)
        le_rfl fun x hx => ?_
      rw [eq_zero_of_finrank_eq_zero hn x, norm_zero] at hx; norm_num at hx
    have : Real.sqrt (X T) = 0 := le_antisymm (hδ ▸ hle) (Real.sqrt_nonneg _)
    rwa [Real.sqrt_eq_zero hX0] at this
  let e := stdOrthonormalBasis ℝ V
  obtain ⟨x, hx, hxδ⟩ := exists_deviation_eq T hn
  rw [reference_eq_one hT hn, div_one, hδ] at hxδ
  have hq' := form4_response_sub_reference e T x
  rw [hx] at hq'
  set φ : Fin (Module.finrank ℝ V) → ℝ := fun i => ⟪e i, x⟫
  set c := T.coefficient e
  set D := fun a b c d => responseArray e T a b c d - referenceArray a b c d
  set q := form4 D φ
  set u : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) →
    Fin (Module.finrank ℝ V) → ℝ := fun a b c d => φ a * φ b * φ c * φ d
  have hφ : vinner φ φ = 1 := by rw [vinner_coords, hx]; norm_num
  have hq : q = ‖T.squareMap x‖ ^ 2 - 1 := by rw [hq']; ring
  -- The test value attains `√X`, so its square is `X`.
  have hq2 : q ^ 2 = X T := by rw [← sq_abs, hq, hxδ, Real.sq_sqrt hX0]
  have hcs : q ^ 2 ≤ qinner D D := by
    have := form4_sq_le D φ
    rwa [hφ, one_pow, mul_one] at this
  have hsum := norm_residual_sq_eq_sum e T
  rw [norm_residual_sq_eq_X e hT] at hsum
  have hm := minner_self_nonneg
    (fun i j => mMat c i j - halfDim (Module.finrank ℝ V) * dlt i j)
  have hv := vinner_self_nonneg (trVec c)
  -- Equality throughout: the trace vector vanishes and `‖F − R‖² = q²`.
  have hv0 : vinner (trVec c) (trVec c) = 0 := by nlinarith
  have hDD : qinner D D = q ^ 2 := by nlinarith
  have hDu : qinner D u = q := rfl
  have huu : qinner u u = 1 := by
    have := sum_sq_tensorPower_four φ
    rw [hφ, one_pow] at this
    simpa only [qinner, sq] using this
  -- Equality in Cauchy–Schwarz: `F − R = q x^{⊗4}`.
  have hzero : qinner (fun a b c d => D a b c d - q * u a b c d)
      (fun a b c d => D a b c d - q * u a b c d) = 0 := by
    have : qinner (fun a b c d => D a b c d - q * u a b c d)
        (fun a b c d => D a b c d - q * u a b c d) =
        qinner D D - 2 * q * qinner D u + q ^ 2 * qinner u u := by
      simp only [qinner, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    rw [this, hDD, hDu, huu]; ring
  have hD := (qinner_self_eq_zero _).mp hzero
  have hDpt : ∀ a b c d, D a b c d = q * u a b c d := fun a b c d =>
    sub_eq_zero.mp (congrFun (congrFun (congrFun (congrFun hD a) b) c) d)
  -- Pair with `Π` in two ways.
  have hpi1 : qinner D piT = q * form4 piT φ := by
    simp only [qinner, form4, hDpt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [u]; ring
  have hc := coefficient_symm e T
  have hpi2 : qinner D piT =
      (qinner (piT (ι := Fin (Module.finrank ℝ V))) (sq4 c) -
        qinner (piT (ι := Fin (Module.finrank ℝ V))) piT) / 3 := by
    rw [qinner_comm piT (sq4 c)]
    simp only [qinner, D, responseArray, referenceArray, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [qinner_piT (sq4_symm hc), mtrace_contr_sq4 hc, qinner_piT_piT, hv0,
    ← norm_sq_eq_strength e, hT, dim_eq_finrank e, N] at hpi2
  rw [form4_piT, hφ] at hpi1
  have hq0 : q = 0 := by nlinarith
  rw [← hq2, hq0]; ring

/-! ### Strength and shape (6.4) -/

/-- `A₄` of the shape: `A₄(shape κ) = (N/‖κ‖²)² A₄(κ)`. -/
theorem A4_shape {κ : SymmetricCubic V} (hκ : κ ≠ 0) :
    A4 (shape κ) = (N (Module.finrank ℝ V) / ‖κ‖ ^ 2) ^ 2 * A4 κ := by
  have hk : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have h4 : Real.sqrt (N (Module.finrank ℝ V)) ^ 4 = N (Module.finrank ℝ V) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (N_nonneg _)]
  rw [shape, A4_smul, div_pow, h4]
  ring

/-- `X(κ) = (4/3)((N/‖κ‖²)² A₄(κ) − N(n+10)/16)` for `κ ≠ 0`. -/
theorem X_eq_of_ne_zero {κ : SymmetricCubic V} (hκ : κ ≠ 0) :
    X κ = 4 / 3 * ((N (Module.finrank ℝ V) / ‖κ‖ ^ 2) ^ 2 * A4 κ -
      N (Module.finrank ℝ V) * ((Module.finrank ℝ V : ℝ) + 10) / 16) := by
  rw [X, A4_shape hκ]

/-- **Equation (6.4)** (paper, Proposition 6.4). For `κ ≠ 0`, with `ν = ‖κ‖²`, `ν* = N k²` and
`α = 1/(8ν*)`, `A(κ) − A* = α(ν − ν*)² + 3X(κ) ν²/(n²(n+2)²)`. -/
theorem aFunction_sub_floorA_eq {κ : SymmetricCubic V} (hκ : κ ≠ 0) :
    aFunction κ - floorA (Module.finrank ℝ V) =
      1 / (8 * (N (Module.finrank ℝ V) * kSq (Module.finrank ℝ V))) *
          (‖κ‖ ^ 2 - N (Module.finrank ℝ V) * kSq (Module.finrank ℝ V)) ^ 2 +
        3 * X κ / ((Module.finrank ℝ V : ℝ) ^ 2 * ((Module.finrank ℝ V : ℝ) + 2) ^ 2) *
          (‖κ‖ ^ 2) ^ 2 := by
  have hn := finrank_pos_of_ne_zero hκ
  have hnr : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast hn
  have hk : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  rw [X_eq_of_ne_zero hκ, aFunction_eq, floorA, kSq, N]
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  have h2 : n + 2 ≠ 0 := by positivity
  have h10 : n + 10 ≠ 0 := by positivity
  field_simp
  ring

/-- A quartic lower bound: `A₄(κ) ≥ ((n+10)/(8n(n+2))) ‖κ‖⁴`, a consequence of `X ≥ 0`.
By it the one-loop field points inward outside a ball. -/
theorem A4_ge (κ : SymmetricCubic V) :
    ((Module.finrank ℝ V : ℝ) + 10) / (8 * (Module.finrank ℝ V : ℝ) *
        ((Module.finrank ℝ V : ℝ) + 2)) * ‖κ‖ ^ 4 ≤ A4 κ := by
  by_cases hκ : κ = 0
  · subst hκ
    have : A4 (0 : SymmetricCubic V) = 0 := by
      have := A4_smul 0 (0 : SymmetricCubic V); rwa [zero_smul, zero_pow (by norm_num),
        zero_mul] at this
    rw [this, norm_zero]; norm_num
  have hn := finrank_pos_of_ne_zero hκ
  have hnr : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast hn
  have hk : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hX := X_nonneg hκ
  rw [X_eq_of_ne_zero hκ, N] at hX
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  have hν : 0 < ‖κ‖ ^ 2 := by positivity
  have hNpos : 0 < n * (n + 2) / 2 := by positivity
  set N' := n * (n + 2) / 2
  set ν := ‖κ‖ ^ 2
  have key : A4 κ = (ν / N') ^ 2 * ((N' / ν) ^ 2 * A4 κ) := by field_simp
  have h1 : N' * (n + 10) / 16 ≤ (N' / ν) ^ 2 * A4 κ := by linarith
  have h2 : (ν / N') ^ 2 * (N' * (n + 10) / 16) ≤ A4 κ := by
    rw [key]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (n + 10) / (8 * n * (n + 2)) * ‖κ‖ ^ 4 = (ν / N') ^ 2 * (N' * (n + 10) / 16) := by
    simp only [ν, N']; field_simp; ring
  linarith

end

end CubicRigidity
