module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Sign

/-!
# One sign step for a symmetric pencil

This file supplies the linear algebra behind the rounding lemma (Lemma 4.1) and the
dimension step for symmetric pencils.

* `CubicRigidity.diagOp`: the operator that is diagonal in a given orthonormal basis.
* `CubicRigidity.signOp`: the sign of a symmetric operator, built from Mathlib's spectral
  theorem (`LinearMap.IsSymmetric.eigenvectorBasis`). For a nonsingular `L` it is a symmetric
  involution commuting with `L`, with `J L = |L|` positive; it commutes with every map commuting
  with `L` and anticommutes with every map anticommuting with `L`. If the squared image norms of
  `L` lie in `[1 - t, 1 + t]`, then `‖(L - J) u‖ ≤ (1 - √(1 - t)) ‖u‖`.
* `CubicRigidity.posSpace`, `CubicRigidity.negSpace`: the sign spaces of an involution.
* `CubicRigidity.diagPart`, `CubicRigidity.offDiagPart`: the split `M = D + H` relative to an
  involution `J`, with `D` commuting and `H` anticommuting with `J`, and
  `H² + D² = (M² + J M² J) / 2`.
* `CubicRigidity.offDiagPart_interval`, `CubicRigidity.diagPart_norm_sq_le`: the one-step interval
  estimate. If `α (s² + t² γ) ‖u‖² ≤ ‖(s L + t M) u‖² ≤ β (s² + t² γ) ‖u‖²`, then with `J = sign L`,
  `‖D u‖² ≤ γ (β - α)² / (4 α) ‖u‖²` and
  `(α - (β - α)² / (4 α)) γ ‖u‖² ≤ ‖H u‖² ≤ β γ ‖u‖²`.
* `CubicRigidity.residualPencil` with `residualPencil_intervalBounds` and `residualPencil_bounds`:
  the same estimate for a pencil, restricted to the orthogonal complement of a unit direction.
* The rational ladder `.69 → .65 → .60 → .53 → .42 → .21` for `a ↦ a - (1 - a)² / (4 a)`.

The argument follows the proof of the rounding lemma for symmetric pencils (the sign function
replaces one slice; the diagonal blocks of later slices are bounded by testing the anticommutator
on eigenvectors). The spectral theorem for symmetric operators on a finite-dimensional real
inner product space is classical.
-/

@[expose] public section

namespace CubicRigidity

open Module RealInnerProductSpace

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-! ### Operators diagonal in an orthonormal basis -/

section Diag

variable {ι : Type*} [Fintype ι]

/-- The operator diagonal in the orthonormal basis `b` with diagonal entries `d`:
`u ↦ ∑ᵢ dᵢ ⟪bᵢ, u⟫ bᵢ`. -/
noncomputable def diagOp (b : OrthonormalBasis ι ℝ U) (d : ι → ℝ) : Module.End ℝ U where
  toFun u := ∑ i, (d i * ⟪b i, u⟫) • b i
  map_add' x y := by
    simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [inner_smul_right, Finset.smul_sum, smul_smul, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf

/-- The coordinates of a diagonal operator. -/
theorem inner_diagOp (b : OrthonormalBasis ι ℝ U) (d : ι → ℝ) (j : ι) (u : U) :
    ⟪b j, diagOp b d u⟫ = d j * ⟪b j, u⟫ := by
  classical
  simp only [diagOp, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right,
    b.inner_eq_ite]
  simp

/-- Vectors with the same coordinates in an orthonormal basis are equal. -/
theorem ext_orthonormalBasis (b : OrthonormalBasis ι ℝ U) {x y : U}
    (h : ∀ j, ⟪b j, x⟫ = ⟪b j, y⟫) : x = y :=
  InnerProductSpace.ext_inner_left_basis b.toBasis fun j => by simpa using h j

/-- Parseval's identity for the squared norm. -/
theorem norm_sq_eq_sum_inner_sq (b : OrthonormalBasis ι ℝ U) (v : U) :
    ‖v‖ ^ 2 = ∑ i, ⟪b i, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner v v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, sq]

/-- The squared norm of a diagonal operator applied to `u`. -/
theorem norm_sq_diagOp (b : OrthonormalBasis ι ℝ U) (d : ι → ℝ) (u : U) :
    ‖diagOp b d u‖ ^ 2 = ∑ i, d i ^ 2 * ⟪b i, u⟫ ^ 2 := by
  rw [norm_sq_eq_sum_inner_sq b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_diagOp]; ring

/-- The quadratic form of a diagonal operator. -/
theorem inner_diagOp_self (b : OrthonormalBasis ι ℝ U) (d : ι → ℝ) (u : U) :
    ⟪diagOp b d u, u⟫ = ∑ i, d i * ⟪b i, u⟫ ^ 2 := by
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, inner_diagOp]; ring

/-- A diagonal operator is symmetric. -/
theorem diagOp_isSymmetric (b : OrthonormalBasis ι ℝ U) (d : ι → ℝ) :
    (diagOp b d).IsSymmetric := by
  intro x y
  rw [← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, inner_diagOp, inner_diagOp, real_inner_comm x]; ring

/-- Diagonal operators multiply entrywise. -/
theorem diagOp_mul (b : OrthonormalBasis ι ℝ U) (d e : ι → ℝ) :
    diagOp b d * diagOp b e = diagOp b (d * e) := by
  ext u
  refine ext_orthonormalBasis b fun j => ?_
  simp only [mul_apply_eq_comp, inner_diagOp, Pi.mul_apply]; ring

/-- Diagonal operators subtract entrywise. -/
theorem diagOp_sub (b : OrthonormalBasis ι ℝ U) (d e : ι → ℝ) :
    diagOp b d - diagOp b e = diagOp b (d - e) := by
  ext u
  refine ext_orthonormalBasis b fun j => ?_
  simp only [LinearMap.sub_apply, inner_sub_right, inner_diagOp, Pi.sub_apply]; ring

/-- The diagonal operator with entries one is the identity. -/
theorem diagOp_one (b : OrthonormalBasis ι ℝ U) : diagOp b 1 = 1 := by
  ext u
  refine ext_orthonormalBasis b fun j => ?_
  simp [inner_diagOp]

/-- If `u` is an eigenvector of `diagOp b μ` with eigenvalue `l`, then it is an eigenvector of
`diagOp b (f ∘ μ)` with eigenvalue `f l`. -/
theorem diagOp_comp_apply_of_eigen (b : OrthonormalBasis ι ℝ U) (μ : ι → ℝ) (f : ℝ → ℝ)
    {u : U} {l : ℝ} (hu : diagOp b μ u = l • u) : diagOp b (f ∘ μ) u = f l • u := by
  refine ext_orthonormalBasis b fun j => ?_
  have h := congrArg (fun w => ⟪b j, w⟫) hu
  simp only [inner_diagOp, inner_smul_right] at h
  rw [inner_diagOp, inner_smul_right, Function.comp_apply]
  by_cases h0 : ⟪b j, u⟫ = 0
  · rw [h0]; ring
  · rw [mul_right_cancel₀ h0 h]

/-- A symmetric operator is diagonal in its eigenvector basis (the spectral theorem). -/
theorem eq_diagOp_eigenvalues [FiniteDimensional ℝ U] {L : Module.End ℝ U}
    (hL : L.IsSymmetric) :
    L = diagOp (hL.eigenvectorBasis rfl) (hL.eigenvalues rfl) := by
  ext u
  refine ext_orthonormalBasis (hL.eigenvectorBasis rfl) fun j => ?_
  rw [inner_diagOp, ← hL, hL.apply_eigenvectorBasis, inner_smul_left]
  simp

end Diag

/-- A diagonal operator maps each basis vector to its entry times itself. -/
theorem diagOp_apply_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ U) (d : ι → ℝ)
    (i : ι) : diagOp b d (b i) = d i • b i := by
  refine ext_orthonormalBasis b fun j => ?_
  rw [inner_diagOp, inner_smul_right]
  classical
  rw [b.inner_eq_ite]
  split_ifs with h
  · subst h; ring
  · ring

/-- The spectral theorem in the form used here: a symmetric operator is diagonal in an
orthonormal basis of eigenvectors. -/
theorem exists_diagOp_of_isSymmetric [FiniteDimensional ℝ U] {L : Module.End ℝ U}
    (hL : L.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U) (μ : Fin (finrank ℝ U) → ℝ),
      L = diagOp b μ ∧ ∀ i, L (b i) = μ i • b i :=
  ⟨hL.eigenvectorBasis rfl, hL.eigenvalues rfl, eq_diagOp_eigenvalues hL, fun i =>
    (congrArg (fun T : Module.End ℝ U => T (hL.eigenvectorBasis rfl i))
      (eq_diagOp_eigenvalues hL)).trans (diagOp_apply_basis _ _ _)⟩

/-- Bounding a symmetric operator by its eigenvalues: if every eigenvalue `l` of the symmetric
`D` satisfies `l² ≤ K`, then `‖D u‖² ≤ K ‖u‖²`. -/
theorem norm_sq_apply_le_of_eigen [FiniteDimensional ℝ U] {D : Module.End ℝ U}
    (hD : D.IsSymmetric) {K : ℝ}
    (h : ∀ (w : U) (l : ℝ), w ≠ 0 → D w = l • w → l ^ 2 ≤ K) (u : U) :
    ‖D u‖ ^ 2 ≤ K * ‖u‖ ^ 2 := by
  obtain ⟨b, μ, hDd, hbi⟩ := exists_diagOp_of_isSymmetric hD
  have hev : ∀ i, μ i ^ 2 ≤ K := fun i => h (b i) _ (b.orthonormal.ne_zero i) (hbi i)
  rw [hDd, norm_sq_diagOp, norm_sq_eq_sum_inner_sq b u, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hev i) (sq_nonneg _)

/-- A lower bound `c ‖u‖² ≤ ‖L u‖²` bounds every eigenvalue `l` of `L`: `c ≤ l²`. -/
theorem le_sq_of_eigen {L : Module.End ℝ U} {c : ℝ} (hlow : ∀ u, c * ‖u‖ ^ 2 ≤ ‖L u‖ ^ 2)
    {w : U} {l : ℝ} (hw : w ≠ 0) (h : L w = l • w) : c ≤ l ^ 2 := by
  have e := hlow w
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at e
  exact le_of_mul_le_mul_right e (by positivity)

/-- An upper bound `‖L u‖² ≤ c ‖u‖²` bounds every eigenvalue `l` of `L`: `l² ≤ c`. -/
theorem sq_le_of_eigen {L : Module.End ℝ U} {c : ℝ} (hup : ∀ u, ‖L u‖ ^ 2 ≤ c * ‖u‖ ^ 2)
    {w : U} {l : ℝ} (hw : w ≠ 0) (h : L w = l • w) : l ^ 2 ≤ c := by
  have e := hup w
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at e
  exact le_of_mul_le_mul_right e (by positivity)

/-! ### The sign of a symmetric operator -/

section Sign

variable [FiniteDimensional ℝ U]

open Classical in
/-- The sign of a symmetric operator: `sign` applied to its eigenvalues in an eigenvector basis.
(Defined as zero for a non-symmetric operator.) -/
noncomputable def signOp (L : Module.End ℝ U) : Module.End ℝ U :=
  if hL : L.IsSymmetric then
    diagOp (hL.eigenvectorBasis rfl) (Real.sign ∘ hL.eigenvalues rfl)
  else 0

variable {L : Module.End ℝ U}

/-- `L` and `sign L` are diagonal in a common orthonormal eigenvector basis. -/
theorem exists_diag_signOp (hL : L.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U) (μ : Fin (finrank ℝ U) → ℝ),
      L = diagOp b μ ∧ signOp L = diagOp b (Real.sign ∘ μ) ∧ ∀ i, L (b i) = μ i • b i := by
  refine ⟨hL.eigenvectorBasis rfl, hL.eigenvalues rfl, eq_diagOp_eigenvalues hL, ?_, fun i =>
    (congrArg (fun T : Module.End ℝ U => T (hL.eigenvectorBasis rfl i))
      (eq_diagOp_eigenvalues hL)).trans (diagOp_apply_basis _ _ _)⟩
  classical
  simp only [signOp, hL, dite_true]

/-- The sign of a symmetric operator is symmetric. -/
theorem signOp_isSymmetric (hL : L.IsSymmetric) : (signOp L).IsSymmetric := by
  obtain ⟨b, μ, -, hJd, -⟩ := exists_diag_signOp hL
  rw [hJd]; exact diagOp_isSymmetric _ _

/-- For nonsingular symmetric `L` (`c ‖u‖² ≤ ‖L u‖²` with `c > 0`), `sign L` is an involution. -/
theorem signOp_mul_self (hL : L.IsSymmetric) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ u, c * ‖u‖ ^ 2 ≤ ‖L u‖ ^ 2) : signOp L * signOp L = 1 := by
  obtain ⟨b, μ, -, hJd, hbi⟩ := exists_diag_signOp hL
  rw [hJd, diagOp_mul, ← diagOp_one b]
  congr 1
  funext i
  have h := le_sq_of_eigen hlow (b.orthonormal.ne_zero i) (hbi i)
  have hne : μ i ≠ 0 := by
    intro h0; rw [h0] at h; norm_num at h; linarith
  simp only [Pi.mul_apply, Function.comp_apply, Pi.one_apply]
  rcases Real.sign_apply_eq_of_ne_zero _ hne with h1 | h1 <;> rw [h1] <;> norm_num

/-- The sign of `L` commutes with `L`. -/
theorem signOp_mul_comm (hL : L.IsSymmetric) : signOp L * L = L * signOp L := by
  obtain ⟨b, μ, hLd, hJd, -⟩ := exists_diag_signOp hL
  rw [hJd, hLd, diagOp_mul, diagOp_mul, mul_comm (Real.sign ∘ μ)]

/-- `|L| = sign L · L` is bounded below by `√c` when `c ‖u‖² ≤ ‖L u‖²`:
`√c ‖u‖² ≤ ⟪sign L (L u), u⟫`. -/
theorem sqrt_mul_norm_sq_le_inner_signOp (hL : L.IsSymmetric) {c : ℝ}
    (hlow : ∀ u, c * ‖u‖ ^ 2 ≤ ‖L u‖ ^ 2) (u : U) :
    √c * ‖u‖ ^ 2 ≤ ⟪signOp L (L u), u⟫ := by
  obtain ⟨b, μ, hLd, hJd, hbi⟩ := exists_diag_signOp hL
  have hev : ∀ i, c ≤ μ i ^ 2 := fun i =>
    le_sq_of_eigen hlow (b.orthonormal.ne_zero i) (hbi i)
  rw [hJd, hLd, ← mul_apply_eq_comp, diagOp_mul, inner_diagOp_self,
    norm_sq_eq_sum_inner_sq b u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have habs : (Real.sign ∘ μ * μ) i = |μ i| := by
    simp only [Pi.mul_apply, Function.comp_apply]
    rcases lt_trichotomy (μ i) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  rw [habs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hev i)

/-- Squared form of the lower bound for `|L|`: `c ‖u‖⁴ ≤ ⟪sign L (L u), u⟫²` (for `c ≥ 0`). -/
theorem mul_norm_pow_four_le_inner_signOp_sq (hL : L.IsSymmetric) {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ u, c * ‖u‖ ^ 2 ≤ ‖L u‖ ^ 2) (u : U) :
    c * ‖u‖ ^ 4 ≤ ⟪signOp L (L u), u⟫ ^ 2 := by
  have h := sqrt_mul_norm_sq_le_inner_signOp hL hlow u
  have h0 : 0 ≤ √c * ‖u‖ ^ 2 := by positivity
  have := pow_le_pow_left₀ h0 h 2
  rw [mul_pow, Real.sq_sqrt hc, ← pow_mul] at this
  simpa using this

/-- `sign L` maps each eigenvector of `L` with eigenvalue `l` to `sign l` times itself. -/
theorem signOp_apply_of_eigen (hL : L.IsSymmetric) {u : U} {l : ℝ} (hu : L u = l • u) :
    signOp L u = Real.sign l • u := by
  obtain ⟨b, μ, hLd, hJd, -⟩ := exists_diag_signOp hL
  rw [hJd]
  rw [hLd] at hu
  exact diagOp_comp_apply_of_eigen _ _ _ hu

/-- Every linear map commuting with the symmetric `L` commutes with `sign L`. -/
theorem commute_signOp_of_commute (hL : L.IsSymmetric) {K : Module.End ℝ U}
    (hK : K * L = L * K) : K * signOp L = signOp L * K := by
  obtain ⟨b, μ, -, -, hbi⟩ := exists_diag_signOp hL
  refine b.toBasis.ext fun i => ?_
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp]
  have hKi : L (K (b i)) = μ i • K (b i) := by
    rw [← mul_apply_eq_comp, ← hK, mul_apply_eq_comp, hbi, map_smul]
  rw [signOp_apply_of_eigen hL (hbi i), signOp_apply_of_eigen hL hKi, map_smul]

/-- Every linear map anticommuting with the symmetric `L` anticommutes with `sign L`
(the sign function is odd). -/
theorem anticommute_signOp_of_anticommute (hL : L.IsSymmetric) {K : Module.End ℝ U}
    (hK : K * L = -(L * K)) : K * signOp L = -(signOp L * K) := by
  obtain ⟨b, μ, -, -, hbi⟩ := exists_diag_signOp hL
  refine b.toBasis.ext fun i => ?_
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, LinearMap.neg_apply]
  have hKi : L (K (b i)) = (-μ i) • K (b i) := by
    have := congrArg (fun T : Module.End ℝ U => T (b i)) hK
    simp only [mul_apply_eq_comp, LinearMap.neg_apply, hbi, map_smul] at this
    rw [neg_smul, this, neg_neg]
  rw [signOp_apply_of_eigen hL (hbi i), signOp_apply_of_eigen hL hKi, map_smul, Real.sign_neg,
    neg_smul, neg_neg]

omit [FiniteDimensional ℝ U] in
/-- A symmetric involution preserves inner products. -/
theorem inner_map_map_of_involution {J : Module.End ℝ U} (hJs : J.IsSymmetric)
    (hJ : J * J = 1) (x y : U) : ⟪J x, J y⟫ = ⟪x, y⟫ := by
  rw [hJs, ← mul_apply_eq_comp, hJ, one_apply_eq_self]

omit [FiniteDimensional ℝ U] in
/-- A symmetric involution is an isometry. -/
theorem norm_map_of_involution {J : Module.End ℝ U} (hJs : J.IsSymmetric)
    (hJ : J * J = 1) (x : U) : ‖J x‖ = ‖x‖ := by
  have h := inner_map_map_of_involution hJs hJ x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- Closeness of `L` to its sign (the constant `r = 1 - √(1 - t)` of Lemma 4.1): if
`(1 - t) ‖u‖² ≤ ‖L u‖² ≤ (1 + t) ‖u‖²` with `0 ≤ t < 1`, then
`‖(L - sign L) u‖ ≤ (1 - √(1 - t)) ‖u‖`. -/
theorem norm_sub_signOp_apply_le (hL : L.IsSymmetric) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlow : ∀ u, (1 - t) * ‖u‖ ^ 2 ≤ ‖L u‖ ^ 2) (hup : ∀ u, ‖L u‖ ^ 2 ≤ (1 + t) * ‖u‖ ^ 2)
    (u : U) : ‖(L - signOp L) u‖ ≤ (1 - √(1 - t)) * ‖u‖ := by
  obtain ⟨b, μ, hLd, hJd, hbi⟩ := exists_diag_signOp hL
  have hs1 : √(1 - t) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hr0 : 0 ≤ 1 - √(1 - t) := by linarith
  -- every eigenvalue is within `r` of its sign
  have key : ∀ i, ((μ - Real.sign ∘ μ) i) ^ 2 ≤ (1 - √(1 - t)) ^ 2 := by
    intro i
    have hlo := le_sq_of_eigen hlow (b.orthonormal.ne_zero i) (hbi i)
    have hhi := sq_le_of_eigen hup (b.orthonormal.ne_zero i) (hbi i)
    have ha : √(1 - t) ≤ |μ i| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hlo
    have hb : |μ i| ≤ √(1 + t) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hhi
    have hsum : √(1 + t) + √(1 - t) ≤ 2 := by
      have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + t by linarith)
      have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - t by linarith)
      nlinarith [sq_nonneg (√(1 + t) - √(1 - t)), Real.sqrt_nonneg (1 + t),
        Real.sqrt_nonneg (1 - t)]
    have hpos : 0 < √(1 - t) := Real.sqrt_pos.mpr (by linarith)
    have habs : ((μ - Real.sign ∘ μ) i) ^ 2 = (|μ i| - 1) ^ 2 := by
      simp only [Pi.sub_apply, Function.comp_apply]
      rcases lt_trichotomy (μ i) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [h, abs_zero] at ha; linarith
      · rw [Real.sign_of_pos h, abs_of_pos h]
    rw [habs]
    apply sq_le_sq'
    · linarith
    · linarith
  have hsq : ‖(L - signOp L) u‖ ^ 2 ≤ ((1 - √(1 - t)) * ‖u‖) ^ 2 := by
    rw [hJd, hLd, diagOp_sub, norm_sq_diagOp, mul_pow, norm_sq_eq_sum_inner_sq b u,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (key i) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end Sign

/-! ### Sign spaces of an involution -/

section SignSpaces

/-- The `+1` eigenspace of an operator `J`. -/
def posSpace (J : Module.End ℝ U) : Submodule ℝ U := LinearMap.ker (J - 1)

/-- The `-1` eigenspace of an operator `J`. -/
def negSpace (J : Module.End ℝ U) : Submodule ℝ U := LinearMap.ker (J + 1)

variable {J : Module.End ℝ U}

theorem mem_posSpace {x : U} : x ∈ posSpace J ↔ J x = x := by
  simp [posSpace, sub_eq_zero]

theorem mem_negSpace {x : U} : x ∈ negSpace J ↔ J x = -x := by
  simp [negSpace, add_eq_zero_iff_eq_neg]

/-- The sign spaces of a symmetric operator are orthogonal. -/
theorem posSpace_isOrtho_negSpace (hJs : J.IsSymmetric) : posSpace J ⟂ negSpace J := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rw [mem_posSpace] at hx
  rw [mem_negSpace] at hy
  have h : ⟪J x, y⟫ = ⟪x, J y⟫ := hJs x y
  rw [hx, hy, inner_neg_right] at h
  linarith

/-- The sign spaces of an involution are complementary. -/
theorem isCompl_posSpace_negSpace (hJ : J * J = 1) : IsCompl (posSpace J) (negSpace J) := by
  have hJJ : ∀ x, J (J x) = x := fun x => by
    rw [← mul_apply_eq_comp, hJ, one_apply_eq_self]
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    rw [mem_posSpace] at hx
    rw [mem_negSpace] at hy
    have h2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]; nth_rewrite 2 [hx.symm.trans hy]; exact add_neg_cancel x
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hp : (1 / 2 : ℝ) • (x + J x) ∈ posSpace J := by
      rw [mem_posSpace, map_smul, map_add, hJJ, add_comm]
    have hn : (1 / 2 : ℝ) • (x - J x) ∈ negSpace J := by
      rw [mem_negSpace, map_smul, map_sub, hJJ, ← smul_neg, neg_sub]
    have hx : x = (1 / 2 : ℝ) • (x + J x) + (1 / 2 : ℝ) • (x - J x) := by
      rw [← smul_add]; module
    rw [hx]
    exact Submodule.add_mem_sup hp hn

/-- A map commuting with `J` preserves its sign spaces. -/
theorem map_mem_posSpace_of_commute {K : Module.End ℝ U} (hK : K * J = J * K) {x : U}
    (hx : x ∈ posSpace J) : K x ∈ posSpace J := by
  rw [mem_posSpace] at hx ⊢
  rw [← mul_apply_eq_comp, ← hK, mul_apply_eq_comp, hx]

theorem map_mem_negSpace_of_commute {K : Module.End ℝ U} (hK : K * J = J * K) {x : U}
    (hx : x ∈ negSpace J) : K x ∈ negSpace J := by
  rw [mem_negSpace] at hx ⊢
  rw [← mul_apply_eq_comp, ← hK, mul_apply_eq_comp, hx, map_neg]

/-- A map anticommuting with `J` exchanges its sign spaces. -/
theorem map_mem_negSpace_of_anticommute {K : Module.End ℝ U} (hK : K * J = -(J * K)) {x : U}
    (hx : x ∈ posSpace J) : K x ∈ negSpace J := by
  rw [mem_posSpace] at hx
  rw [mem_negSpace]
  have := congrArg (fun T : Module.End ℝ U => T x) hK
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, hx] at this
  nth_rewrite 2 [this]; rw [neg_neg]

theorem map_mem_posSpace_of_anticommute {K : Module.End ℝ U} (hK : K * J = -(J * K)) {x : U}
    (hx : x ∈ negSpace J) : K x ∈ posSpace J := by
  rw [mem_negSpace] at hx
  rw [mem_posSpace]
  have := congrArg (fun T : Module.End ℝ U => T x) hK
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, hx, map_neg] at this
  rw [← neg_neg (J (K x)), ← this, neg_neg]

end SignSpaces

/-! ### Diagonal and off-diagonal parts relative to an involution -/

section Split

/-- The part of `M` commuting with `J`: `D = (M + J M J) / 2`, as a linear function of `M`. -/
noncomputable def diagPart (J : Module.End ℝ U) : Module.End ℝ U →ₗ[ℝ] Module.End ℝ U where
  toFun M := (1 / 2 : ℝ) • (M + J * M * J)
  map_add' M N := by simp only [mul_add, add_mul]; module
  map_smul' c M := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]; module

/-- The part of `M` anticommuting with `J`: `H = (M - J M J) / 2`, as a linear function of `M`. -/
noncomputable def offDiagPart (J : Module.End ℝ U) : Module.End ℝ U →ₗ[ℝ] Module.End ℝ U where
  toFun M := (1 / 2 : ℝ) • (M - J * M * J)
  map_add' M N := by simp only [mul_add, add_mul]; module
  map_smul' c M := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]; module

variable {J M : Module.End ℝ U}

theorem diagPart_apply : diagPart J M = (1 / 2 : ℝ) • (M + J * M * J) := rfl

theorem offDiagPart_apply : offDiagPart J M = (1 / 2 : ℝ) • (M - J * M * J) := rfl

/-- `M = D + H`. -/
theorem diagPart_add_offDiagPart : diagPart J M + offDiagPart J M = M := by
  rw [diagPart_apply, offDiagPart_apply]; module

/-- `D` commutes with the involution `J`. -/
theorem diagPart_commute (hJ : J * J = 1) : J * diagPart J M = diagPart J M * J := by
  rw [diagPart_apply, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  congr 1
  rw [add_comm]
  congr 1
  · rw [← mul_assoc, ← mul_assoc, hJ, one_mul]
  · rw [mul_assoc, mul_assoc, hJ, mul_one]

/-- `H` anticommutes with the involution `J`. -/
theorem offDiagPart_anticommute (hJ : J * J = 1) :
    J * offDiagPart J M = -(offDiagPart J M * J) := by
  rw [offDiagPart_apply, mul_smul_comm, smul_mul_assoc, ← smul_neg, mul_sub, sub_mul]
  congr 1
  have h1 : J * (J * M * J) = M * J := by rw [← mul_assoc, ← mul_assoc, hJ, one_mul]
  have h2 : J * M * J * J = J * M := by rw [mul_assoc, hJ, mul_one]
  rw [h1, h2]; abel

/-- `D` is symmetric when `J` and `M` are. -/
theorem diagPart_isSymmetric (hJs : J.IsSymmetric) (hM : M.IsSymmetric) :
    (diagPart J M).IsSymmetric := by
  intro x y
  simp only [diagPart_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
    inner_smul_left, inner_smul_right, inner_add_left, inner_add_right]
  rw [hM x y, hJs, hM, hJs]
  simp

/-- `H` is symmetric when `J` and `M` are. -/
theorem offDiagPart_isSymmetric (hJs : J.IsSymmetric) (hM : M.IsSymmetric) :
    (offDiagPart J M).IsSymmetric := by
  intro x y
  simp only [offDiagPart_apply, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
  rw [hM x y, hJs, hM, hJs]
  simp

/-- `H² + D² = (M² + J M² J) / 2`. -/
theorem offDiagPart_sq_add_diagPart_sq (hJ : J * J = 1) :
    offDiagPart J M * offDiagPart J M + diagPart J M * diagPart J M =
      (1 / 2 : ℝ) • (M * M + J * (M * M) * J) := by
  rw [offDiagPart_apply, diagPart_apply]
  simp only [smul_mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  have e1 : J * M * J * (J * M * J) = J * (M * M) * J := by
    simp only [← mul_assoc]; rw [mul_assoc (J * M) J J, hJ, mul_one]
  rw [e1]
  module

/-- If `K` anticommutes with `J` and with `M`, it anticommutes with `H`. -/
theorem offDiagPart_anticommute_of {K : Module.End ℝ U} (hKJ : K * J = -(J * K))
    (hKM : K * M = -(M * K)) : K * offDiagPart J M = -(offDiagPart J M * K) := by
  rw [offDiagPart_apply, mul_smul_comm, smul_mul_assoc, ← smul_neg, mul_sub, sub_mul]
  congr 1
  have : K * (J * M * J) = -(J * M * J * K) :=
    calc K * (J * M * J) = (K * J) * M * J := by simp only [mul_assoc]
      _ = -(J * (K * M) * J) := by rw [hKJ]; simp only [neg_mul, mul_assoc]
      _ = J * M * (K * J) := by rw [hKM]; simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = -(J * M * J * K) := by rw [hKJ]; simp only [mul_neg, mul_assoc]
  rw [hKM, this]; abel

/-- If `K` anticommutes with `J` and with `M`, it anticommutes with `D`. -/
theorem diagPart_anticommute_of {K : Module.End ℝ U} (hKJ : K * J = -(J * K))
    (hKM : K * M = -(M * K)) : K * diagPart J M = -(diagPart J M * K) := by
  rw [diagPart_apply, mul_smul_comm, smul_mul_assoc, ← smul_neg, mul_add, add_mul]
  congr 1
  have : K * (J * M * J) = -(J * M * J * K) :=
    calc K * (J * M * J) = (K * J) * M * J := by simp only [mul_assoc]
      _ = -(J * (K * M) * J) := by rw [hKJ]; simp only [neg_mul, mul_assoc]
      _ = J * M * (K * J) := by rw [hKM]; simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = -(J * M * J * K) := by rw [hKJ]; simp only [mul_neg, mul_assoc]
  rw [hKM, this]; abel

end Split

/-! ### The one-step interval estimate -/

section Step

/-- Expansion of `‖(s L + t M) u‖²`. -/
theorem norm_sq_smul_add_smul_apply (L M : Module.End ℝ U) (s t : ℝ) (u : U) :
    ‖(s • L + t • M) u‖ ^ 2 =
      s ^ 2 * ‖L u‖ ^ 2 + 2 * s * t * ⟪L u, M u⟫ + t ^ 2 * ‖M u‖ ^ 2 := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, norm_add_sq_real,
    norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp; ring

/-- The pair hypothesis of the interval estimate: the squared norms of `s L + t M` lie between
`α (s² + t² γ)` and `β (s² + t² γ)` times `‖u‖²`. -/
def PairBounds (L M : Module.End ℝ U) (α β γ : ℝ) : Prop :=
  ∀ (s t : ℝ) (u : U), α * (s ^ 2 + t ^ 2 * γ) * ‖u‖ ^ 2 ≤ ‖(s • L + t • M) u‖ ^ 2 ∧
    ‖(s • L + t • M) u‖ ^ 2 ≤ β * (s ^ 2 + t ^ 2 * γ) * ‖u‖ ^ 2

/-- The anticommutator bound behind the interval estimate: `4 ⟪L u, M u⟫² ≤ γ (β - α)² ‖u‖⁴`. -/
theorem four_inner_sq_le_of_pairBounds {L M : Module.End ℝ U} {α β γ : ℝ}
    (h : PairBounds L M α β γ) (u : U) :
    4 * ⟪L u, M u⟫ ^ 2 ≤ γ * (β - α) ^ 2 * ‖u‖ ^ 4 := by
  set X := ⟪L u, M u⟫
  set N := ‖u‖ ^ 2
  have hq : ∀ s : ℝ, 0 ≤ ((β - α) * N) * (s * s) + (-4 * X) * s + (β - α) * γ * N := by
    intro s
    have h1 := (h s 1 u).2
    have h2 := (h (-s) 1 u).1
    rw [norm_sq_smul_add_smul_apply] at h1 h2
    nlinarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  have : ‖u‖ ^ 4 = N ^ 2 := by rw [← pow_mul]
  rw [this]
  nlinarith

variable [FiniteDimensional ℝ U]

/-- The one-step bound on the discarded diagonal part. Under `PairBounds L M α β γ` with
`0 < α` and symmetric `L`, `M`, put `J = sign L` and `D = (M + J M J)/2`. Then
`‖D u‖² ≤ γ (β - α)² / (4 α) ‖u‖²`. (Proof of Lemma 4.1: testing the anticommutator on a
unit eigenvector of `D` inside a sign space of `J`.) -/
theorem diagPart_norm_sq_le {L M : Module.End ℝ U} (hL : L.IsSymmetric) (hM : M.IsSymmetric)
    {α β γ : ℝ} (hα : 0 < α) (h : PairBounds L M α β γ) (u : U) :
    ‖diagPart (signOp L) M u‖ ^ 2 ≤ γ * (β - α) ^ 2 / (4 * α) * ‖u‖ ^ 2 := by
  set J := signOp L
  have hlow : ∀ u, α * ‖u‖ ^ 2 ≤ ‖L u‖ ^ 2 := fun u => by
    simpa using (h 1 0 u).1
  have hJs : J.IsSymmetric := signOp_isSymmetric hL
  have hJ : J * J = 1 := signOp_mul_self hL hα hlow
  have hJJ : ∀ x, J (J x) = x := fun x => by
    rw [← mul_apply_eq_comp, hJ, one_apply_eq_self]
  have hJL : ∀ x, J (L x) = L (J x) := fun x => by
    rw [← mul_apply_eq_comp, signOp_mul_comm hL, mul_apply_eq_comp]
  set D := diagPart J M
  set H := offDiagPart J M
  have hDJ : ∀ x, J (D x) = D (J x) := fun x => by
    rw [← mul_apply_eq_comp, diagPart_commute hJ, mul_apply_eq_comp]
  have hHJ : ∀ x, J (H x) = -H (J x) := fun x => by
    rw [← mul_apply_eq_comp, offDiagPart_anticommute hJ]; rfl
  have hMDH : ∀ x, M x = D x + H x := fun x => by
    rw [← LinearMap.add_apply, diagPart_add_offDiagPart]
  -- eigenvectors of `D` inside a sign space of `J`
  have signed : ∀ (w : U) (l ε : ℝ), w ≠ 0 → D w = l • w → J w = ε • w → ε ^ 2 = 1 →
      l ^ 2 ≤ γ * (β - α) ^ 2 / (4 * α) := by
    intro w l ε hw hDw hJw hε
    have hLH : ⟪L w, H w⟫ = 0 := by
      have e := inner_map_map_of_involution hJs hJ (L w) (H w)
      rw [hJL, hHJ, hJw, map_smul, map_smul, inner_neg_right, inner_smul_left,
        inner_smul_right] at e
      simp only [conj_trivial] at e
      have : ε * ε = 1 := by rw [← sq]; exact hε
      rw [← mul_assoc, this, one_mul] at e
      linarith
    have hX : ⟪L w, M w⟫ = l * ⟪L w, w⟫ := by
      rw [hMDH, inner_add_right, hLH, hDw, inner_smul_right, add_zero]
    have hpos := mul_norm_pow_four_le_inner_signOp_sq hL hα.le hlow w
    have hJLw : ⟪J (L w), w⟫ = ε * ⟪L w, w⟫ := by
      rw [hJL, hJw, map_smul, inner_smul_left]; simp
    rw [hJLw, mul_pow, hε, one_mul] at hpos
    have hfour := four_inner_sq_le_of_pairBounds h w
    rw [hX, mul_pow] at hfour
    have hw4 : 0 < ‖w‖ ^ 4 := by positivity
    rw [le_div_iff₀ (by positivity)]
    have : l ^ 2 * (4 * α) * ‖w‖ ^ 4 ≤ γ * (β - α) ^ 2 * ‖w‖ ^ 4 := by
      nlinarith [sq_nonneg l]
    exact le_of_mul_le_mul_right this hw4
  have hDs : D.IsSymmetric := diagPart_isSymmetric hJs hM
  refine norm_sq_apply_le_of_eigen hDs ?_ u
  intro w l hw hDw
  -- split `w` into its components in the two sign spaces of `J`
  set wp := (1 / 2 : ℝ) • (w + J w)
  set wm := (1 / 2 : ℝ) • (w - J w)
  have hsplit : w = wp + wm := by simp only [wp, wm]; module
  have hJp : J wp = (1 : ℝ) • wp := by
    simp only [wp, map_smul, map_add, hJJ, one_smul]; rw [add_comm]
  have hJm : J wm = (-1 : ℝ) • wm := by
    simp only [wm, map_smul, map_sub, hJJ, neg_one_smul, ← smul_neg, neg_sub]
  have hDp : D wp = l • wp := by
    simp only [wp, map_smul, map_add, ← hDJ, hDw, smul_comm l (1 / 2 : ℝ), smul_add]
  have hDm : D wm = l • wm := by
    simp only [wm, map_smul, map_sub, ← hDJ, hDw, smul_comm l (1 / 2 : ℝ), smul_sub]
  by_cases hp : wp = 0
  · have hm : wm ≠ 0 := by
      intro hm; apply hw; rw [hsplit, hp, hm, add_zero]
    exact signed wm l (-1) hm hDm hJm (by norm_num)
  · exact signed wp l 1 hp hDp hJp (by norm_num)

/-- The one-step interval estimate for the retained off-diagonal part. Under `PairBounds L M α β γ`
with `0 < α` and symmetric `L`, `M`, put `J = sign L` and `H = (M - J M J)/2`. Then
`(α - (β - α)² / (4 α)) γ ‖u‖² ≤ ‖H u‖² ≤ β γ ‖u‖²`. (Proof of Lemma 4.1:
`H² + D² = (M² + J M² J)/2`.) -/
theorem offDiagPart_interval {L M : Module.End ℝ U} (hL : L.IsSymmetric) (hM : M.IsSymmetric)
    {α β γ : ℝ} (hα : 0 < α) (h : PairBounds L M α β γ) (u : U) :
    (α - (β - α) ^ 2 / (4 * α)) * γ * ‖u‖ ^ 2 ≤ ‖offDiagPart (signOp L) M u‖ ^ 2 ∧
      ‖offDiagPart (signOp L) M u‖ ^ 2 ≤ β * γ * ‖u‖ ^ 2 := by
  set J := signOp L
  have hlow : ∀ u, α * ‖u‖ ^ 2 ≤ ‖L u‖ ^ 2 := fun u => by
    simpa using (h 1 0 u).1
  have hJs : J.IsSymmetric := signOp_isSymmetric hL
  have hJ : J * J = 1 := signOp_mul_self hL hα hlow
  set D := diagPart J M with hDdef
  set H := offDiagPart J M with hHdef
  have hHs : H.IsSymmetric := offDiagPart_isSymmetric hJs hM
  have hDs : D.IsSymmetric := diagPart_isSymmetric hJs hM
  -- `‖H u‖² = (‖M u‖² + ‖M (J u)‖²)/2 - ‖D u‖²`
  have hid : ‖H u‖ ^ 2 = (1 / 2) * (‖M u‖ ^ 2 + ‖M (J u)‖ ^ 2) - ‖D u‖ ^ 2 := by
    have e := congrArg (fun T : Module.End ℝ U => ⟪T u, u⟫) (offDiagPart_sq_add_diagPart_sq
      (M := M) hJ)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, inner_add_left,
      inner_smul_left, ← hHdef, ← hDdef] at e
    rw [hHs (H u) u, hDs (D u) u, hM (M u) u, hJs _ u, hM (M (J u)) (J u)] at e
    simp only [real_inner_self_eq_norm_sq, conj_trivial] at e
    linarith
  have hMu := h 0 1 u
  have hMJu := h 0 1 (J u)
  simp only [zero_smul, one_smul, zero_add] at hMu hMJu
  rw [norm_map_of_involution hJs hJ] at hMJu
  have hD := diagPart_norm_sq_le hL hM hα h u
  have hD0 : 0 ≤ ‖D u‖ ^ 2 := sq_nonneg _
  constructor
  · rw [hid]
    have : (β - α) ^ 2 / (4 * α) * γ = γ * (β - α) ^ 2 / (4 * α) := by ring
    nlinarith
  · rw [hid]; nlinarith

end Step

/-! ### The interval estimate for a pencil -/

section Pencil

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Homogeneous squared bounds `α ‖v‖² ‖x‖² ≤ ‖P v x‖² ≤ β ‖v‖² ‖x‖²` for a pencil. -/
def IntervalBounds (P : V →ₗ[ℝ] Module.End ℝ U) (α β : ℝ) : Prop :=
  ∀ (v : V) (x : U), α * ‖v‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖P v x‖ ^ 2 ∧ ‖P v x‖ ^ 2 ≤ β * ‖v‖ ^ 2 * ‖x‖ ^ 2

/-- Homogeneous squared bounds `a B ‖v‖² ‖x‖² ≤ ‖P v x‖² ≤ B ‖v‖² ‖x‖²` for a pencil. -/
def Bounds (P : V →ₗ[ℝ] Module.End ℝ U) (a B : ℝ) : Prop := IntervalBounds P (a * B) B

variable [FiniteDimensional ℝ U]

/-- The residual pencil after one sign step at `v₀`: on `v₀ᗮ`, `z ↦ H(P z)`, the part of `P z`
anticommuting with `J = sign (P v₀)`. -/
noncomputable def residualPencil (P : V →ₗ[ℝ] Module.End ℝ U) (v₀ : V) :
    (ℝ ∙ v₀)ᗮ →ₗ[ℝ] Module.End ℝ U :=
  offDiagPart (signOp (P v₀)) ∘ₗ P ∘ₗ (ℝ ∙ v₀)ᗮ.subtype

theorem residualPencil_apply (P : V →ₗ[ℝ] Module.End ℝ U) (v₀ : V) (z : (ℝ ∙ v₀)ᗮ) :
    residualPencil P v₀ z = offDiagPart (signOp (P v₀)) (P z) := rfl

variable {P : V →ₗ[ℝ] Module.End ℝ U} {v₀ : V} {α β : ℝ}

omit [FiniteDimensional ℝ U] in
/-- The pair bounds for `P v₀` and `P z` with `z ⊥ v₀`, `‖v₀‖ = 1`. -/
theorem pairBounds_of_intervalBounds (hb : IntervalBounds P α β) (hv₀ : ‖v₀‖ = 1)
    (z : (ℝ ∙ v₀)ᗮ) : PairBounds (P v₀) (P z) α β (‖(z : V)‖ ^ 2) := by
  intro s t u
  have horth : ⟪v₀, (z : V)⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v₀) z.2
  have hn : ‖s • v₀ + t • (z : V)‖ ^ 2 = s ^ 2 + t ^ 2 * ‖(z : V)‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, horth,
      hv₀, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hP : (s • P v₀ + t • P z) = P (s • v₀ + t • (z : V)) := by
    rw [map_add, map_smul, map_smul]
  rw [hP, ← hn]
  exact hb _ u

/-- The sign `J = sign (P v₀)` at a unit `v₀` is a symmetric involution, when `0 < α`. -/
theorem signOp_pencil_mul_self (hP : ∀ v, (P v).IsSymmetric) (hα : 0 < α)
    (hb : IntervalBounds P α β) (hv₀ : ‖v₀‖ = 1) : signOp (P v₀) * signOp (P v₀) = 1 :=
  signOp_mul_self (hP v₀) hα fun u => by simpa [hv₀] using (hb v₀ u).1

/-- The residual pencil has symmetric values. -/
theorem residualPencil_isSymmetric (hP : ∀ v, (P v).IsSymmetric) (z : (ℝ ∙ v₀)ᗮ) :
    (residualPencil P v₀ z).IsSymmetric :=
  offDiagPart_isSymmetric (signOp_isSymmetric (hP v₀)) (hP z)

/-- The residual pencil anticommutes with `J = sign (P v₀)`. -/
theorem residualPencil_anticommute (hP : ∀ v, (P v).IsSymmetric) (hα : 0 < α)
    (hb : IntervalBounds P α β) (hv₀ : ‖v₀‖ = 1) (z : (ℝ ∙ v₀)ᗮ) :
    signOp (P v₀) * residualPencil P v₀ z = -(residualPencil P v₀ z * signOp (P v₀)) :=
  offDiagPart_anticommute (signOp_pencil_mul_self hP hα hb hv₀)

/-- A linear map anticommuting with every `P v` anticommutes with `sign (P v₀)` and with every
value of the residual pencil. -/
theorem residualPencil_anticommute_of (hP : ∀ v, (P v).IsSymmetric) {K : Module.End ℝ U}
    (hK : ∀ v, K * P v = -(P v * K)) (z : (ℝ ∙ v₀)ᗮ) :
    K * residualPencil P v₀ z = -(residualPencil P v₀ z * K) :=
  offDiagPart_anticommute_of (anticommute_signOp_of_anticommute (hP v₀) (hK v₀)) (hK z)

/-- The discarded diagonal parts are small:
`‖D(P z) u‖² ≤ ‖z‖² (β - α)² / (4 α) ‖u‖²`. -/
theorem diagPart_pencil_norm_sq_le (hP : ∀ v, (P v).IsSymmetric) (hα : 0 < α)
    (hb : IntervalBounds P α β) (hv₀ : ‖v₀‖ = 1) (z : (ℝ ∙ v₀)ᗮ) (u : U) :
    ‖diagPart (signOp (P v₀)) (P z) u‖ ^ 2 ≤ (β - α) ^ 2 / (4 * α) * ‖z‖ ^ 2 * ‖u‖ ^ 2 := by
  have := diagPart_norm_sq_le (hP v₀) (hP z) hα (pairBounds_of_intervalBounds hb hv₀ z) u
  have e : ‖(z : V)‖ = ‖z‖ := rfl
  rw [e] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The one-step interval estimate for a pencil: after the sign step at a unit `v₀`, the residual
pencil on `v₀ᗮ` satisfies the bounds with lower constant `α - (β - α)² / (4 α)` and the same
upper constant `β`. -/
theorem residualPencil_intervalBounds (hP : ∀ v, (P v).IsSymmetric) (hα : 0 < α)
    (hb : IntervalBounds P α β) (hv₀ : ‖v₀‖ = 1) :
    IntervalBounds (residualPencil P v₀) (α - (β - α) ^ 2 / (4 * α)) β := by
  intro z u
  have h := offDiagPart_interval (hP v₀) (hP z) hα (pairBounds_of_intervalBounds hb hv₀ z) u
  have e : ‖(z : V)‖ = ‖z‖ := rfl
  rw [e] at h
  rw [residualPencil_apply]
  exact h

/-- The one-step interval estimate in the `[a B, B]` form: if `Bounds P a B` with `0 < a`, `0 < B`,
then after the sign step at a unit `v₀` the residual pencil satisfies
`Bounds (residualPencil P v₀) (a - (1 - a)² / (4 a)) B`. -/
theorem residualPencil_bounds {a B : ℝ} (hP : ∀ v, (P v).IsSymmetric) (ha : 0 < a)
    (hB : 0 < B) (hb : Bounds P a B) (hv₀ : ‖v₀‖ = 1) :
    Bounds (residualPencil P v₀) (a - (1 - a) ^ 2 / (4 * a)) B := by
  have h := residualPencil_intervalBounds hP (mul_pos ha hB) hb hv₀
  have e : a * B - (B - a * B) ^ 2 / (4 * (a * B)) = (a - (1 - a) ^ 2 / (4 * a)) * B := by
    field_simp
  rw [e] at h
  exact h

end Pencil

/-! ### The rational ladder -/

section Ladder

/-- The lower constant after one sign step: `a ↦ a - (1 - a)² / (4 a)`. -/
noncomputable def ladderStep (a : ℝ) : ℝ := a - (1 - a) ^ 2 / (4 * a)

/-- `ladderStep` is monotone on the positive reals
(`a - (1 - a)²/(4a) = 3a/4 + 1/2 - 1/(4a)`). -/
theorem ladderStep_mono {a₀ a : ℝ} (h0 : 0 < a₀) (h : a₀ ≤ a) : ladderStep a₀ ≤ ladderStep a := by
  have ha : 0 < a := lt_of_lt_of_le h0 h
  have e : ∀ x : ℝ, 0 < x → ladderStep x = 3 * x / 4 + 1 / 2 - 1 / (4 * x) := by
    intro x hx; unfold ladderStep; field_simp; ring
  rw [e a₀ h0, e a ha]
  have : 1 / (4 * a) ≤ 1 / (4 * a₀) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem ladder_69_65 {a : ℝ} (h : 69 / 100 ≤ a) : 65 / 100 ≤ a - (1 - a) ^ 2 / (4 * a) := by
  have := ladderStep_mono (by norm_num) h
  unfold ladderStep at this; norm_num at this ⊢; linarith

theorem ladder_65_60 {a : ℝ} (h : 65 / 100 ≤ a) : 60 / 100 ≤ a - (1 - a) ^ 2 / (4 * a) := by
  have := ladderStep_mono (by norm_num) h
  unfold ladderStep at this; norm_num at this ⊢; linarith

theorem ladder_60_53 {a : ℝ} (h : 60 / 100 ≤ a) : 53 / 100 ≤ a - (1 - a) ^ 2 / (4 * a) := by
  have := ladderStep_mono (by norm_num) h
  unfold ladderStep at this; norm_num at this ⊢; linarith

theorem ladder_53_42 {a : ℝ} (h : 53 / 100 ≤ a) : 42 / 100 ≤ a - (1 - a) ^ 2 / (4 * a) := by
  have := ladderStep_mono (by norm_num) h
  unfold ladderStep at this; norm_num at this ⊢; linarith

theorem ladder_42_21 {a : ℝ} (h : 42 / 100 ≤ a) : 21 / 100 ≤ a - (1 - a) ^ 2 / (4 * a) := by
  have := ladderStep_mono (by norm_num) h
  unfold ladderStep at this; norm_num at this ⊢; linarith

end Ladder

end CubicRigidity
