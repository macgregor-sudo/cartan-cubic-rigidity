module

public import CubicRigidity.Tools.SignStep
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Rounding a symmetric pencil (Lemma 4.1)

Let `P : V →ₗ[ℝ] Module.End ℝ U` be a linear family of symmetric operators on a
finite-dimensional real inner product space `U`, with `q = finrank V` and
`|‖P v u‖² - ‖v‖² ‖u‖²| ≤ t ‖v‖² ‖u‖²` for some `0 ≤ t` with `q t < 1`. Fix an orthonormal basis
`(bᵢ)` of `V`. Rounding the slices `P bᵢ` one at a time (replace the current slice by its sign,
keep only the parts of the later slices that anticommute with that sign) gives an exact
pencil `Q` (`Q v * Q v = ‖v‖² • 1`) with

* the cost bound (4.1), where `‖·‖_HS` is the Frobenius norm:
  `∑ᵢ ‖P bᵢ - Q bᵢ‖²_HS ≤ p ∑_{j<q} (r_j² + (q - 1 - j) b_j²)`, `p = finrank U`;
* the operator bound (4.2):
  `‖(P v - Q v) u‖ ≤ (r_{q-1} + ∑_{j<q-1} √(r_j² + b_j²)) ‖v‖ ‖u‖`;
* preservation of anticommutation: a map anticommuting with every `P v` anticommutes with every
  `Q v`.

Here `t_j = t / (1 - j t)`, `r_j = 1 - √(1 - t_j)` and `b_j = t_j / √(1 - t_j)`.

## Main results

* `CubicRigidity.hsSq`: the squared Frobenius norm as a sum over an orthonormal basis, with
  `hsSq_eq_of_basis` (basis independence) and the Pythagoras rule `hsSq_add_of_commute`.
* `CubicRigidity.exists_round_slices`: the rounding lemma for a finite list of slices (the
  induction on the number of slices).
* `CubicRigidity.exists_round_pencil`: Lemma 4.1 for a pencil with a fixed orthonormal
  coefficient basis.
* `CubicRigidity.mul_add_mul_eq_inner_smul`: an exact pencil satisfies the Clifford relations
  `Q x Q y + Q y Q x = 2 ⟪x, y⟫`.

## References

The proof follows Lemma 4.1 of the paper. The one-step estimate is in
`CubicRigidity.Tools.SignStep`.
-/

@[expose] public section

namespace CubicRigidity

open Module RealInnerProductSpace

/-! ### The constants of the rounding lemma -/

section Constants

/-- The bound `t_j = ε / (1 - j ε)` on the relative error after `j` steps of the rounding, `j`
counted from zero. Here `ε` is the `t` of Lemma 4.1. -/
noncomputable def roundT (ε : ℝ) (j : ℕ) : ℝ := ε / (1 - (j : ℝ) * ε)

/-- Change of the chosen slice at the `j`-th step: `r_j = 1 - √(1 - t_j)`. -/
noncomputable def roundR (ε : ℝ) (j : ℕ) : ℝ := 1 - Real.sqrt (1 - roundT ε j)

/-- Operator cost of a discarded diagonal block at the `j`-th step: `b_j = t_j / √(1 - t_j)`. -/
noncomputable def roundB (ε : ℝ) (j : ℕ) : ℝ := roundT ε j / Real.sqrt (1 - roundT ε j)

/-- The right side of (4.1) without the factor `p`:
`∑_{j<q} (r_j² + (q - 1 - j) b_j²)`. -/
noncomputable def costBound (ε : ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ Finset.range q, (roundR ε j ^ 2 + ((q - 1 - j : ℕ) : ℝ) * roundB ε j ^ 2)

/-- The right side of (4.2): `r_{q-1} + ∑_{j<q-1} √(r_j² + b_j²)`. -/
noncomputable def opBound (ε : ℝ) (q : ℕ) : ℝ :=
  roundR ε (q - 1) + ∑ j ∈ Finset.range (q - 1), Real.sqrt (roundR ε j ^ 2 + roundB ε j ^ 2)

theorem roundT_zero (ε : ℝ) : roundT ε 0 = ε := by simp [roundT]

/-- The error bounds form a semigroup: starting the recursion at `t₁ = ε / (1 - ε)` shifts the index
by one, `t_j(t₁) = t_{j+1}(ε)`. -/
theorem roundT_roundT_one {ε : ℝ} (h : ε ≠ 1) (j : ℕ) :
    roundT (roundT ε 1) j = roundT ε (j + 1) := by
  have ha : (1 : ℝ) - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  simp only [roundT, Nat.cast_one, one_mul, Nat.cast_add]
  rw [show (1 : ℝ) - (j : ℝ) * (ε / (1 - ε)) = (1 - ε - j * ε) / (1 - ε) by field_simp,
    div_div_div_cancel_right₀ ha]
  congr 1; ring

theorem roundR_roundT_one {ε : ℝ} (h : ε ≠ 1) (j : ℕ) :
    roundR (roundT ε 1) j = roundR ε (j + 1) := by
  simp only [roundR, roundT_roundT_one h]

theorem roundB_roundT_one {ε : ℝ} (h : ε ≠ 1) (j : ℕ) :
    roundB (roundT ε 1) j = roundB ε (j + 1) := by
  simp only [roundB, roundT_roundT_one h]

theorem roundT_nonneg {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : (j : ℝ) * ε ≤ 1) :
    0 ≤ roundT ε j :=
  div_nonneg hε (by linarith)

theorem roundR_nonneg {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : (j : ℝ) * ε ≤ 1) :
    0 ≤ roundR ε j := by
  have := roundT_nonneg hε hj
  have : Real.sqrt (1 - roundT ε j) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  unfold roundR; linarith

theorem roundB_nonneg {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : (j : ℝ) * ε ≤ 1) :
    0 ≤ roundB ε j :=
  div_nonneg (roundT_nonneg hε hj) (Real.sqrt_nonneg _)

/-- The recursion for the cost constant: the first step contributes `r₀² + n b₀²`, the rest is
the cost constant of the residual pencil with error bound `t₁`. -/
theorem costBound_succ {ε : ℝ} (h : ε ≠ 1) (n : ℕ) :
    costBound ε (n + 1) =
      roundR ε 0 ^ 2 + (n : ℝ) * roundB ε 0 ^ 2 + costBound (roundT ε 1) n := by
  unfold costBound
  rw [Finset.sum_range_succ']
  simp only [roundR_roundT_one h, roundB_roundT_one h]
  have e : ∀ j ∈ Finset.range n,
      roundR ε (j + 1) ^ 2 + ((n + 1 - 1 - (j + 1) : ℕ) : ℝ) * roundB ε (j + 1) ^ 2 =
        roundR ε (j + 1) ^ 2 + ((n - 1 - j : ℕ) : ℝ) * roundB ε (j + 1) ^ 2 := by
    intro j _
    congr 3; omega
  rw [Finset.sum_congr rfl e]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  ring

theorem opBound_one (ε : ℝ) : opBound ε 1 = roundR ε 0 := by
  simp [opBound]

/-- The recursion for the operator constant. -/
theorem opBound_succ_succ {ε : ℝ} (h : ε ≠ 1) (n : ℕ) :
    opBound ε (n + 2) =
      Real.sqrt (roundR ε 0 ^ 2 + roundB ε 0 ^ 2) + opBound (roundT ε 1) (n + 1) := by
  unfold opBound
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, roundR_roundT_one h,
    roundB_roundT_one h]
  rw [Finset.sum_range_succ']
  ring

theorem opBound_nonneg {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : (n : ℝ) * ε ≤ 1) :
    0 ≤ opBound ε n := by
  unfold opBound
  have hle : ((n - 1 : ℕ) : ℝ) * ε ≤ 1 := by
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    nlinarith
  have := roundR_nonneg hε hle
  have : 0 ≤ ∑ j ∈ Finset.range (n - 1), Real.sqrt (roundR ε j ^ 2 + roundB ε j ^ 2) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  linarith

end Constants

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-! ### Frobenius norms as basis sums -/

section HilbertSchmidt

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The squared Frobenius norm `‖A‖²_HS` of `A`, computed in the orthonormal basis `c`:
`∑ₖ ‖A cₖ‖²`. It does not depend on the basis (`hsSq_eq_of_basis`). -/
noncomputable def hsSq (c : OrthonormalBasis ι ℝ U) (A : Module.End ℝ U) : ℝ :=
  ∑ k, ‖A (c k)‖ ^ 2

variable [FiniteDimensional ℝ U]

/-- `∑ₖ ‖A cₖ‖² = ∑ₗ ‖A* c'ₗ‖²` for any two orthonormal bases `c`, `c'`. -/
theorem hsSq_eq_sum_adjoint (c : OrthonormalBasis ι ℝ U) (c' : OrthonormalBasis κ ℝ U)
    (A : Module.End ℝ U) : hsSq c A = ∑ l, ‖LinearMap.adjoint A (c' l)‖ ^ 2 := by
  unfold hsSq
  simp_rw [norm_sq_eq_sum_inner_sq c' (A _), norm_sq_eq_sum_inner_sq c (LinearMap.adjoint A _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← LinearMap.adjoint_inner_left, real_inner_comm]

/-- Basis independence of the squared Frobenius norm. -/
theorem hsSq_eq_of_basis (c : OrthonormalBasis ι ℝ U) (c' : OrthonormalBasis κ ℝ U)
    (A : Module.End ℝ U) : hsSq c A = hsSq c' A := by
  rw [hsSq_eq_sum_adjoint c c', hsSq_eq_sum_adjoint c' c']

/-- Multiplying on either side by a symmetric involution does not change the Frobenius
norm. -/
theorem hsSq_mul_mul_of_involution (c : OrthonormalBasis ι ℝ U) {J : Module.End ℝ U}
    (hJs : J.IsSymmetric) (hJ : J * J = 1) (A : Module.End ℝ U) :
    hsSq c (J * A * J) = hsSq c A := by
  have h1 : hsSq c (J * (A * J)) = hsSq c (A * J) := by
    unfold hsSq
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_apply_eq_comp, norm_map_of_involution hJs hJ]
  have h2 : hsSq c (A * J) = hsSq c A := by
    rw [hsSq_eq_sum_adjoint c c, hsSq_eq_sum_adjoint c c A]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Module.End.mul_eq_comp, LinearMap.adjoint_comp, hJs.adjoint_eq, LinearMap.comp_apply,
      norm_map_of_involution hJs hJ]
  rw [mul_assoc, h1, h2]

/-- Pythagoras for squared Frobenius norms: a part commuting with a symmetric involution `J` is
Frobenius orthogonal to a part anticommuting with `J`. -/
theorem hsSq_add_of_commute (c : OrthonormalBasis ι ℝ U) {J X Y : Module.End ℝ U}
    (hJs : J.IsSymmetric) (hJ : J * J = 1) (hX : J * X = X * J) (hY : J * Y = -(Y * J)) :
    hsSq c (X + Y) = hsSq c X + hsSq c Y := by
  have hflip : J * (X + Y) * J = X - Y := by
    rw [mul_add, add_mul, hX, hY, mul_assoc, hJ, neg_mul, mul_assoc, hJ, mul_one, mul_one,
      sub_eq_add_neg]
  have heq : hsSq c (X + Y) = hsSq c (X - Y) := by
    rw [← hflip, hsSq_mul_mul_of_involution c hJs hJ]
  have hpar : hsSq c (X + Y) + hsSq c (X - Y) = 2 * (hsSq c X + hsSq c Y) := by
    unfold hsSq
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.add_apply, LinearMap.sub_apply, parallelogram_law_with_norm ℝ]
  linarith

omit [FiniteDimensional ℝ U] in
/-- If `‖A u‖² ≤ C ‖u‖²` for all `u`, then `‖A‖²_HS ≤ (finrank U) C`. -/
theorem hsSq_le_of_norm_sq_le (c : OrthonormalBasis ι ℝ U) {A : Module.End ℝ U} {C : ℝ}
    (h : ∀ u, ‖A u‖ ^ 2 ≤ C * ‖u‖ ^ 2) : hsSq c A ≤ finrank ℝ U * C := by
  unfold hsSq
  calc ∑ k, ‖A (c k)‖ ^ 2 ≤ ∑ _k : ι, C := Finset.sum_le_sum fun k _ => by
        simpa [c.orthonormal.1 k] using h (c k)
    _ = finrank ℝ U * C := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          finrank_eq_card_basis c.toBasis]

end HilbertSchmidt

/-! ### Linear combinations of slices -/

section Comb

variable {n : ℕ}

/-- The pencil on coefficient vectors: `comb L a = ∑ᵢ aᵢ Lᵢ`. -/
def comb (L : Fin n → Module.End ℝ U) (a : Fin n → ℝ) : Module.End ℝ U := ∑ i, a i • L i

/-- Squared bounds `(1 - s) |a|² ‖u‖² ≤ ‖(∑ aᵢ Lᵢ) u‖² ≤ (1 + s) |a|² ‖u‖²` on a list of
slices. -/
def SliceBounds (L : Fin n → Module.End ℝ U) (s : ℝ) : Prop :=
  ∀ (a : Fin n → ℝ) (u : U), (1 - s) * (∑ i, a i ^ 2) * ‖u‖ ^ 2 ≤ ‖comb L a u‖ ^ 2 ∧
    ‖comb L a u‖ ^ 2 ≤ (1 + s) * (∑ i, a i ^ 2) * ‖u‖ ^ 2

theorem comb_succ (L : Fin (n + 1) → Module.End ℝ U) (a : Fin (n + 1) → ℝ) :
    comb L a = a 0 • L 0 + comb (fun i => L i.succ) (fun i => a i.succ) := by
  simp only [comb, Fin.sum_univ_succ]

theorem comb_smul (L : Fin n → Module.End ℝ U) (t : ℝ) (a : Fin n → ℝ) :
    comb L (t • a) = t • comb L a := by
  simp only [comb, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem map_comb (f : Module.End ℝ U →ₗ[ℝ] Module.End ℝ U) (L : Fin n → Module.End ℝ U)
    (a : Fin n → ℝ) : f (comb L a) = comb (fun i => f (L i)) a := by
  simp only [comb, map_sum, map_smul]

theorem comb_single [DecidableEq (Fin n)] (L : Fin n → Module.End ℝ U) (i : Fin n) :
    comb L (Pi.single i 1) = L i := by
  simp [comb, Pi.single_apply]

theorem comb_sub (L Q : Fin n → Module.End ℝ U) (a : Fin n → ℝ) :
    comb L a - comb Q a = comb (fun i => L i - Q i) a := by
  simp only [comb, ← Finset.sum_sub_distrib, smul_sub]

theorem comb_isSymmetric {L : Fin n → Module.End ℝ U} (hL : ∀ i, (L i).IsSymmetric)
    (a : Fin n → ℝ) : (comb L a).IsSymmetric := by
  intro x y
  simp only [comb, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, hL _ x y, conj_trivial]

/-- A map anticommuting with every slice anticommutes with every combination. -/
theorem comb_anticommute {K : Module.End ℝ U} {L : Fin n → Module.End ℝ U}
    (hK : ∀ i, K * L i = -(L i * K)) (a : Fin n → ℝ) : K * comb L a = -(comb L a * K) := by
  simp only [comb, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hK,
    smul_neg, Finset.sum_neg_distrib]

theorem sum_sq_succ (a : Fin (n + 1) → ℝ) :
    ∑ i, a i ^ 2 = a 0 ^ 2 + ∑ i : Fin n, a i.succ ^ 2 :=
  Fin.sum_univ_succ _

end Comb

/-- Cauchy–Schwarz in the plane: `x r + y b ≤ √(r² + b²) √(x² + y²)`. -/
theorem mul_add_mul_le_sqrt_mul_sqrt (x y r b : ℝ) :
    x * r + y * b ≤ Real.sqrt (r ^ 2 + b ^ 2) * Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  nlinarith [sq_nonneg (x * b - y * r)]

/-! ### The induction on the number of slices -/

section Induction

variable [FiniteDimensional ℝ U] {n : ℕ}

omit [FiniteDimensional ℝ U] in
/-- The pair bounds of `SignStep` for the first slice and a combination of the later ones. -/
theorem pairBounds_of_sliceBounds {L : Fin (n + 1) → Module.End ℝ U} {s : ℝ}
    (hb : SliceBounds L s) (w : Fin n → ℝ) :
    PairBounds (L 0) (comb (fun i => L i.succ) w) (1 - s) (1 + s) (∑ i, w i ^ 2) := by
  intro x y u
  have h := hb (Fin.cons x (y • w)) u
  rw [comb_succ, sum_sq_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  have e1 : (fun i : Fin n => (y • w) i) = y • w := rfl
  rw [e1, comb_smul] at h
  have e2 : ∑ i : Fin n, (y • w) i ^ 2 = y ^ 2 * ∑ i, w i ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [e2] at h
  exact h

/-- **Rounding lemma for a list of slices.** Let `L₀, …, L_{n-1}` be symmetric operators whose
combinations satisfy `SliceBounds L s` with `0 ≤ s` and `n s < 1`. Then there are symmetric `Qᵢ`
whose combinations square to `|a|²` (an exact pencil), with squared Frobenius cost at most
`p · costBound s n`, operator error at most `opBound s n`, and such that every map anticommuting
with all `Lᵢ` anticommutes with all `Qᵢ`. (Proof of Lemma 4.1: `Q₀ = sign L₀`; the later
slices are replaced by their parts anticommuting with `Q₀`, and the error bound becomes
`t₁ = s / (1 - s)`.) -/
theorem exists_round_slices {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ U) :
    ∀ (n : ℕ) (s : ℝ) (L : Fin n → Module.End ℝ U), 0 ≤ s → (n : ℝ) * s < 1 →
      (∀ i, (L i).IsSymmetric) → SliceBounds L s →
      ∃ Q : Fin n → Module.End ℝ U, (∀ i, (Q i).IsSymmetric) ∧
        (∀ a : Fin n → ℝ, comb Q a * comb Q a = (∑ i, a i ^ 2) • (1 : Module.End ℝ U)) ∧
        (∑ i, hsSq c (L i - Q i) ≤ finrank ℝ U * costBound s n) ∧
        (∀ (a : Fin n → ℝ) (u : U),
          ‖(comb L a - comb Q a) u‖ ≤ opBound s n * Real.sqrt (∑ i, a i ^ 2) * ‖u‖) ∧
        (∀ K : Module.End ℝ U, (∀ i, K * L i = -(L i * K)) → ∀ i, K * Q i = -(Q i * K)) := by
  intro n
  induction n with
  | zero =>
    intro s L hs _ _ _
    refine ⟨fun _ => 0, fun i => i.elim0, fun a => ?_, ?_, fun a u => ?_, fun _ _ i => i.elim0⟩
    · simp [comb]
    · simp [costBound]
    · simp only [comb, Finset.univ_eq_empty, Finset.sum_empty, sub_self, LinearMap.zero_apply,
        norm_zero]
      exact mul_nonneg (mul_nonneg (opBound_nonneg hs (by simp)) (Real.sqrt_nonneg _))
        (norm_nonneg _)
  | succ n ih =>
    intro s L hs hns hL hb
    -- the error bound `s` and the next one `s' = s / (1 - s)`
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at hns
    have hs1 : s < 1 := by nlinarith
    have hα : 0 < 1 - s := by linarith
    have hs_ne : s ≠ 1 := ne_of_lt hs1
    set s' := roundT s 1 with hs'
    have hs'eq : s' = s / (1 - s) := by simp [hs', roundT]
    have hs'0 : 0 ≤ s' := by rw [hs'eq]; exact div_nonneg hs hα.le
    have hss' : s ≤ s' := by
      rw [hs'eq, le_div_iff₀ hα]; nlinarith
    have hns' : (n : ℝ) * s' < 1 := by
      rw [hs'eq, ← mul_div_assoc, div_lt_one hα]; linarith
    -- the first slice and its sign `J`
    set Lt : Fin n → Module.End ℝ U := fun i => L i.succ with hLt
    set J := signOp (L 0) with hJdef
    have hpair := pairBounds_of_sliceBounds hb
    have hlow : ∀ u, (1 - s) * ‖u‖ ^ 2 ≤ ‖L 0 u‖ ^ 2 := fun u => by
      simpa using (hpair 0 1 0 u).1
    have hup : ∀ u, ‖L 0 u‖ ^ 2 ≤ (1 + s) * ‖u‖ ^ 2 := fun u => by
      simpa using (hpair 0 1 0 u).2
    have hJs : J.IsSymmetric := signOp_isSymmetric (hL 0)
    have hJ : J * J = 1 := signOp_mul_self (hL 0) hα hlow
    have hLts : ∀ i, (Lt i).IsSymmetric := fun i => hL i.succ
    -- the residual slices: the parts of the later slices anticommuting with `J`
    set L' : Fin n → Module.End ℝ U := fun i => offDiagPart J (Lt i) with hL'
    have hL's : ∀ i, (L' i).IsSymmetric := fun i => offDiagPart_isSymmetric hJs (hLts i)
    have hcombL' : ∀ w, comb L' w = offDiagPart J (comb Lt w) := fun w => (map_comb _ _ _).symm
    have hb' : SliceBounds L' s' := by
      intro w u
      have h := offDiagPart_interval (hL 0) (comb_isSymmetric hLts w) hα (hpair w) u
      rw [hcombL']
      have e : 1 - s - ((1 + s) - (1 - s)) ^ 2 / (4 * (1 - s)) = 1 - s' := by
        rw [hs'eq]; field_simp; ring
      rw [e] at h
      have hγ : 0 ≤ (∑ i, w i ^ 2) * ‖u‖ ^ 2 := by positivity
      refine ⟨h.1, ?_⟩
      nlinarith [h.2, mul_nonneg (sub_nonneg.2 hss') hγ]
    obtain ⟨Q', hQ's, hQ'sq, hQ'cost, hQ'op, hQ'anti⟩ := ih s' L' hs'0 hns' hL's hb'
    have hJQ' : ∀ i, J * Q' i = -(Q' i * J) :=
      hQ'anti J fun i => offDiagPart_anticommute hJ
    -- the discarded diagonal parts are small
    have hb0 : roundB s 0 ^ 2 = ((1 + s) - (1 - s)) ^ 2 / (4 * (1 - s)) := by
      simp only [roundB, roundT_zero, div_pow, Real.sq_sqrt hα.le]
      field_simp; ring
    have hr0 : roundR s 0 = 1 - Real.sqrt (1 - s) := by simp [roundR, roundT_zero]
    have hDw : ∀ (w : Fin n → ℝ) (u : U), ‖diagPart J (comb Lt w) u‖ ^ 2 ≤
        (roundB s 0 * Real.sqrt (∑ i, w i ^ 2) * ‖u‖) ^ 2 := by
      intro w u
      have h := diagPart_norm_sq_le (hL 0) (comb_isSymmetric hLts w) hα (hpair w) u
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hb0]
      calc _ ≤ _ := h
        _ = _ := by ring
    refine ⟨Fin.cons J Q', ?_, ?_, ?_, ?_, ?_⟩
    · -- symmetry
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJs
      · simpa using hQ's i
    · -- exact pencil
      intro a
      rw [comb_succ, sum_sq_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hX := comb_anticommute hJQ' (fun i => a i.succ)
      have hXX := hQ'sq (fun i => a i.succ)
      set X := comb Q' fun i => a i.succ
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hJ, hX, hXX]
      rw [add_smul, smul_add, smul_neg, smul_smul, sq]
      abel
    · -- Frobenius cost
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hr : hsSq c (L 0 - J) ≤ finrank ℝ U * roundR s 0 ^ 2 := by
        apply hsSq_le_of_norm_sq_le
        intro u
        have h := norm_sub_signOp_apply_le (hL 0) hs hs1 hlow hup u
        rw [hr0, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      have hD : ∀ i, hsSq c (diagPart J (Lt i)) ≤ finrank ℝ U * roundB s 0 ^ 2 := by
        intro i
        apply hsSq_le_of_norm_sq_le
        intro u
        have h := hDw (Pi.single i 1) u
        rw [comb_single] at h
        have e : ∑ j, (Pi.single i (1 : ℝ) : Fin n → ℝ) j ^ 2 = 1 := by
          simp [Pi.single_apply]
        rw [e, Real.sqrt_one, mul_one, mul_pow] at h
        exact h
      have hsplit : ∀ i, hsSq c (L i.succ - Q' i) =
          hsSq c (diagPart J (Lt i)) + hsSq c (L' i - Q' i) := by
        intro i
        rw [← hsSq_add_of_commute c hJs hJ (diagPart_commute hJ) ?_]
        · congr 1
          have := diagPart_add_offDiagPart (J := J) (M := Lt i)
          rw [hL']
          simp only
          rw [← add_sub_assoc, this]
        · rw [mul_sub, sub_mul, offDiagPart_anticommute hJ, hJQ']
          abel
      simp only [hsplit, Finset.sum_add_distrib]
      have hDsum : ∑ i, hsSq c (diagPart J (Lt i)) ≤ n * (finrank ℝ U * roundB s 0 ^ 2) := by
        calc _ ≤ ∑ _i : Fin n, finrank ℝ U * roundB s 0 ^ 2 := Finset.sum_le_sum fun i _ => hD i
          _ = _ := by simp
      rw [costBound_succ hs_ne]
      nlinarith [hQ'cost]
    · -- operator bound
      intro a u
      set w : Fin n → ℝ := fun i => a i.succ with hw
      have hdecomp : comb L a - comb (Fin.cons J Q') a =
          a 0 • (L 0 - J) + diagPart J (comb Lt w) + (comb L' w - comb Q' w) := by
        rw [hcombL' w]
        have hDH := diagPart_add_offDiagPart (J := J) (M := comb Lt w)
        set D := diagPart J (comb Lt w)
        set H := offDiagPart J (comb Lt w)
        rw [comb_succ, comb_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        change a 0 • L 0 + comb Lt w - (a 0 • J + comb Q' w) = _
        rw [← hDH, smul_sub]
        abel
      set S := ∑ i, w i ^ 2 with hS
      have hS0 : 0 ≤ S := by positivity
      have h1 : ‖(a 0 • (L 0 - J)) u‖ ≤ |a 0| * roundR s 0 * ‖u‖ := by
        rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc, hr0]
        exact mul_le_mul_of_nonneg_left (norm_sub_signOp_apply_le (hL 0) hs hs1 hlow hup u)
          (abs_nonneg _)
      have hb0n : 0 ≤ roundB s 0 := roundB_nonneg hs (by simp)
      have h2 : ‖diagPart J (comb Lt w) u‖ ≤ roundB s 0 * Real.sqrt S * ‖u‖ :=
        (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (hDw w u)
      have h3 := hQ'op w u
      have htot : ‖(comb L a - comb (Fin.cons J Q') a) u‖ ≤
          (|a 0| * roundR s 0 + roundB s 0 * Real.sqrt S +
            opBound s' n * Real.sqrt S) * ‖u‖ := by
        rw [hdecomp, LinearMap.add_apply, LinearMap.add_apply]
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        nlinarith [h1, h2, h3]
      refine htot.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [sum_sq_succ]
      have hO' : 0 ≤ opBound s' n := opBound_nonneg hs'0 hns'.le
      have hmono : Real.sqrt S ≤ Real.sqrt (a 0 ^ 2 + S) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a 0)])
      rcases n with _ | m
      · have hS' : S = 0 := by simp [hS]
        rw [hS', Real.sqrt_zero]
        simp only [mul_zero, add_zero, Finset.univ_eq_empty, Finset.sum_empty,
          Real.sqrt_sq_eq_abs, zero_add, opBound_one]
        rw [mul_comm]
      · rw [opBound_succ_succ hs_ne m]
        have hcs := mul_add_mul_le_sqrt_mul_sqrt |a 0| (Real.sqrt S) (roundR s 0) (roundB s 0)
        rw [sq_abs, Real.sq_sqrt hS0] at hcs
        nlinarith [mul_le_mul_of_nonneg_left hmono hO']
    · -- anticommutation is preserved
      intro K hK i
      have hKJ : K * J = -(J * K) := anticommute_signOp_of_anticommute (hL 0) (hK 0)
      have hKL' : ∀ i, K * L' i = -(L' i * K) := fun i => offDiagPart_anticommute_of hKJ (hK i.succ)
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hKJ
      · simpa using hQ'anti K hKL' i

end Induction

/-! ### The rounding lemma for a pencil -/

section Pencil

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An exact pencil satisfies the Clifford relations: if `Q v * Q v = ‖v‖² • 1` for all `v`,
then `Q x * Q y + Q y * Q x = (2 ⟪x, y⟫) • 1` (polarization). -/
theorem mul_add_mul_eq_inner_smul (Q : V →ₗ[ℝ] Module.End ℝ U)
    (hQ : ∀ v, Q v * Q v = ‖v‖ ^ 2 • (1 : Module.End ℝ U)) (x y : V) :
    Q x * Q y + Q y * Q x = (2 * ⟪x, y⟫) • (1 : Module.End ℝ U) := by
  have h := hQ (x + y)
  rw [map_add, add_mul, mul_add, mul_add, hQ x, hQ y, norm_add_sq_real] at h
  linear_combination (norm := module) h

variable [FiniteDimensional ℝ U]

/-- **Rounding a symmetric pencil** (Lemma 4.1). Let `P : V →ₗ[ℝ] Module.End ℝ U` have
symmetric values, `0 ≤ t`, `q t < 1` with `q = finrank V`, and
`|‖P v u‖² - ‖v‖² ‖u‖²| ≤ t ‖v‖² ‖u‖²`. Fix an orthonormal coefficient basis `(bᵢ)` of `V`.
Then there is an exact symmetric pencil `Q` (`Q v * Q v = ‖v‖² • 1`) with

* (4.1): `∑ᵢ ‖P bᵢ - Q bᵢ‖²_HS ≤ p ∑_{j<q} (r_j² + (q - 1 - j) b_j²)`, `p = finrank U`, the
  Frobenius norm computed in any orthonormal basis of `U`;
* (4.2): `‖(P v - Q v) u‖ ≤ (r_{q-1} + ∑_{j<q-1} √(r_j² + b_j²)) ‖v‖ ‖u‖`;
* every linear map anticommuting with all `P v` anticommutes with all `Q v` (in particular every
  orthogonal involution doing so).

Here `t_j = t / (1 - j t)`, `r_j = 1 - √(1 - t_j)`, `b_j = t_j / √(1 - t_j)`. -/
theorem exists_round_pencil (P : V →ₗ[ℝ] Module.End ℝ U) (hP : ∀ v, (P v).IsSymmetric)
    {t : ℝ} (ht0 : 0 ≤ t) (htq : (finrank ℝ V : ℝ) * t < 1)
    (hPt : ∀ v u, |‖P v u‖ ^ 2 - ‖v‖ ^ 2 * ‖u‖ ^ 2| ≤ t * ‖v‖ ^ 2 * ‖u‖ ^ 2)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ∃ Q : V →ₗ[ℝ] Module.End ℝ U, (∀ v, (Q v).IsSymmetric) ∧
      (∀ v, Q v * Q v = ‖v‖ ^ 2 • (1 : Module.End ℝ U)) ∧
      (∀ {κ : Type*} [Fintype κ] (c : OrthonormalBasis κ ℝ U),
        ∑ i, hsSq c (P (b i) - Q (b i)) ≤ finrank ℝ U * costBound t (finrank ℝ V)) ∧
      (∀ v u, ‖(P v - Q v) u‖ ≤ opBound t (finrank ℝ V) * ‖v‖ * ‖u‖) ∧
      (∀ K : Module.End ℝ U, (∀ v, K * P v = -(P v * K)) → ∀ v, K * Q v = -(Q v * K)) := by
  classical
  -- coordinates in the basis `b`, indexed by `Fin q`
  set q := finrank ℝ V with hqdef
  have hq : Fintype.card ι = q := (finrank_eq_card_basis b.toBasis).symm
  set e : ι ≃ Fin q := Fintype.equivFinOfCardEq hq
  set b' : OrthonormalBasis (Fin q) ℝ V := b.reindex e
  have hbb' : ∀ i, b i = b' (e i) := fun i => by
    rw [b.reindex_apply e, Equiv.symm_apply_apply]
  have hnorm : ∀ v, ‖v‖ ^ 2 = ∑ k, ⟪b' k, v⟫ ^ 2 := norm_sq_eq_sum_inner_sq b'
  have hcoef : ∀ (a : Fin q → ℝ) (j : Fin q), ⟪b' j, ∑ k, a k • b' k⟫ = a j :=
    fun a j => b'.orthonormal.inner_right_fintype a j
  have hsingle : ∀ j, (fun k => ⟪b' k, b' j⟫) = Pi.single j 1 := fun j => by
    funext k
    rw [orthonormal_iff_ite.mp b'.orthonormal k j]
    simp [Pi.single_apply]
  -- the slices
  set L : Fin q → Module.End ℝ U := fun k => P (b' k) with hL
  have hcombv : ∀ a : Fin q → ℝ, comb L a = P (∑ k, a k • b' k) := fun a => by
    simp [comb, L, map_sum, map_smul]
  have hPv : ∀ v, P v = comb L (fun k => ⟪b' k, v⟫) := fun v => by
    rw [hcombv, b'.sum_repr' v]
  have hSB : SliceBounds L t := by
    intro a u
    rw [hcombv]
    have h := hPt (∑ k, a k • b' k) u
    rw [hnorm (∑ k, a k • b' k)] at h
    simp only [hcoef] at h
    rw [abs_le] at h
    constructor <;> nlinarith [h.1, h.2]
  obtain ⟨Q', hQ's, hQ'sq, hQ'cost, hQ'op, hQ'anti⟩ :=
    exists_round_slices (stdOrthonormalBasis ℝ U) q t L ht0 htq (fun k => hP _) hSB
  -- the exact pencil
  let Q : V →ₗ[ℝ] Module.End ℝ U :=
    { toFun := fun v => comb Q' (fun k => ⟪b' k, v⟫)
      map_add' := fun x y => by
        simp only [comb, inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [comb, inner_smul_right, Finset.smul_sum, smul_smul, RingHom.id_apply] }
  have hQv : ∀ v, Q v = comb Q' (fun k => ⟪b' k, v⟫) := fun v => rfl
  refine ⟨Q, fun v => comb_isSymmetric hQ's _, fun v => ?_, ?_, fun v u => ?_, ?_⟩
  · rw [hQv, hQ'sq, ← hnorm]
  · intro κ _ c
    have e1 : ∀ i, P (b i) - Q (b i) = L (e i) - Q' (e i) := fun i => by
      rw [hQv, hbb', hsingle, comb_single]
    simp only [e1]
    rw [Equiv.sum_comp e (fun k => hsSq c (L k - Q' k))]
    simp only [hsSq_eq_of_basis c (stdOrthonormalBasis ℝ U)]
    exact hQ'cost
  · rw [hPv v, hQv]
    have h := hQ'op (fun k => ⟪b' k, v⟫) u
    rwa [← hnorm, Real.sqrt_sq (norm_nonneg v)] at h
  · intro K hK v
    rw [hQv]
    exact comb_anticommute (hQ'anti K fun k => hK _) _

end Pencil

end CubicRigidity
