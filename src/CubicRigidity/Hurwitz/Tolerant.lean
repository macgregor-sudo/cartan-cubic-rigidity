module

public import CartanCubicRigidity.Definitions
public import CubicRigidity.Tools.SignStep
public import CubicRigidity.Tools.Round
public import CubicRigidity.Tools.Hurwitz
public import CubicRigidity.Hurwitz.Tolerant.Pencil

/-!
# The tolerant Hurwitz theorem (Theorem 4.2)

Let `μ : ℝᵈ × ℝᵈ → ℝᵈ` be bilinear, `d ≥ 1`, with
`|‖μ(x, y)‖² - ‖x‖² ‖y‖²| ≤ ε ‖x‖² ‖y‖²`.

* If `ε ≤ 31/169`, then `d ∈ {1, 2, 4, 8}`. The doubled pencil `[[0, L_x*], [L_x, 0]]` with the
  grading `diag(I, -I)` adjoined is a symmetric pencil on `ℝ^{2d}` with `d + 1` coefficients
  and squared norms in `[1 - ε, 1 + ε]`; the dimension bound for such pencils applies since
  `(1 - ε)/(1 + ε) ≥ 69/100`.
* If `ε < 1/d` or `ε ≤ 1/16`, then `d ∈ {1, 2, 4, 8}`, `ε < 1/d`, and one exact
  length-multiplying `ν` satisfies the Frobenius bound and the operator bound of the paper
  (rounding the doubled pencil, Lemma 4.1), and for `ε ≤ 1/16` also
  `‖μ - ν‖_F / d ≤ 4ε` and `‖(μ - ν)(x, y)‖ ≤ 16ε` on unit vectors.
* The exact `ν` is the product of `ℝ, ℂ, ℍ` or `𝕆` up to three linear isometries
  (Hurwitz 1898), `tolerant_round_of`.

The dimension bound (`PencilDimStatement`) is taken as an explicit hypothesis here.

## Main results

* `CubicRigidity.tolerant_hurwitz_of`: the statement of `Challenge.CartanRigidity.tolerant_hurwitz`
  under `PencilDimStatement`.
* `CubicRigidity.tolerant_isotopy`: the exact product is a Hurwitz algebra product up
  to isometries.

## References

* A. Hurwitz, Über die Composition der quadratischen Formen von beliebig vielen Variabeln (1898).
* J. C. Baez, The octonions (2002), Theorem 1.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace Quaternion ThirteenPlanes.MarkedPlane.NativeOctonionEuclidean
open Module ThirteenPlanes.MarkedPlane

namespace CubicRigidity

/-- The dimension bound for a nearly isometric symmetric pencil, proved by the
five-direction argument: a pencil `P : V → End U` of symmetric operators with
`dim U = 2m`, `dim V = m + 1`, `m > 0`, `B > 0` and squared norms on unit pairs in `[0.69 B, B]` has
`m ∈ {1, 2, 4, 8}`. -/
def PencilDimStatement : Prop :=
  ∀ (U V : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (m : ℕ) (P : V →ₗ[ℝ] Module.End ℝ U) (B : ℝ), 0 < m → finrank ℝ U = 2 * m →
    finrank ℝ V = m + 1 → (∀ v, (P v).IsSymmetric) → 0 < B →
    (∀ v u, 69 / 100 * B * ‖v‖ ^ 2 * ‖u‖ ^ 2 ≤ ‖P v u‖ ^ 2 ∧
      ‖P v u‖ ^ 2 ≤ B * ‖v‖ ^ 2 * ‖u‖ ^ 2) →
    m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8

section Numerics

variable {ε : ℝ}

/-- For `0 ≤ ε ≤ 1/16` and `j ≤ 7`: `0 ≤ t_j ≤ 16ε/9`. -/
theorem roundT_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 16) {j : ℕ} (hj : j ≤ 7) :
    0 ≤ roundT ε j ∧ roundT ε j ≤ 16 / 9 * ε := by
  have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast hj
  have hden : 9 / 16 ≤ 1 - (j : ℝ) * ε := by nlinarith
  unfold roundT
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- For `0 ≤ ε ≤ 1/16` and `j ≤ 7`: `0 ≤ r_j ≤ 208ε/225` (from `r_j ≤ 0.52 t_j`). -/
theorem roundR_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 16) {j : ℕ} (hj : j ≤ 7) :
    0 ≤ roundR ε j ∧ roundR ε j ≤ 208 / 225 * ε := by
  obtain ⟨ht0, ht1⟩ := roundT_le h0 h1 hj
  set s := roundT ε j
  unfold roundR
  constructor
  · have := Real.sqrt_le_sqrt (show 1 - s ≤ 1 by linarith)
    rw [Real.sqrt_one] at this
    linarith
  · have hsq : (1 - 13 / 25 * s) ^ 2 ≤ 1 - s := by nlinarith
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by nlinarith)] at this
    nlinarith

/-- For `0 ≤ ε ≤ 1/16` and `j ≤ 7`: `b_j² ≤ 32ε²/9` (from `b_j² ≤ 9 t_j²/8`). -/
theorem roundB_sq_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 16) {j : ℕ} (hj : j ≤ 7) :
    roundB ε j ^ 2 ≤ 32 / 9 * ε ^ 2 := by
  obtain ⟨ht0, ht1⟩ := roundT_le h0 h1 hj
  set s := roundT ε j
  have hs : 8 / 9 ≤ 1 - s := by nlinarith
  unfold roundB
  rw [div_pow, Real.sq_sqrt (by linarith), div_le_iff₀ (by linarith)]
  have : s ^ 2 ≤ (16 / 9 * ε) ^ 2 := pow_le_pow_left₀ ht0 ht1 2
  nlinarith

/-- The Frobenius constant: for `d ∈ {1, 2, 4, 8}` and `0 ≤ ε ≤ 1/16`,
`∑_{j<d} (r_j² + (d-1-j) b_j²) ≤ 16 ε² d`. -/
theorem costBound_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 16) {d : ℕ}
    (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) :
    costBound ε d ≤ 16 * ε ^ 2 * d := by
  have hd8 : d ≤ 8 := by omega
  have hterm : ∀ j ∈ Finset.range d,
      roundR ε j ^ 2 + ((d - 1 - j : ℕ) : ℝ) * roundB ε j ^ 2 ≤
        (208 / 225 * ε) ^ 2 + ((d - 1 - j : ℕ) : ℝ) * (32 / 9 * ε ^ 2) := by
    intro j hj
    have hj7 : j ≤ 7 := by simp at hj; omega
    obtain ⟨hr0, hr1⟩ := roundR_le h0 h1 hj7
    gcongr
    exact roundB_sq_le h0 h1 hj7
  refine (Finset.sum_le_sum hterm).trans ?_
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp [Finset.sum_range_succ] <;> nlinarith [sq_nonneg ε]

/-- The operator constant: for `1 ≤ d ≤ 8` and `0 ≤ ε ≤ 1/16`,
`r_{d-1} + ∑_{j<d-1} √(r_j² + b_j²) ≤ 16 ε`. -/
theorem opBound_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 16) {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    opBound ε d ≤ 16 * ε := by
  have hterm : ∀ j ∈ Finset.range (d - 1),
      Real.sqrt (roundR ε j ^ 2 + roundB ε j ^ 2) ≤ 211 / 100 * ε := by
    intro j hj
    have hj7 : j ≤ 7 := by simp at hj; omega
    obtain ⟨hr0, hr1⟩ := roundR_le h0 h1 hj7
    have hb := roundB_sq_le h0 h1 hj7
    have hsq : roundR ε j ^ 2 + roundB ε j ^ 2 ≤ (211 / 100 * ε) ^ 2 := by
      have : roundR ε j ^ 2 ≤ (208 / 225 * ε) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
      nlinarith
    calc Real.sqrt (roundR ε j ^ 2 + roundB ε j ^ 2)
        ≤ Real.sqrt ((211 / 100 * ε) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 211 / 100 * ε := Real.sqrt_sq (by positivity)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hlast := (roundR_le h0 h1 (j := d - 1) (by omega)).2
  have hcast : ((d - 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (by omega : d - 1 ≤ 7)
  unfold opBound
  nlinarith

end Numerics

section Main

open Challenge.CartanRigidity in
/-- `Challenge.CartanRigidity.r` is the rounding constant `roundR`. -/
theorem challenge_r_eq (ε : ℝ) (j : ℕ) : r ε j = roundR ε j := rfl

open Challenge.CartanRigidity in
/-- `Challenge.CartanRigidity.b` is the rounding constant `roundB`. -/
theorem challenge_b_eq (ε : ℝ) (j : ℕ) : b ε j = roundB ε j := rfl

/-- The relative error of a bilinear map on a nonzero space is nonnegative. -/
theorem tolerant_eps_nonneg {d : ℕ} (hd : 1 ≤ d) (μ : Challenge.CartanRigidity.ProductMap d)
    {ε : ℝ} (h : ∀ x y, |‖μ x y‖ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖y‖ ^ 2) :
    0 ≤ ε := by
  set x : Challenge.CartanRigidity.E d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hx : ‖x‖ = 1 := by simp [x]
  have := h x x
  rw [hx] at this
  linarith [abs_nonneg (‖μ x x‖ ^ 2 - 1 ^ 2 * 1 ^ 2)]

/-- **Tolerant Hurwitz theorem, dimension clause** (Theorem 4.2). If
`|‖μ(x,y)‖² - ‖x‖²‖y‖²| ≤ ε ‖x‖²‖y‖²` on `ℝᵈ`, `d ≥ 1`, and `ε ≤ 31/169`, then
`d ∈ {1, 2, 4, 8}`, given the dimension bound for nearly isometric symmetric pencils. The bound is
applied to the doubled pencil with the grading adjoined (`q = d + 1`, `p = 2d`,
squared norms in `[1 - ε, 1 + ε]`, `B = 1 + ε`). -/
theorem tolerant_dim_of (hdim : PencilDimStatement) (d : ℕ) (hd : 1 ≤ d)
    (μ : Challenge.CartanRigidity.ProductMap d) (ε : ℝ)
    (h : ∀ x y, |‖μ x y‖ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖y‖ ^ 2)
    (hε : ε ≤ 31 / 169) : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
  have hε0 := tolerant_eps_nonneg hd μ h
  have hfin : finrank ℝ (Challenge.CartanRigidity.E d) = d := finrank_euclideanSpace_fin
  refine hdim _ _ d (gradedPencil μ) (1 + ε) (by omega) (by rw [finrank_dbl, hfin])
    (by rw [finrank_graded, hfin]) (gradedPencil_isSymmetric μ) (by linarith) ?_
  intro v u
  obtain ⟨hlo, hhi⟩ := gradedPencil_bounds hε0 h v u
  have hvu : 0 ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 := by positivity
  -- `(1 - ε) / (1 + ε) ≥ 69/100` exactly when `ε ≤ 31/169`.
  have hc : 69 / 100 * (1 + ε) ≤ 1 - ε := by linarith
  refine ⟨?_, hhi⟩
  calc 69 / 100 * (1 + ε) * ‖v‖ ^ 2 * ‖u‖ ^ 2 = 69 / 100 * (1 + ε) * (‖v‖ ^ 2 * ‖u‖ ^ 2) := by
        ring
    _ ≤ (1 - ε) * (‖v‖ ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hc hvu
    _ = (1 - ε) * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by ring
    _ ≤ _ := hlo

open Challenge.CartanRigidity in
/-- **Tolerant Hurwitz theorem, rounding clause, with the exact product** (Theorem 4.2). Under
`ε < 1/d` or `ε ≤ 1/16` (the latter using the dimension clause, hence the hypothesis `hdim`),
`d ∈ {1, 2, 4, 8}`, `ε < 1/d`, and one exact length-multiplying `ν` satisfies both printed
bounds and their small-error specializations. -/
theorem tolerant_round_of (hdim : PencilDimStatement) (d : ℕ) (hd : 1 ≤ d) (μ : ProductMap d)
    (ε : ℝ) (h : ∀ x y, |‖μ x y‖ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖y‖ ^ 2)
    (hround : ε < 1 / (d : ℝ) ∨ ε ≤ 1/16) :
    (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧ ε < 1 / (d : ℝ) ∧
      ∃ ν : ProductMap d, (∀ x y, ‖ν x y‖ = ‖x‖ * ‖y‖) ∧
        cost (μ - ν) / (d : ℝ)^2 ≤
          (∑ j ∈ Finset.range d, (r ε j ^ 2 + ((d-1-j : ℕ) : ℝ) * b ε j ^ 2)) / d ∧
        (∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖(μ - ν) x y‖ ≤ r ε (d-1) +
          ∑ j ∈ Finset.range (d-1), Real.sqrt (r ε j ^ 2 + b ε j ^ 2)) ∧
        (ε ≤ 1/16 → Real.sqrt (cost (μ - ν)) / d ≤ 4*ε ∧
          ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖(μ - ν) x y‖ ≤ 16*ε) ∧
        ((d = 1 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℝ => a * b))) ∨
         (d = 2 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℂ => a * b))) ∨
         (d = 4 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℍ[ℝ] => a * b))) ∨
         (d = 8 ∧ Nonempty (HurwitzIsotopy ν AlbertSequential.octonionMul))) := by
  have hε0 := tolerant_eps_nonneg hd μ h
  have hfin : finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  -- First `d ε < 1`; under `ε ≤ 1/16` this uses `d ≤ 8` from the dimension clause.
  have hdε : (d : ℝ) * ε < 1 := by
    rcases hround with h1 | h1
    · rw [lt_div_iff₀ hdpos] at h1; linarith
    · have hd8 : (d : ℝ) ≤ 8 := by
        have := tolerant_dim_of hdim d hd μ ε h (by linarith)
        exact_mod_cast (by omega : d ≤ 8)
      nlinarith
  obtain ⟨ν, hν, hcost, hop⟩ := exists_exact_product_near μ hε0 (by rw [hfin]; exact hdε) h
    (EuclideanSpace.basisFun (Fin d) ℝ)
  simp only [EuclideanSpace.basisFun_apply, hfin] at hcost hop
  -- The exact product forces the dimension (Hurwitz) and is a Hurwitz product up to isometries.
  obtain ⟨hdset, hiso⟩ := hurwitz_isotopy ν hν (d := d) (by omega) hfin hfin hfin
  have hcost' : cost (μ - ν) ≤ d * costBound ε d := hcost
  have hcostB : costBound ε d =
      ∑ j ∈ Finset.range d, (r ε j ^ 2 + ((d-1-j : ℕ) : ℝ) * b ε j ^ 2) := rfl
  have hopB : opBound ε d = r ε (d-1) +
      ∑ j ∈ Finset.range (d-1), Real.sqrt (r ε j ^ 2 + b ε j ^ 2) := rfl
  refine ⟨hdset, by rw [lt_div_iff₀ hdpos]; linarith, ν, hν, ?_, ?_, ?_, hiso⟩
  · rw [← hcostB, div_le_div_iff₀ (by positivity) hdpos]
    nlinarith
  · intro x y hx hy
    rw [← hopB]
    simpa [hx, hy] using hop x y
  · intro h16
    have hd8 : d ≤ 8 := by omega
    have hCB := costBound_le hε0 h16 hdset
    have hOB := opBound_le hε0 h16 hd hd8
    refine ⟨?_, fun x y hx hy => ?_⟩
    · have hle : cost (μ - ν) ≤ (4 * ε * d) ^ 2 := by nlinarith
      have := Real.sqrt_le_sqrt hle
      rw [Real.sqrt_sq (by positivity)] at this
      rw [div_le_iff₀ hdpos]; linarith
    · have := hop x y
      rw [hx, hy, mul_one, mul_one] at this
      linarith

open Challenge.CartanRigidity in
/-- **Tolerant Hurwitz theorem** (Theorem 4.2), in the exact form of the compared statement
`Challenge.CartanRigidity.tolerant_hurwitz`, given the dimension bound for nearly isometric
symmetric pencils. -/
theorem tolerant_hurwitz_of (hdim : PencilDimStatement) (d : ℕ) (hd : 1 ≤ d)
    (μ : ProductMap d) (ε : ℝ)
    (h : ∀ x y, |‖μ x y‖ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2| ≤ ε * ‖x‖ ^ 2 * ‖y‖ ^ 2) :
    (ε ≤ 31/169 → d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧
    (ε < 1 / (d : ℝ) ∨ ε ≤ 1/16 →
      (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧ ε < 1 / (d : ℝ) ∧
      ∃ ν : ProductMap d, (∀ x y, ‖ν x y‖ = ‖x‖ * ‖y‖) ∧
        cost (μ - ν) / (d : ℝ)^2 ≤
          (∑ j ∈ Finset.range d, (r ε j ^ 2 + ((d-1-j : ℕ) : ℝ) * b ε j ^ 2)) / d ∧
        (∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖(μ - ν) x y‖ ≤ r ε (d-1) +
          ∑ j ∈ Finset.range (d-1), Real.sqrt (r ε j ^ 2 + b ε j ^ 2)) ∧
        (ε ≤ 1/16 → Real.sqrt (cost (μ - ν)) / d ≤ 4*ε ∧
          ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖(μ - ν) x y‖ ≤ 16*ε)) := by
  refine ⟨tolerant_dim_of hdim d hd μ ε h, fun hround => ?_⟩
  obtain ⟨hdset, hεd, ν, hν, h1, h2, h3, -⟩ := tolerant_round_of hdim d hd μ ε h hround
  exact ⟨hdset, hεd, ν, hν, h1, h2, h3⟩

/-- **Isotopy for exact products** (proof of Theorem 4.2). An exact length-multiplying bilinear map on `ℝᵈ`,
`d ≥ 1`, is the product of `ℝ, ℂ, ℍ` or `𝕆` up to three linear isometries (Hurwitz 1898;
Baez 2002, Theorem 1). -/
theorem tolerant_isotopy (d : ℕ) (hd : 1 ≤ d) (ν : Challenge.CartanRigidity.ProductMap d)
    (hν : ∀ x y, ‖ν x y‖ = ‖x‖ * ‖y‖) :
    (d = 1 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℝ => a * b))) ∨
    (d = 2 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℂ => a * b))) ∨
    (d = 4 ∧ Nonempty (HurwitzIsotopy ν (fun a b : ℍ[ℝ] => a * b))) ∨
    (d = 8 ∧ Nonempty (HurwitzIsotopy ν AlbertSequential.octonionMul)) :=
  (hurwitz_isotopy ν hν (d := d) (by omega) finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin).2

end Main

end CubicRigidity
