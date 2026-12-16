module

public import CubicRigidity.Rigidity.Binary.Model
public import CubicRigidity.Floor.Classification

/-!
# Two fields: the binary case

Paper, Remark 5.13. For a nonzero cubic in dimension two the bounds use the orbit of
`Re z³` (`CubicRigidity.Binary.binaryOrbit`) in place of the Cartan orbit:

* the floor `r_T ≤ peak T`, with equality exactly on the binary cone;
* `δ(T) = 0` exactly on the binary cone ("at zero error the form is on the orbit");
* stability: if `δ(T) ≤ 1/100`, some `C` in the binary orbit has `‖T − √r_T C‖ ≤ 2 δ(T) ‖T‖`
  (with `‖T‖² = 4`, squared distance at most `16 δ²`);
* rigidity: `δ(T) ≥ (1/100) dist(T, binary cone)/‖T‖` for every nonzero `T`.

## Method

Work in an orthonormal basis with coefficients `a, b, c, d`. Write `h = (a + c, b + d)` for the
trace vector, `H = |h|²`, and `(α, β, −α, −β)`, `α = (a − 3c)/4`, `β = (3b − d)/4`, for the
harmonic part, `ρ² = α² + β²` (the paper's `|w|²`). Then `r_T = ρ² + 3H/16`. On the unit circle
`‖T(x,x)‖²` has frequencies `0, ±2, ±4`. Two Fourier coefficients follow from finitely many values:

* the mean `r_T + H/8`, as an average over four points (so `H ≤ 8 δ r_T`);
* the amplitude `2ρ√H` of the frequency-four part, from the combination
  `K(x) = G(x) + G(Jx) − (G(x + Jx) + G(x − Jx))/4` at a point chosen by a fourth root
  (so `ρ² H ≤ 4 δ² r_T²`).

The approximant is the normalized harmonic part; its squared distance is `8√r(√r − ρ)`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

namespace Binary

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Real estimates in coefficients -/

/-- The squared norm of `T(x,x)` at `x = p e₀ + q e₁` for coefficients `a, b, c, d`. -/
def binaryG (a b c d p q : ℝ) : ℝ :=
  (a * p ^ 2 + 2 * b * p * q + c * q ^ 2) ^ 2 + (b * p ^ 2 + 2 * c * p * q + d * q ^ 2) ^ 2

/-- **The mean on the circle** (paper: "the mean error is `|h|²/8`"). If
`|G − r‖x‖⁴| ≤ δ r ‖x‖⁴` for all `x` with `r = (a² + 3b² + 3c² + d²)/4`, then the trace vector
satisfies `|h|² = (a + c)² + (b + d)² ≤ 8 δ r`. Averaging over the four points
`0, π/4, π/2, 3π/4` gives the circle mean exactly. -/
theorem trace_sq_le (a b c d r δ : ℝ) (hr : r = (a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 + d ^ 2) / 4)
    (hb : ∀ p q, |binaryG a b c d p q - r * (p ^ 2 + q ^ 2) ^ 2| ≤ δ * r * (p ^ 2 + q ^ 2) ^ 2) :
    (a + c) ^ 2 + (b + d) ^ 2 ≤ 8 * δ * r := by
  have h1 := (abs_le.mp (hb 1 0)).2
  have h2 := (abs_le.mp (hb 0 1)).2
  have h3 := (abs_le.mp (hb 1 1)).2
  have h4 := (abs_le.mp (hb (-1) 1)).2
  have key : binaryG a b c d 1 0 + binaryG a b c d 0 1 +
      (binaryG a b c d 1 1 + binaryG a b c d (-1) 1) / 4 =
      4 * r + ((a + c) ^ 2 + (b + d) ^ 2) / 2 := by
    rw [hr]; unfold binaryG; ring
  norm_num at h1 h2 h3 h4
  linarith

/-- **The frequency-four amplitude.** Under the same hypothesis, with
`A = (a² − 2ac − 3b² − 2bd − 3c² + d²)/2` and `B = 2(ab − cd)`, one has
`A² + B² ≤ 16 δ² r²`. The combination `K(x) = G(x) + G(Jx) − (G(x+Jx) + G(x−Jx))/4` equals
`A Re(z⁴) + B Im(z⁴)` for `x ↔ z`, has no constant term, and is evaluated at a fourth root of
`(A + iB)/√(A² + B²)`. -/
theorem amplitude_sq_le (a b c d r δ : ℝ) (hrδ : 0 ≤ δ * r)
    (hb : ∀ p q, |binaryG a b c d p q - r * (p ^ 2 + q ^ 2) ^ 2| ≤ δ * r * (p ^ 2 + q ^ 2) ^ 2) :
    ((a ^ 2 - 2 * a * c - 3 * b ^ 2 - 2 * b * d - 3 * c ^ 2 + d ^ 2) / 2) ^ 2 +
        (2 * (a * b - c * d)) ^ 2 ≤ 16 * (δ * r) ^ 2 := by
  set A := (a ^ 2 - 2 * a * c - 3 * b ^ 2 - 2 * b * d - 3 * c ^ 2 + d ^ 2) / 2
  set B := 2 * (a * b - c * d)
  -- the combination `K`
  have hK : ∀ p q, |A * (p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4) + B * (4 * p ^ 3 * q - 4 * p * q ^ 3)|
      ≤ 4 * (δ * r) * (p ^ 2 + q ^ 2) ^ 2 := by
    intro p q
    have h1 := abs_le.mp (hb p q)
    have h2 := abs_le.mp (hb (-q) p)
    have h3 := abs_le.mp (hb (p - q) (q + p))
    have h4 := abs_le.mp (hb (p + q) (q - p))
    have key : A * (p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4) + B * (4 * p ^ 3 * q - 4 * p * q ^ 3) =
        binaryG a b c d p q + binaryG a b c d (-q) p -
          (binaryG a b c d (p - q) (q + p) + binaryG a b c d (p + q) (q - p)) / 4 := by
      simp only [A, B, binaryG]; ring
    have n2 : ((-q) ^ 2 + p ^ 2) ^ 2 = (p ^ 2 + q ^ 2) ^ 2 := by ring
    have n3 : ((p - q) ^ 2 + (q + p) ^ 2) ^ 2 = 4 * (p ^ 2 + q ^ 2) ^ 2 := by ring
    have n4 : ((p + q) ^ 2 + (q - p) ^ 2) ^ 2 = 4 * (p ^ 2 + q ^ 2) ^ 2 := by ring
    rw [n2] at h2
    rw [n3] at h3
    rw [n4] at h4
    rw [key, abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  by_cases h0 : A ^ 2 + B ^ 2 = 0
  · rw [h0]; positivity
  have hpos : 0 < A ^ 2 + B ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  set R := Real.sqrt (A ^ 2 + B ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr hpos
  have hR2 : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hpos.le
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨A / R, B / R⟩ : ℂ) (n := 4) (by norm_num)
  have hre : (z ^ 4).re = z.re ^ 4 - 6 * z.re ^ 2 * z.im ^ 2 + z.im ^ 4 := by
    rw [show z ^ 4 = z * z * (z * z) by ring]
    simp only [Complex.mul_re, Complex.mul_im]
    ring
  have him : (z ^ 4).im = 4 * z.re ^ 3 * z.im - 4 * z.re * z.im ^ 3 := by
    rw [show z ^ 4 = z * z * (z * z) by ring]
    simp only [Complex.mul_re, Complex.mul_im]
    ring
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : Complex.normSq (z ^ 4) = 1 := by
      rw [hz, Complex.normSq_mk]
      field_simp
      nlinarith [hR2]
    rw [map_pow] at h1
    have h2 : Complex.normSq z = 1 :=
      (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg z) (by norm_num)).mp h1
    rw [Complex.normSq_apply] at h2
    nlinarith [h2]
  have hk := hK z.re z.im
  rw [← hre, ← him, hz, hnorm] at hk
  simp only [one_pow, mul_one] at hk
  have hval : A * (A / R) + B * (B / R) = R := by
    field_simp
    nlinarith [hR2]
  rw [hval, abs_of_pos hR] at hk
  nlinarith [hR2, hk, hR]

/-- The deviation bound `|‖T(x,x)‖² − r‖x‖⁴| ≤ δ r ‖x‖⁴` in coordinates. -/
theorem coords_deviation_bound (e : OrthonormalBasis (Fin 2) ℝ E) {T : SymmetricCubic E}
    (hT : T ≠ 0) (p q : ℝ) :
    |binaryG (ca e T) (cb e T) (cc e T) (cd e T) p q - reference T * (p ^ 2 + q ^ 2) ^ 2| ≤
      deviation T * reference T * (p ^ 2 + q ^ 2) ^ 2 := by
  have h := abs_norm_squareMap_sq_sub_le hT (p • e 0 + q • e 1)
  have h4 : ‖p • e 0 + q • e 1‖ ^ 4 = (p ^ 2 + q ^ 2) ^ 2 := by
    rw [← norm_smul_add_smul_sq e]
    ring
  rw [norm_squareMap_sq_coords, h4] at h
  exact h

/-- The closing estimate: with `s = √r`, `s² = ρ² + 3H/16`, `H ≤ 8δs²`, `ρ²H ≤ 4δ²s⁴` and
`δ ≤ 1/100`, the squared distance `8s(s − ρ)` is at most `16 δ² s²`. -/
theorem final_bound (s ρ H δ : ℝ) (hs : 0 < s) (hρ : 0 < ρ) (hH0 : 0 ≤ H)
    (hδ : δ ≤ 1 / 100) (hrel : s ^ 2 = ρ ^ 2 + 3 * H / 16) (hH : H ≤ 8 * δ * s ^ 2)
    (hamp : ρ ^ 2 * H ≤ 4 * δ ^ 2 * s ^ 4) : 8 * s * (s - ρ) ≤ 16 * δ ^ 2 * s ^ 2 := by
  -- `ρ` is close to `s`
  have hρ2 : 81 / 100 * s ^ 2 ≤ ρ ^ 2 := by nlinarith
  have hρs : 9 / 10 * s ≤ ρ := by nlinarith
  have hX : 0 ≤ s - ρ := by nlinarith
  -- `16 (s − ρ)(s + ρ) ρ² = 3 H ρ² ≤ 12 δ² s⁴`
  have h1 : 16 * (s - ρ) * ((s + ρ) * ρ ^ 2) ≤ 12 * δ ^ 2 * s ^ 4 := by
    have : 16 * (s - ρ) * ((s + ρ) * ρ ^ 2) = 3 * (ρ ^ 2 * H) := by nlinarith
    nlinarith
  have h2 : 3 / 8 * s ^ 3 ≤ (s + ρ) * ρ ^ 2 := by nlinarith
  have h3 : 6 * s ^ 3 * (s - ρ) ≤ 12 * δ ^ 2 * s ^ 4 := by nlinarith
  have h4 : s - ρ ≤ 2 * δ ^ 2 * s := by
    have hs3 : 0 < s ^ 3 := by positivity
    nlinarith
  nlinarith

/-- Coefficients of `T − s C`. -/
theorem apply_sub_smul (T C : SymmetricCubic E) (s : ℝ) (x y z : E) :
    (T - s • C).apply x y z = T.apply x y z - s * C.apply x y z := by
  rw [sub_eq_add_neg, apply_add, ← neg_one_smul ℝ (s • C), apply_smul, apply_smul]
  ring

/-- **Binary stability** (paper, Remark 5.13). In dimension two, if `T ≠ 0` and
`δ(T) ≤ 1/100`, some `C` in the orbit of `Re z³` satisfies `‖T − √r_T C‖ ≤ 2 δ(T) ‖T‖`. -/
theorem binary_stab (h2 : finrank ℝ E = 2) {T : SymmetricCubic E} (hT : T ≠ 0)
    (hδ : deviation T ≤ 1 / 100) :
    ∃ C ∈ binaryOrbit E, ‖T - Real.sqrt (reference T) • C‖ ≤ 2 * deviation T * ‖T‖ := by
  let e : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr h2)
  have hb := coords_deviation_bound e hT
  have hN := norm_sq_coords e T
  have hrpos := reference_pos hT
  have hr : reference T = (ca e T ^ 2 + 3 * cb e T ^ 2 + 3 * cc e T ^ 2 + cd e T ^ 2) / 4 := by
    rw [reference, h2, hN]
    norm_num [N]
  have hδ0 := deviation_nonneg T
  have hdistF : ∀ (C : SymmetricCubic E) (s : ℝ), ‖T - s • C‖ ^ 2 =
      (ca e T - s * ca e C) ^ 2 + 3 * (cb e T - s * cb e C) ^ 2 +
        3 * (cc e T - s * cc e C) ^ 2 + (cd e T - s * cd e C) ^ 2 := by
    intro C s
    rw [norm_sq_coords e]
    simp only [ca, cb, cc, cd, apply_sub_smul]
  have hH := trace_sq_le _ _ _ _ _ _ hr hb
  have hamp := amplitude_sq_le _ _ _ _ _ _ (mul_nonneg hδ0 hrpos.le) hb
  -- from here on only the four coefficients, `δ` and `r` matter
  generalize ca e T = a at *
  generalize cb e T = b at *
  generalize cc e T = c at *
  generalize cd e T = d at *
  generalize deviation T = δ at *
  generalize reference T = r at *
  clear hb
  -- harmonic part `(α, β, −α, −β)` and trace part `H = |h|²`
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (a - 3 * c) / 4 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (3 * b - d) / 4 := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = (a + c) ^ 2 + (b + d) ^ 2 := ⟨_, rfl⟩
  rw [← hHdef] at hH
  have hH0 : 0 ≤ H := by rw [hHdef]; positivity
  have hrel : r = (α ^ 2 + β ^ 2) + 3 * H / 16 := by rw [hr, hα, hβ, hHdef]; ring
  have hampl : (α ^ 2 + β ^ 2) * H ≤ 4 * δ ^ 2 * r ^ 2 := by
    have : ((a ^ 2 - 2 * a * c - 3 * b ^ 2 - 2 * b * d - 3 * c ^ 2 + d ^ 2) / 2) ^ 2 +
        (2 * (a * b - c * d)) ^ 2 = 4 * ((α ^ 2 + β ^ 2) * H) := by
      rw [hα, hβ, hHdef]; ring
    rw [this] at hamp
    nlinarith
  have hρ2pos : 0 < α ^ 2 + β ^ 2 := by nlinarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (α ^ 2 + β ^ 2) := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ Real.sqrt_pos.mpr hρ2pos
  have hρsq : ρ ^ 2 = α ^ 2 + β ^ 2 := hρdef ▸ Real.sq_sqrt hρ2pos.le
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  have hssq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hrpos.le
  generalize Real.sqrt r = s at *
  -- the approximant: the normalized harmonic part
  have hunit : (α / ρ) ^ 2 + (β / ρ) ^ 2 = 1 := by
    rw [show (α / ρ) ^ 2 + (β / ρ) ^ 2 = (α ^ 2 + β ^ 2) / ρ ^ 2 by ring, ← hρsq,
      div_self (by positivity)]
  obtain ⟨C, hC, hCa, hCb, hCc, hCd⟩ := exists_mem_binaryOrbit_coords e hunit
  refine ⟨C, hC, ?_⟩
  have hdist : ‖T - s • C‖ ^ 2 = 8 * s * (s - ρ) := by
    rw [hdistF, hCa, hCb, hCc, hCd]
    have hexp : (a - s * (α / ρ)) ^ 2 + 3 * (b - s * (β / ρ)) ^ 2 + 3 * (c - s * -(α / ρ)) ^ 2 +
        (d - s * -(β / ρ)) ^ 2 = (a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 + d ^ 2) -
          8 * s * ((α ^ 2 + β ^ 2) / ρ) + 4 * s ^ 2 * ((α ^ 2 + β ^ 2) / ρ ^ 2) := by
      rw [hα, hβ]
      field_simp
      ring
    rw [hexp, ← hρsq, div_self (by positivity), pow_two ρ, mul_self_div_self]
    have : a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 + d ^ 2 = 4 * s ^ 2 := by rw [hssq, hr]; ring
    rw [this]
    ring
  have hfin := final_bound s ρ H δ hs hρ hH0 hδ (by rw [hssq, hρsq]; exact hrel)
    (by rw [hssq]; exact hH) (by rw [hρsq, show s ^ 4 = (s ^ 2) ^ 2 by ring, hssq]; exact hampl)
  have hT2 : ‖T‖ ^ 2 = 4 * s ^ 2 := by rw [hN, hssq, hr]; ring
  have hsq : ‖T - s • C‖ ^ 2 ≤ (2 * δ * ‖T‖) ^ 2 := by
    rw [hdist, mul_pow, hT2]
    calc 8 * s * (s - ρ) ≤ 16 * δ ^ 2 * s ^ 2 := hfin
      _ = (2 * δ) ^ 2 * (4 * s ^ 2) := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **Binary rigidity** (paper, Remark 5.13, distance bound). In dimension two, every
nonzero cubic satisfies `δ(T) ≥ (1/100) dist(T, binary cone)/‖T‖`. -/
theorem binary_rigidity (h2 : finrank ℝ E = 2) {T : SymmetricCubic E} (hT : T ≠ 0) :
    1 / 100 * Metric.infDist T (binaryCone E) / ‖T‖ ≤ deviation T := by
  have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hδ0 := deviation_nonneg T
  rw [div_le_iff₀ hTpos]
  by_cases hδ : deviation T ≤ 1 / 100
  · -- the stability bound, with the approximant in the cone
    obtain ⟨C, hC, hd⟩ := binary_stab h2 hT hδ
    have hmem : Real.sqrt (reference T) • C ∈ binaryCone E := Or.inr ⟨_, C, hC, rfl⟩
    have h := Metric.infDist_le_dist_of_mem hmem (x := T)
    rw [dist_eq_norm] at h
    nlinarith
  · -- otherwise compare with `0 ∈ cone`
    have hmem : (0 : SymmetricCubic E) ∈ binaryCone E := Or.inl rfl
    have h := Metric.infDist_le_dist_of_mem hmem (x := T)
    rw [dist_zero_right] at h
    rw [not_le] at hδ
    nlinarith

/-- **Zero deviation in dimension two** (paper, Remark 5.13: "at zero error the form is on
the orbit"). For `T ≠ 0`, `δ(T) = 0` iff `T` lies in the binary cone. -/
theorem binary_deviation_eq_zero_iff (h2 : finrank ℝ E = 2) {T : SymmetricCubic E}
    (hT : T ≠ 0) : deviation T = 0 ↔ T ∈ binaryCone E := by
  constructor
  · intro h0
    obtain ⟨C, hC, hd⟩ := binary_stab h2 hT (by rw [h0]; norm_num)
    rw [h0, mul_zero, zero_mul] at hd
    exact Or.inr ⟨_, C, hC, sub_eq_zero.mp (norm_le_zero_iff.mp hd)⟩
  · rintro (h0 | ⟨c, C, hC, rfl⟩)
    · exact absurd h0 hT
    have hc : c ≠ 0 := by
      rintro rfl
      exact hT (zero_smul _ _)
    rw [deviation_smul hc]
    exact (binaryOrbit_facts hC).2.2.2.2

/-- **Binary floor** (paper, Remark 5.13, peak bound). In dimension two, `r_T ≤ peak T`,
and for `T ≠ 0` equality holds exactly on the binary cone. -/
theorem binary_floor (h2 : finrank ℝ E = 2) (T : SymmetricCubic E) :
    reference T ≤ peak T ∧ (T ≠ 0 → (peak T = reference T ↔ T ∈ binaryCone E)) := by
  refine ⟨reference_le_peak T, fun hT => ?_⟩
  rw [← binary_deviation_eq_zero_iff h2 hT]
  have hrpos := reference_pos hT
  constructor
  · intro hpeak
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ h2
    obtain ⟨-, hsq⟩ := trVector_eq_zero_and_norm_squareMap_sq_of_peak_eq hpeak
    refine le_antisymm ?_ (deviation_nonneg T)
    unfold deviation
    refine sphereSup_le (f := fun x : E => |‖T.squareMap x‖ ^ 2 / reference T - 1|) le_rfl ?_
    intro x hx
    rw [hsq x, hx, one_pow, mul_one, div_self hrpos.ne', sub_self, abs_zero]
  · intro h0
    refine le_antisymm ?_ (reference_le_peak T)
    unfold peak
    refine sphereSup_le (f := fun x : E => ‖T.squareMap x‖ ^ 2) (reference_nonneg T) ?_
    intro x hx
    have h := abs_div_reference_sub_one_le_deviation T hx
    rw [h0, abs_nonpos_iff, sub_eq_zero, div_eq_one_iff_eq hrpos.ne'] at h
    exact h.le

end

end Binary

end CubicRigidity
