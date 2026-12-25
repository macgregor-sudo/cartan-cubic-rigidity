module

public import CubicRigidity.Rigidity.Spine
public import CubicRigidity.Rigidity.Stab.Constants

/-!
# The distance bound and rigidity (Theorem 5.9, Corollary 5.10, Remark 5.11)

At a unit maximizer of a cubic with small deviation, the estimates of §§5.1–5.3 give a frame
`e⊥ = U ⊕ V` and a nearly exact pencil `P` (5.4). Rounding that pencil (Lemma 4.1) gives an
exact pencil, whose normal form (Lemma 5.7) is a Cartan cubic; the formula
(5.10) for `‖T − C‖²` and the bounds of the chain then give a linear distance bound.

## Main results

* `sum_sq_apply_le`: summing `T(x, y, ·)²` over an orthonormal basis of a subspace on which
  `|T(x, y, ·)| ≤ c‖·‖` gives at most `c²` (the "fix two indices, sum over the third" step);
* `exists_orbit_sq_dist_le`: the normalized form of Theorem 5.9 (`‖T‖² = N`, `n ≥ 4`);
* `stabRule_of : ExactCubicRule → TernaryRule → StabRule` (Theorem 5.9);
* `rigidityRule_of : StabRule → RigidityRule` (Corollary 5.10);
* `rigidityConstant_bounds` (Remark 5.11): the constant `1/100` is valid, and no constant above
  `1/14` is, by the ternary cubic in dimension three, where the Cartan cone is `{0}`.

## References

* Banach (1938), §3, Hilfssatz 2, through the block bounds of (5.3).
* Cartan (1939) and Tkachev (2010, Theorem 1.1), through Lemma 5.7.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module Metric

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Summing one argument over a basis** (paper, proof of Theorem 5.9, "fixing two indices and
summing over the third"). If `|T(x, y, z)| ≤ c‖z‖` for all `z` in a subspace `S`, then for every
orthonormal basis `(b_k)` of `S`, `∑_k T(x, y, b_k)² ≤ c²`: the vector `w = ∑_k T(x,y,b_k) b_k`
has `‖w‖² = ∑_k T(x,y,b_k)² = T(x, y, w) ≤ c‖w‖`. -/
theorem sum_sq_apply_le (T : SymmetricCubic E) {S : Submodule ℝ E} {κ : Type} [Fintype κ]
    (b : OrthonormalBasis κ ℝ S) (x y : E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ S, |T.apply x y z| ≤ c * ‖z‖) :
    ∑ k, T.apply x y (b k) ^ 2 ≤ c ^ 2 := by
  set a : κ → ℝ := fun k => T.apply x y (b k) with ha
  set w : E := ∑ k, a k • ((b k : S) : E) with hw
  have hwS : w ∈ S := S.sum_mem fun k _ => S.smul_mem _ (b k).2
  have hon : Orthonormal ℝ (fun k => ((b k : S) : E)) :=
    b.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  -- `‖w‖² = ∑ a_k²` by orthonormality, and `T(x, y, w) = ∑ a_k²` by linearity
  have hnorm : ‖w‖ ^ 2 = ∑ k, a k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hw, hon.inner_sum]
    simp [sq]
  have happ : T.apply x y w = ∑ k, a k ^ 2 := by
    change ⟪T.L x y, w⟫ = _
    rw [hw, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, sq]
    rfl
  have hs : ∑ k, a k ^ 2 ≤ c * ‖w‖ := by
    rw [← happ]; exact (le_abs_self _).trans (h w hwS)
  have hw0 := norm_nonneg w
  have hwc : ‖w‖ ≤ c := by nlinarith
  calc ∑ k, T.apply x y (b k) ^ 2 = ‖w‖ ^ 2 := hnorm.symm
    _ ≤ c ^ 2 := pow_le_pow_left₀ hw0 hwc 2

/-- **Theorem 5.9, normalized form.** Let `n ≥ 4`, `‖T‖² = N`, `δ(T) ≤ δ ≤ 1/100`. Then
`n ∈ {5, 8, 14, 26}` and some `C` in the Cartan orbit has `‖T − C‖² ≤ 169 N δ²`.

Take the splitting at a unit maximizer, round the pencil
of (5.4) with relative error `t = 5δ` (Lemma 4.1; `q t ≤ 9 · 5/100 < 1`), compare `T` with the
normal form of the rounded pencil (Lemma 5.7, (5.10)), and bound each term of
(5.10) using the uniform rounding factor `12/11`. All four constants `B_m` are below `169 N`. -/
theorem exists_orbit_sq_dist_le (hx : ExactCubicRule) {T : SymmetricCubic E} {δ : ℝ}
    (hn : 4 ≤ finrank ℝ E) (hN : ‖T‖ ^ 2 = N (finrank ℝ E)) (hdev : deviation T ≤ δ)
    (hδ : δ ≤ 1 / 100) :
    allowed (finrank ℝ E) ∧ ∃ C ∈ orbit E, ‖T - C‖ ^ 2 ≤ 169 * N (finrank ℝ E) * δ ^ 2 := by
  have hδ0 : 0 ≤ δ := (deviation_nonneg T).trans hdev
  have hS : Standing T δ := ⟨hn, hN, hdev, by linarith⟩
  -- the splitting chain at a unit maximizer
  obtain ⟨⟨e, he⟩, hall⟩ := spineRule E T δ hS
  obtain ⟨F, hsplit, hblocks, hpencil, -, hprod⟩ := hall e he
  obtain ⟨hsq, -, ha, -, -, -, hAU, hAV, -, -, -⟩ := hsplit
  obtain ⟨hUUU, hUVV, hVVV⟩ := hblocks
  obtain ⟨-, hPt, -⟩ := hpencil
  obtain ⟨m, hm0, hU, hV, hE, hm, hallowed, -⟩ := hprod
  refine ⟨hallowed, ?_⟩
  have hm8 : m ≤ 8 := by rcases hm with rfl | rfl | rfl | rfl <;> norm_num
  -- round the pencil of (5.4) with relative error `5δ`
  set bV := stdOrthonormalBasis ℝ F.V with hbV
  set bU := stdOrthonormalBasis ℝ F.U with hbU
  have hq : (finrank ℝ F.V : ℝ) * (5 * δ) < 1 := by
    rw [hV]; push_cast
    have : (m : ℝ) ≤ 8 := by exact_mod_cast hm8
    nlinarith
  obtain ⟨Q, hQsym, hQsq, hcost, -, -⟩ :=
    exists_round_pencil F.pencil F.pencil_isSymmetric (by linarith) hq hPt bV
  -- the normal form of the rounded pencil and formula (5.10)
  obtain ⟨⟨C, hC⟩, hallC⟩ := hx E T e F m Q he.1 hm0 hU hV ⟨hQsym, hQsq⟩
  obtain ⟨hCorb, hcostC⟩ := hallC C hC
  refine ⟨C, hCorb, ?_⟩
  rw [hcostC hsq _ _ bU bV]
  have hU1 : ∀ i, ‖((bU i : F.U) : E)‖ = 1 := fun i => bU.orthonormal.1 i
  have hV1 : ∀ j, ‖((bV j : F.V) : E)‖ = 1 := fun j => bV.orthonormal.1 j
  -- the peak term
  have h1 : (cubicForm T e - 1) ^ 2 ≤ (51 / 100 * δ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  -- the eigenvalue terms `‖A − A₀‖²`
  have h2U : ∑ i, ‖(F.AU - (1 / 2 : ℝ) • 1) (bU i)‖ ^ 2 ≤
      (finrank ℝ F.U : ℝ) * (126 / 100 * δ) ^ 2 := by
    calc ∑ i, ‖(F.AU - (1 / 2 : ℝ) • 1) (bU i)‖ ^ 2 ≤ ∑ _i, (126 / 100 * δ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simpa [bU.orthonormal.1 i] using hAU (bU i)
      _ = _ := by simp
  have h2V : ∑ j, ‖(F.AV + 1) (bV j)‖ ^ 2 ≤ (finrank ℝ F.V : ℝ) * (126 / 100 * δ) ^ 2 := by
    calc ∑ j, ‖(F.AV + 1) (bV j)‖ ^ 2 ≤ ∑ _j, (126 / 100 * δ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simpa [bV.orthonormal.1 j] using hAV (bV j)
      _ = _ := by simp
  -- the block terms `‖S‖²`: fix two indices and sum over the third
  have h3UUU : ∑ i, ∑ j, ∑ k, T.apply (bU i) (bU j) (bU k) ^ 2 ≤
      (finrank ℝ F.U : ℝ) ^ 2 * (5 / 2 * δ) ^ 2 := by
    calc ∑ i, ∑ j, ∑ k, T.apply (bU i) (bU j) (bU k) ^ 2 ≤ ∑ _i, ∑ _j, (5 / 2 * δ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          refine sum_sq_apply_le T bU _ _ (by positivity) fun z hz => ?_
          simpa [hU1] using hUUU _ (bU i).2 _ (bU j).2 z hz
      _ = _ := by simp; ring
  have h3UVV : ∑ i, ∑ j, ∑ k, T.apply (bU i) (bV j) (bV k) ^ 2 ≤
      (finrank ℝ F.V : ℝ) ^ 2 * (5 / 2 * δ) ^ 2 := by
    calc ∑ i, ∑ j, ∑ k, T.apply (bU i) (bV j) (bV k) ^ 2
        = ∑ j, ∑ k, ∑ i, T.apply (bV j) (bV k) (bU i) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          rw [T.apply_swap₁₂, T.apply_swap₂₃]
      _ ≤ ∑ _j, ∑ _k, (5 / 2 * δ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          refine sum_sq_apply_le T bU _ _ (by positivity) fun z hz => ?_
          rw [T.apply_swap₂₃, T.apply_swap₁₂]
          have := hUVV z hz _ (bV j).2 _ (bV k).2
          simpa [hV1, mul_comm] using this
      _ = _ := by simp; ring
  have h3VVV : ∑ i, ∑ j, ∑ k, T.apply (bV i) (bV j) (bV k) ^ 2 ≤
      (finrank ℝ F.V : ℝ) ^ 2 * (11 / 10 * δ) ^ 2 := by
    calc ∑ i, ∑ j, ∑ k, T.apply (bV i) (bV j) (bV k) ^ 2 ≤ ∑ _i, ∑ _j, (11 / 10 * δ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          refine sum_sq_apply_le T bV _ _ (by positivity) fun z hz => ?_
          simpa [hV1] using hVVV _ (bV i).2 _ (bV j).2 z hz
      _ = _ := by simp; ring
  -- the pencil term, from the bound (4.1)
  have hP : ∑ j, ∑ i, ‖(F.pencil (bV j) - Q (bV j)) (bU i)‖ ^ 2 ≤
      (finrank ℝ F.U : ℝ) * (δ ^ 2 * costConst (finrank ℝ F.V)) :=
    (hcost bU).trans
      (mul_le_mul_of_nonneg_left (stabCostBound_le hδ0 hδ (by omega)) (Nat.cast_nonneg _))
  -- collect: `‖T − C‖² ≤ B_m δ² ≤ 169 N δ²`
  have hB := stabConst_le hm
  calc _ ≤ (51 / 100 * δ) ^ 2 +
        3 * ((finrank ℝ F.U : ℝ) * (126 / 100 * δ) ^ 2 +
          (finrank ℝ F.V : ℝ) * (126 / 100 * δ) ^ 2) +
        ((finrank ℝ F.U : ℝ) ^ 2 * (5 / 2 * δ) ^ 2 +
          3 * ((finrank ℝ F.V : ℝ) ^ 2 * (5 / 2 * δ) ^ 2) +
          (finrank ℝ F.V : ℝ) ^ 2 * (11 / 10 * δ) ^ 2) +
        9 / 4 * ((finrank ℝ F.U : ℝ) * (δ ^ 2 * costConst (finrank ℝ F.V))) := by
        gcongr
    _ = δ ^ 2 * stabConst m := by
        rw [hU, hV, stabConst]; push_cast; ring
    _ ≤ δ ^ 2 * (169 * ((3 * m + 2 : ℕ) : ℝ) * (((3 * m + 2 : ℕ) : ℝ) + 2) / 2) :=
        mul_le_mul_of_nonneg_left hB (sq_nonneg δ)
    _ = 169 * N (finrank ℝ E) * δ ^ 2 := by
        rw [hE, N]; ring

/-- **Theorem 5.9.** Let `n ≥ 3` and `T ≠ 0` with `δ(T) ≤ 1/100`. Then
`n ∈ {5, 8, 14, 26}` and some `C` in the Cartan orbit satisfies
`‖T − √r_T C‖ ≤ 13 δ(T) ‖T‖`.

Takes Lemma 5.7 with (5.10) (`ExactCubicRule`) and Proposition 3.7 (`TernaryRule`, which
excludes `n = 3` since there `δ ≥ 1/14`) as hypotheses. For `n ≥ 4`, rescale to `‖T‖² = N`
with a positive factor `c`, so that `√r_T = c⁻¹`, and apply `exists_orbit_sq_dist_le`. -/
theorem stabRule_of (hx : ExactCubicRule) (ht : TernaryRule) : StabRule := by
  intro E _ _ _ hn T hT hdev
  -- dimension three is excluded by Proposition 3.7
  have hn4 : 4 ≤ finrank ℝ E := by
    by_contra h
    have h3 : finrank ℝ E = 3 := by omega
    have := ((ht E h3).1 T hT).1
    linarith
  have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hNpos : 0 < N (finrank ℝ E) := N_pos (by omega)
  -- rescale by `c = √N / ‖T‖ > 0`
  set c := Real.sqrt (N (finrank ℝ E)) / ‖T‖ with hc
  have hc0 : 0 < c := div_pos (Real.sqrt_pos.mpr hNpos) hpos
  have hcT : c * ‖T‖ = Real.sqrt (N (finrank ℝ E)) := by
    rw [hc, div_mul_cancel₀ _ hpos.ne']
  have hnorm : ‖c • T‖ ^ 2 = N (finrank ℝ E) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hcT, Real.sq_sqrt hNpos.le]
  have hdev' : deviation (c • T) ≤ deviation T := (deviation_smul hc0.ne' T).le
  obtain ⟨hall, C, hC, hdist⟩ := exists_orbit_sq_dist_le hx hn4 hnorm hdev' hdev
  refine ⟨hall, C, hC, ?_⟩
  -- `√r_T = c⁻¹`
  have hsqrt : Real.sqrt (reference T) = c⁻¹ := by
    have : reference T = (c⁻¹) ^ 2 := by
      rw [hc, inv_div, div_pow, Real.sq_sqrt hNpos.le]; rfl
    rw [this, Real.sqrt_sq (inv_nonneg.mpr hc0.le)]
  have hsub : T - c⁻¹ • C = c⁻¹ • (c • T - C) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  -- the normalized distance bound, unsquared
  have hd0 := deviation_nonneg T
  have hlin : ‖c • T - C‖ ≤ 13 * deviation T * (c * ‖T‖) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    calc ‖c • T - C‖ ^ 2 ≤ 169 * N (finrank ℝ E) * deviation T ^ 2 := hdist
      _ = (13 * deviation T * (c * ‖T‖)) ^ 2 := by
          rw [hcT, mul_pow, Real.sq_sqrt hNpos.le]; ring
  rw [hsqrt, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc0)]
  calc c⁻¹ * ‖c • T - C‖ ≤ c⁻¹ * (13 * deviation T * (c * ‖T‖)) :=
        mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hc0.le)
    _ = 13 * deviation T * ‖T‖ := by field_simp

/-- **Corollary 5.10.** For `n ≥ 3` and every nonzero cubic,
`δ(T) ≥ (1/100) dist(T, 𝒞_n)/‖T‖`. For `δ(T) ≤ 1/100` the point `√r_T C` of Theorem 5.9 lies in
the cone and gives `dist ≤ 13 δ(T) ‖T‖`; otherwise `0` lies in the cone and
`dist ≤ ‖T‖ < 100 δ(T) ‖T‖`. -/
theorem rigidityRule_of (hs : StabRule) : RigidityRule := by
  intro E _ _ _ hn T hT
  have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hd0 := deviation_nonneg T
  rw [div_le_iff₀ hpos]
  by_cases hd : deviation T ≤ 1 / 100
  · obtain ⟨-, C, hC, hle⟩ := hs E hn T hT hd
    have h : infDist T (cone E) ≤ ‖T - Real.sqrt (reference T) • C‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (smul_mem_cone_of_mem_orbit _ hC)
    nlinarith
  · have h : infDist T (cone E) ≤ ‖T‖ := by
      simpa using infDist_le_dist_of_mem (x := T) (zero_mem_cone (V := E))
    nlinarith

/-- In dimension three the Cartan orbit is empty (`3 ∉ {5, 8, 14, 26}`), so the Cartan cone is
`{0}`. -/
theorem cone_eq_zero_of_finrank_three (h3 : finrank ℝ E = 3) : cone E = {0} := by
  ext T
  constructor
  · rintro (rfl | ⟨c, C, hC, rfl⟩)
    · rfl
    · exact absurd (allowed_of_mem_orbit hC) (by rw [h3]; simp [allowed])
  · rintro rfl
    exact zero_mem_cone

/-- In dimension three the distance of a cubic to the Cartan cone is its norm. -/
theorem infDist_cone_eq_norm_of_finrank_three (h3 : finrank ℝ E = 3) (T : SymmetricCubic E) :
    infDist T (cone E) = ‖T‖ := by
  rw [cone_eq_zero_of_finrank_three h3, infDist_singleton, dist_zero_right]

omit [FiniteDimensional ℝ E] in
/-- A ternary cubic is nonzero: its cubic form at the axis `e` is `c(4 − 3) = c ≠ 0`. -/
theorem IsTernary.ne_zero {T : SymmetricCubic E} (hT : IsTernary T) : T ≠ 0 := by
  obtain ⟨e, c, he, hc, hf⟩ := hT
  rintro rfl
  have h := hf e
  rw [real_inner_self_eq_norm_sq, he] at h
  simp [cubicForm] at h
  rcases h with h | h
  · exact hc h
  · norm_num at h

/-- A real number `c` is a **valid constant in (1.3)** if `δ(T) ≥ c · dist(T, 𝒞_n)/‖T‖` for every
nonzero cubic in every dimension `n ≥ 3`. -/
def RigidityConstant (c : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    3 ≤ finrank ℝ E → ∀ T : SymmetricCubic E, T ≠ 0 →
      c * infDist T (cone E) / ‖T‖ ≤ deviation T

/-- **The ternary example** (Remark 5.11). In dimension three a ternary cubic has
`δ(T) = 1/14` (Proposition 3.7) and distance `‖T‖` to the Cartan cone `{0}`. -/
theorem ternary_deviation_and_infDist (ht : TernaryRule) (h3 : finrank ℝ E = 3)
    {T : SymmetricCubic E} (hT : IsTernary T) :
    deviation T = 1 / 14 ∧ infDist T (cone E) = ‖T‖ :=
  ⟨((ht E h3).1 T hT.ne_zero).2.mpr hT, infDist_cone_eq_norm_of_finrank_three h3 T⟩

/-- **Remark 5.11, upper end.** No constant above `1/14` is valid in (1.3): the ternary
cubic in dimension three has `δ = 1/14` and relative distance one to the cone. -/
theorem rigidityConstant_le (ht : TernaryRule) {c : ℝ} (hc : RigidityConstant c) :
    c ≤ 1 / 14 := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨-, T, hT0, hT⟩ := ht (EuclideanSpace ℝ (Fin 3)) h3
  have h := hc _ (by rw [h3]) T hT0
  obtain ⟨hdev, hdist⟩ := ternary_deviation_and_infDist ht h3 hT
  rwa [hdist, hdev, mul_div_assoc, div_self (norm_ne_zero_iff.mpr hT0), mul_one] at h

/-- **Remark 5.11.** The optimal constant in (1.3) lies in `[1/100, 1/14]`: `1/100` is
valid (Corollary 5.10), and every valid constant is at most `1/14` (the ternary example). -/
theorem rigidityConstant_bounds (hr : RigidityRule) (ht : TernaryRule) :
    RigidityConstant (1 / 100) ∧ ∀ c : ℝ, RigidityConstant c → c ≤ 1 / 14 :=
  ⟨hr, fun _ hc => rigidityConstant_le ht hc⟩

end

end CubicRigidity
