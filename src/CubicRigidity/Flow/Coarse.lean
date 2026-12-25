module

public import CubicRigidity.Flow.Coarse.Defect
public import CubicRigidity.Flow.Coarse.Numeric
public import CubicRigidity.Rigidity.Spine

/-!
# The coarse distance bound (Lemma 6.6)

Lemma 6.6 assumes `n ≥ 3` and `‖T‖² = N`. If `u = √X(T) ≤ 1/14`, Proposition 6.4 guarantees
that the orbit is nonempty. The conclusion is `infDist T (orbit E) ≤ 4u`.

The estimates here use different intermediate constants. Take the splitting of Lemmas 5.1–5.5 at a
unit maximizer `e` with `δ = u`, choose eigenbases of `A = T(e,·)` on `U` and `V`, and read the
quartic residual `G = F(T) − R` in the adapted basis: its `eeee`, `ee··`, `e···` and `UUVV`
placements control `|a − 1|`, `‖A − A₀‖`, the blocks `UUU, UVV, VVV` and the joint Clifford
defect `d` of the pencil (`Flow.Coarse.*`). Then `d ≤ 1/5`, Lemma 6.5 replaces the pencil by
an exact one at squared Frobenius distance at most `d²/(2(1 − 2d))`, Lemma 5.7 gives the exact cubic `C ∈ 𝒪`, and
(5.10) bounds `‖T − C‖² ≤ 16u²` (`coarse_numeric`).

The theorem takes the normal-form statement `ExactCubicRule` as a hypothesis. It uses neither the
ternary bound nor the distance bound (Theorem 5.9). For a dimension outside `{5, 8, 14, 26}` the
orbit is empty and the distance is `0` by convention.
-/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-- The coefficient bound for `E1` in the defect estimate: with `|μᵢ + 1| ≤ 0.09`, `p ≤ 16` and
`q ≤ 9`, `‖(λ_a μ_i + 1/2)‖ ≤ 3.84 ‖(λ − 1/2, μ + 1)‖` (paper, proof of Lemma 6.6). -/
theorem sqrt_sum_eig_mul_add_half_le {κU κV : Type*} [Fintype κU] [Fintype κV]
    (lamU : κU → ℝ) (lamV : κV → ℝ) (hlV : ∀ i, |lamV i + 1| ≤ 9 / 100)
    (hp : Fintype.card κU ≤ 16) (hq : Fintype.card κV ≤ 9) :
    Real.sqrt (∑ a, ∑ i, (lamU a * lamV i + 1 / 2) ^ 2) ≤
      384 / 100 * Real.sqrt (∑ i, (lamU i - 1 / 2) ^ 2 + ∑ i, (lamV i + 1) ^ 2) := by
  have hμ : ∀ i, lamV i ^ 2 ≤ 11881 / 10000 := fun i => by
    obtain ⟨h1, h2⟩ := abs_le.mp (hlV i); nlinarith
  have hsμ : ∑ i, lamV i ^ 2 ≤ 107 / 10 := by
    calc ∑ i, lamV i ^ 2 ≤ ∑ _i : κV, (11881 / 10000 : ℝ) := Finset.sum_le_sum fun i _ => hμ i
      _ = Fintype.card κV * (11881 / 10000) := by simp
      _ ≤ 107 / 10 := by
        have : (Fintype.card κV : ℝ) ≤ 9 := by exact_mod_cast hq
        nlinarith
  have hterm : ∀ a i, (lamU a * lamV i + 1 / 2) ^ 2 ≤
      147 / 10 * ((lamU a - 1 / 2) ^ 2 * lamV i ^ 2 / (107 / 10) + (lamV i + 1) ^ 2 / 16) := by
    intro a i
    nlinarith [sq_nonneg (4 * ((lamU a - 1 / 2) * lamV i) - 107 / 10 * ((lamV i + 1) / 2))]
  have hsum : ∑ a, ∑ i, (lamU a * lamV i + 1 / 2) ^ 2 ≤
      147 / 10 * ((∑ a, (lamU a - 1 / 2) ^ 2) * (∑ i, lamV i ^ 2) / (107 / 10) +
        Fintype.card κU * (∑ i, (lamV i + 1) ^ 2) / 16) := by
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hterm a i).trans
      (le_of_eq ?_)
    have e1 : ∑ a, ∑ i, ((lamU a - 1 / 2) ^ 2 * lamV i ^ 2 / (107 / 10) + (lamV i + 1) ^ 2 / 16) =
        (∑ a, (lamU a - 1 / 2) ^ 2) * (∑ i, lamV i ^ 2) / (107 / 10) +
          Fintype.card κU * (∑ i, (lamV i + 1) ^ 2) / 16 := by
      have h : ∀ a, ∑ i, ((lamU a - 1 / 2) ^ 2 * lamV i ^ 2 / (107 / 10) +
          (lamV i + 1) ^ 2 / 16) = (lamU a - 1 / 2) ^ 2 * (∑ i, lamV i ^ 2) / (107 / 10) +
          (∑ i, (lamV i + 1) ^ 2) / 16 := fun a => by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
      rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [← e1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hA : 0 ≤ ∑ a, (lamU a - 1 / 2) ^ 2 := by positivity
  have hB : 0 ≤ ∑ i, (lamV i + 1) ^ 2 := by positivity
  have hp' : (Fintype.card κU : ℝ) ≤ 16 := by exact_mod_cast hp
  have h2 : ∑ a, ∑ i, (lamU a * lamV i + 1 / 2) ^ 2 ≤
      (384 / 100) ^ 2 * (∑ i, (lamU i - 1 / 2) ^ 2 + ∑ i, (lamV i + 1) ^ 2) := by
    refine hsum.trans ?_
    have h3 : (∑ a, (lamU a - 1 / 2) ^ 2) * (∑ i, lamV i ^ 2) / (107 / 10) ≤
        ∑ a, (lamU a - 1 / 2) ^ 2 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    have h4 : (Fintype.card κU : ℝ) * (∑ i, (lamV i + 1) ^ 2) / 16 ≤ ∑ i, (lamV i + 1) ^ 2 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    nlinarith
  calc Real.sqrt (∑ a, ∑ i, (lamU a * lamV i + 1 / 2) ^ 2)
      ≤ Real.sqrt ((384 / 100) ^ 2 * (∑ i, (lamU i - 1 / 2) ^ 2 + ∑ i, (lamV i + 1) ^ 2)) :=
        Real.sqrt_le_sqrt h2
    _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The map `x ↦ T(·,·,x)` from `V` to `U ⊗ U` is bounded by `14.46` in squared Frobenius norm, from the sharp
pencil bound `‖P(v)x‖² ≤ 1.205 ‖v‖²‖x‖²` and `p ≤ 16`. -/
theorem sum_sq_apply_slice_le {T : SymmetricCubic E} {e : E} (F : Frame T e)
    (hB : Bounds F.pencil (69 / 100) (1205 / 1000)) {κU : Type*} [Fintype κU]
    (bU : OrthonormalBasis κU ℝ F.U) (hp : Fintype.card κU ≤ 16) (x : F.V) :
    ∑ a, ∑ b, T.apply (bU a) (bU b) x ^ 2 ≤ 1446 / 100 * ‖x‖ ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hT : ∀ a b, T.apply (bU a) (bU b) x ^ 2 = 3 / 4 * ⟪F.pencil x (bU a), bU b⟫ ^ 2 := by
    intro a b
    rw [F.inner_pencil]
    field_simp
    rw [h3]; ring
  have hrow : ∀ a, ∑ b, T.apply (bU a) (bU b) x ^ 2 ≤ 3 / 4 * (1205 / 1000 * ‖x‖ ^ 2) := by
    intro a
    simp only [hT, ← Finset.mul_sum, bU.sum_sq_inner_left]
    have := (hB x (bU a)).2
    rw [bU.orthonormal.1 a] at this
    nlinarith
  calc ∑ a, ∑ b, T.apply (bU a) (bU b) x ^ 2
      ≤ ∑ _a : κU, 3 / 4 * (1205 / 1000 * ‖x‖ ^ 2) := Finset.sum_le_sum fun a _ => hrow a
    _ = Fintype.card κU * (3 / 4 * (1205 / 1000 * ‖x‖ ^ 2)) := by simp
    _ ≤ 1446 / 100 * ‖x‖ ^ 2 := by
        have : (Fintype.card κU : ℝ) ≤ 16 := by exact_mod_cast hp
        nlinarith [sq_nonneg ‖x‖]

/-- **Lemma 6.6.** Assume the normal-form statement `ExactCubicRule` (Lemma 5.7 with
(5.10)). If `‖T‖² = N` and `u = √X(T) ≤ 1/14`, then `infDist T (orbit E) ≤ 4u`. -/
theorem coarse_of (hx : ExactCubicRule) {T : SymmetricCubic E}
    (hT : ‖T‖ ^ 2 = N (finrank ℝ E)) (hu : Real.sqrt (X T) ≤ 1 / 14) :
    Metric.infDist T (orbit E) ≤ 4 * Real.sqrt (X T) := by
  set u := Real.sqrt (X T) with hudef
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hX : X T = u ^ 2 := (Real.sq_sqrt (X_nonneg_of_norm_sq_eq hT)).symm
  by_cases hn : allowed (finrank ℝ E)
  swap
  · have hO : orbit E = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt orbit_nonempty_iff.mp hn)
    rw [hO, Metric.infDist_empty]; positivity
  have h4 : 4 ≤ finrank ℝ E := by rcases hn with h | h | h | h <;> omega
  have hS : Standing T u := ⟨h4, hT, deviation_le_sqrt_X hT, hu⟩
  obtain ⟨⟨e, he⟩, hall⟩ := spineRule E T u hS
  obtain ⟨F, hsplit, -, -, hsharp, hprod⟩ := hall e he
  obtain ⟨hsq, -, ha, -, -, -, hAU, hAV, -, -, -⟩ := hsplit
  obtain ⟨m, hm0, hp, hq, -, hm, -, -⟩ := hprod
  have he1 : ‖e‖ = 1 := he.1
  have hm8 : m ≤ 8 := by rcases hm with h | h | h | h <;> omega
  -- eigenbases of `A` on `U` and on `V`
  have hsU : F.AU.IsSymmetric := fun x y => by
    simp only [Submodule.coe_inner, F.AU_apply]; exact T.L_isSymmetric e x y
  have hsV : F.AV.IsSymmetric := fun x y => by
    simp only [Submodule.coe_inner, F.AV_apply]; exact T.L_isSymmetric e x y
  set bU := hsU.eigenvectorBasis rfl with hbU
  set bV := hsV.eigenvectorBasis rfl with hbV
  set lamU := hsU.eigenvalues rfl with hlamU
  set lamV := hsV.eigenvalues rfl with hlamV
  have hUs : ∀ a, F.AU (bU a) = lamU a • bU a := fun a => by
    rw [hbU, hsU.apply_eigenvectorBasis]; rfl
  have hVs : ∀ i, F.AV (bV i) = lamV i • bV i := fun i => by
    rw [hbV, hsV.apply_eigenvectorBasis]; rfl
  have hUe : ∀ a, T.L e (bU a) = lamU a • (bU a : E) := fun a => by
    rw [← F.AU_apply, hUs]; rfl
  have hVe : ∀ i, T.L e (bV i) = lamV i • (bV i : E) := fun i => by
    rw [← F.AV_apply, hVs]; rfl
  have hnU : ∀ a, ‖(F.AU - (1 / 2 : ℝ) • 1) (bU a)‖ = |lamU a - 1 / 2| := fun a => by
    rw [LinearMap.sub_apply, hUs, LinearMap.smul_apply, Module.End.one_apply, ← sub_smul,
      norm_smul, bU.orthonormal.1 a, mul_one, Real.norm_eq_abs]
  have hnV : ∀ i, ‖(F.AV + 1) (bV i)‖ = |lamV i + 1| := fun i => by
    rw [LinearMap.add_apply, hVs, Module.End.one_apply,
      show lamV i • bV i + bV i = (lamV i + 1) • bV i by rw [add_smul, one_smul], norm_smul, bV.orthonormal.1 i, mul_one, Real.norm_eq_abs]
  have hlU : ∀ a, |lamU a - 1 / 2| ≤ 9 / 100 := fun a => by
    have := hAU (bU a); rw [hnU, bU.orthonormal.1 a] at this; linarith
  have hlV : ∀ i, |lamV i + 1| ≤ 9 / 100 := fun i => by
    have := hAV (bV i); rw [hnV, bV.orthonormal.1 i] at this; linarith
  have hcU : Fintype.card (Fin (finrank ℝ F.U)) = 2 * m := by rw [Fintype.card_fin, hp]
  have hcV : Fintype.card (Fin (finrank ℝ F.V)) = m + 1 := by rw [Fintype.card_fin, hq]
  have hpq : (Fintype.card (Fin (finrank ℝ F.U)) : ℝ) / 4 +
      Fintype.card (Fin (finrank ℝ F.V)) ≤ 13 := by
    rw [hcU, hcV]; push_cast
    have : (m : ℝ) ≤ 8 := by exact_mod_cast hm8
    linarith
  -- the named quantities
  set a := cubicForm T e with hadef
  set R2 := ∑ w, (2 * frameEig lamU lamV w ^ 2 + a * frameEig lamU lamV w - 1) ^ 2 with hR2
  set DD := ∑ i, (lamU i - 1 / 2) ^ 2 + ∑ i, (lamV i + 1) ^ 2 with hDD
  set G2 := ∑ a, ∑ b, ∑ i, ∑ j, fourDefect T (bU a) (bU b) (bV i) (bV j) ^ 2 with hG2
  set L2 := ∑ a, ∑ b, ∑ c, T.apply (bU a) (bU b) (bU c) ^ 2 with hL2
  set J2 := ∑ a, ∑ i, ∑ j, T.apply (bU a) (bV i) (bV j) ^ 2 with hJ2
  set K2 := ∑ i, ∑ j, ∑ k, T.apply (bV i) (bV j) (bV k) ^ 2 with hK2
  set dd := defectSq (fun k => F.pencil (bV k)) with hdd
  have hR0 : 0 ≤ R2 := by positivity
  have hDD0 : 0 ≤ DD := by positivity
  have hG0 : 0 ≤ G2 := by positivity
  have hL0 : 0 ≤ L2 := by positivity
  have hJ0 : 0 ≤ J2 := by positivity
  have hK0 : 0 ≤ K2 := by positivity
  have hdd0 : 0 ≤ dd := by
    rw [hdd, defectSq_eq_sum F bU bV]; positivity
  -- the placement count
  have hplace := fourDefect_placements_le_X F bU bV he1 hT
  rw [fourDefect_eeee he1 hsq,
    sum_sq_fourDefect_ee (F := F) (bU := bU) (bV := bV) he1 hsq hUe hVe] at hplace
  have hEge := sum_sq_fourDefect_e_ge (F := F) (bU := bU) (bV := bV) he1 hUe hVe hlU hlV
  rw [← hadef] at hplace
  have hsum : (a ^ 2 - 1) ^ 2 + 2 / 3 * Real.sqrt R2 ^ 2 +
      (6724 / 10000 * (Real.sqrt L2 ^ 2 + 3 * Real.sqrt J2 ^ 2) +
        33124 / 10000 * Real.sqrt K2 ^ 2) + 6 * Real.sqrt G2 ^ 2 ≤ u ^ 2 := by
    rw [Real.sq_sqrt hR0, Real.sq_sqrt hL0, Real.sq_sqrt hJ0, Real.sq_sqrt hK0,
      Real.sq_sqrt hG0, ← hX]
    linarith
  -- the tangent factor
  have hD := tangent_factor_bound lamU lamV a hlU hlV hpq
  -- the defect
  have hs : ∀ x : F.V, ∑ a, ∑ b, T.apply (bU a) (bU b) x ^ 2 ≤ 1446 / 100 * ‖x‖ ^ 2 :=
    sum_sq_apply_slice_le F hsharp.2.2 bU (by rw [hcU]; omega)
  have hd := three_halves_sqrt_defectSq_le F bU bV he1 hUe hVe _ hs
  have hE1 := sqrt_sum_eig_mul_add_half_le lamU lamV hlV (by rw [hcU]; omega)
    (by rw [hcV]; omega)
  have hs381 : Real.sqrt (1446 / 100) ≤ 381 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hd' : 3 / 2 * Real.sqrt dd ≤ 3 * Real.sqrt G2 + 384 / 100 * Real.sqrt DD +
      Real.sqrt L2 * Real.sqrt J2 + 381 / 100 * Real.sqrt K2 + 2 * Real.sqrt J2 ^ 2 := by
    rw [Real.sq_sqrt hJ0]
    have := mul_le_mul_of_nonneg_right hs381 (Real.sqrt_nonneg K2)
    linarith
  -- the numerical chain
  obtain ⟨hd5, hcost⟩ := coarse_numeric hu0 hu (by rw [hadef]; exact ha) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsum hD hd'
  -- rounding and the exact cubic
  obtain ⟨Q, hQs, hQq, -, hQcost, -⟩ :=
    coeffround_pencil bV F.pencil F.pencil_isSymmetric hd5
  obtain ⟨⟨C, hC⟩, hCall⟩ := hx E T e F m Q he1 hm0 hp hq ⟨hQs, hQq⟩
  obtain ⟨hCo, hCcost⟩ := hCall C hC
  have hTC := hCcost hsq _ _ bU bV
  simp only [hnU, hnV, sq_abs] at hTC
  have hpen : ∑ j, ∑ i, ‖(F.pencil (bV j) - Q (bV j)) (bU i)‖ ^ 2 =
      ∑ j, frobSq (F.pencil (bV j) - Q (bV j)) :=
    Finset.sum_congr rfl fun j _ => (frobSq_eq_sum bU _).symm
  rw [hpen] at hTC
  have hcost2 : ‖T - C‖ ^ 2 ≤ 16 * u ^ 2 := by
    rw [hTC, ← hadef, ← hDD, ← hL2, ← hJ2, ← hK2, ← Real.sq_sqrt hL0, ← Real.sq_sqrt hJ0,
      ← Real.sq_sqrt hK0]
    have hDsq : Real.sqrt DD ^ 2 = DD := Real.sq_sqrt hDD0
    have hdsq : Real.sqrt dd ^ 2 = dd := Real.sq_sqrt hdd0
    have hden : 0 < 2 * (1 - 2 * Real.sqrt dd) := by linarith
    have hQc : ∑ j, frobSq (F.pencil (bV j) - Q (bV j)) ≤
        Real.sqrt dd ^ 2 / (2 * (1 - 2 * Real.sqrt dd)) := by rw [hdsq]; exact hQcost
    rw [hDsq] at hcost
    linarith
  have hTC4 : ‖T - C‖ ≤ 4 * u := by
    have h16 : (16 : ℝ) * u ^ 2 = (4 * u) ^ 2 := by ring
    rw [h16] at hcost2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hcost2
  calc Metric.infDist T (orbit E) ≤ dist T C := Metric.infDist_le_dist_of_mem hCo
    _ = ‖T - C‖ := dist_eq_norm T C
    _ ≤ 4 * u := hTC4

end

end CubicRigidity
