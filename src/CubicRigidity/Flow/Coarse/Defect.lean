module

public import CubicRigidity.Flow.Coarse.Tangent
public import CubicRigidity.Tools.CoeffRound

/-!
# The joint defect of the pencil from the quartic residual

In the proof of Lemma 6.6 (paper, §6) the joint Clifford defect `𝒟ᵢⱼ = ½(PᵢPⱼ + PⱼPᵢ) − δᵢⱼ I`
of the pencil `Pᵢ = P(vᵢ)` of (5.4) is read off from the `UUVV` entries of `G = F(T) − R`.
For `a, b` indexing an eigenbasis of `U` and `i, j` one of `V` (`entry_defect`),

`(3/2)(𝒟ᵢⱼ)_{ab} = 3 G_{abij} − δ_{ab}δ_{ij}(λ_a μ_i + 1/2) − Σ_{c∈U} T_{abc}T_{ijc}
   − Σ_{k∈V} (T_{abk}T_{ijk} + T_{aik}T_{bjk} + T_{ajk}T_{bik})`.

Minkowski's and Cauchy–Schwarz's inequalities then give (`three_halves_sqrt_defectSq_le`)

`(3/2) d ≤ 3 ‖G_UUVV‖ + ‖(λ_a μ_i + 1/2)‖ + L J + √s K + 2 J²`,

where `L, J, K` are the Frobenius norms of the blocks `UUU, UVV, VVV` and `s` bounds the
square of the norm of the map `x ↦ T(·,·,x)` from `V` to `U ⊗ U`, with the Frobenius norm on `U ⊗ U`.
-/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : SymmetricCubic E} {e : E} (F : Frame T e)
  {κU κV : Type*} [Fintype κU] [Fintype κV] [DecidableEq κU] [DecidableEq κV]
  (bU : OrthonormalBasis κU ℝ F.U) (bV : OrthonormalBasis κV ℝ F.V)
  {lamU : κU → ℝ} {lamV : κV → ℝ}

/-- **The `UUVV` entries of `G` and the joint defect** (paper, proof of Lemma 6.6). -/
theorem entry_defect (he : ‖e‖ = 1) (hU : ∀ a, T.L e (bU a) = lamU a • (bU a : E))
    (hV : ∀ i, T.L e (bV i) = lamV i • (bV i : E)) (a b : κU) (i j : κV) :
    3 / 2 * ⟪cliffordDefect (fun k => F.pencil (bV k)) i j (bU a), bU b⟫ =
      3 * fourDefect T (bU a) (bU b) (bV i) (bV j) -
        (if a = b then 1 else 0) * (if i = j then 1 else 0) * (lamU a * lamV i + 1 / 2) -
        ∑ c, T.apply (bU a) (bU b) (bU c) * T.apply (bV i) (bV j) (bU c) -
        ∑ k, (T.apply (bU a) (bU b) (bV k) * T.apply (bV i) (bV j) (bV k) +
          T.apply (bU a) (bV i) (bV k) * T.apply (bU b) (bV j) (bV k) +
          T.apply (bU a) (bV j) (bV k) * T.apply (bU b) (bV i) (bV k)) := by
  -- Parseval in the adapted basis and in `U`
  have hP : ∀ X Y : E, ⟪X, Y⟫ = ⟪X, e⟫ * ⟪Y, e⟫ + ∑ c, ⟪X, (bU c : E)⟫ * ⟪Y, (bU c : E)⟫ +
      ∑ k, ⟪X, (bV k : E)⟫ * ⟪Y, (bV k : E)⟫ := fun X Y => by
    rw [← (frameBasis F bU bV he).sum_inner_mul_inner X Y]
    simp only [frameBasis_apply, frameVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.univ_unique, Finset.sum_singleton, real_inner_comm Y]
    ring
  have hPU : ∀ x y : F.U, ⟪x, y⟫ = ∑ c, ⟪x, bU c⟫ * ⟪y, bU c⟫ := fun x y => by
    rw [← bU.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun c _ => by rw [real_inner_comm y]
  have hUU : ∀ a b, ⟪(bU a : E), (bU b : E)⟫ = if a = b then 1 else 0 := fun a b => by
    rw [← Submodule.coe_inner, orthonormal_iff_ite.mp bU.orthonormal]
  have hVV : ∀ i j, ⟪(bV i : E), (bV j : E)⟫ = if i = j then 1 else 0 := fun i j => by
    rw [← Submodule.coe_inner, orthonormal_iff_ite.mp bV.orthonormal]
  have hUV : ∀ a i, ⟪(bU a : E), (bV i : E)⟫ = 0 := fun a i =>
    F.inner_of_mem_U_of_mem_V (bU a).2 (bV i).2
  have hVU : ∀ i a, ⟪(bV i : E), (bU a : E)⟫ = 0 := fun i a => by
    rw [real_inner_comm]; exact hUV a i
  have heU : ∀ a y, ⟪T.L (bU a : E) y, e⟫ = lamU a * ⟪(bU a : E), y⟫ := fun a y => by
    rw [real_inner_comm]; exact inner_e_L_of_eig (hU a)
  have heV : ∀ i y, ⟪T.L (bV i : E) y, e⟫ = lamV i * ⟪(bV i : E), y⟫ := fun i y => by
    rw [real_inner_comm]; exact inner_e_L_of_eig (hV i)
  -- the defect side
  have hpen : ∀ (k : κV) (x y : F.U),
      ⟪F.pencil (bV k) x, y⟫ = 2 * T.apply x y (bV k) / Real.sqrt 3 := fun k x y =>
    F.inner_pencil _ _ _
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hprod : ∀ k l : κV, ⟪F.pencil (bV k) (F.pencil (bV l) (bU a)), bU b⟫ =
      4 / 3 * ∑ c, T.apply (bU a) (bV l) (bU c) * T.apply (bU b) (bV k) (bU c) := by
    intro k l
    rw [F.pencil_isSymmetric (bV k) _ (bU b), hPU]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hpen, hpen, T.apply_swap₂₃ (bU a) (bU c), T.apply_swap₂₃ (bU b) (bU c)]
    field_simp
    rw [h3]; ring
  have hdef : ⟪cliffordDefect (fun k => F.pencil (bV k)) i j (bU a), bU b⟫ =
      1 / 2 * (⟪F.pencil (bV i) (F.pencil (bV j) (bU a)), bU b⟫ +
        ⟪F.pencil (bV j) (F.pencil (bV i) (bU a)), bU b⟫) -
      (if i = j then 1 else 0) * (if a = b then 1 else 0) := by
    unfold cliffordDefect
    have hab : ⟪(bU a), (bU b)⟫ = if a = b then 1 else 0 := by
      rw [Submodule.coe_inner]; exact hUU a b
    by_cases hij : i = j
    · simp only [hij, if_true, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
        Module.End.mul_apply, Module.End.one_apply, inner_sub_left, real_inner_smul_left,
        inner_add_left, hab]
      ring
    · simp only [hij, if_false, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
        Module.End.mul_apply, LinearMap.zero_apply, inner_sub_left, real_inner_smul_left,
        inner_add_left, inner_zero_left]
      ring
  rw [hdef, hprod, hprod]
  -- the residual side
  unfold fourDefect
  rw [hP (T.L (bU a : E) (bU b)), hP (T.L (bU a : E) (bV i)), hP (T.L (bU a : E) (bV j))]
  simp only [heU, heV, hUU, hUV, hVV, hVU]
  have hap : ∀ x y z : E, ⟪T.L x y, z⟫ = T.apply x y z := fun _ _ _ => rfl
  simp only [hap, Finset.sum_add_distrib]
  ring

/-- The squared defect as the sum of squared matrix entries in the bases `(u_a)`, `(v_i)`. -/
theorem defectSq_eq_sum :
    defectSq (fun k => F.pencil (bV k)) =
      ∑ a, ∑ b, ∑ i, ∑ j, ⟪cliffordDefect (fun k => F.pencil (bV k)) i j (bU a), bU b⟫ ^ 2 := by
  unfold defectSq
  simp only [frobSq_eq_sum bU, ← bU.sum_sq_inner_left]
  rw [sum_comm₂₃, sum_comm₁₂, sum_comm₃₄, sum_comm₂₃]

/-- The slice bound in coordinates: if `Σ_{ab} T(u_a,u_b,x)² ≤ s ‖x‖²` on `V`, then for every
coefficient vector `c`, `Σ_{ab} (Σ_k c_k T(u_a,u_b,v_k))² ≤ s Σ_k c_k²`. -/
theorem slice_coord_le (s : ℝ)
    (hs : ∀ x : F.V, ∑ a, ∑ b, T.apply (bU a) (bU b) x ^ 2 ≤ s * ‖x‖ ^ 2) (c : κV → ℝ) :
    ∑ a, ∑ b, (∑ k, T.apply (bU a) (bU b) (bV k) * c k) ^ 2 ≤ s * ∑ k, c k ^ 2 := by
  set x : F.V := ∑ k, c k • bV k
  have hx : ‖x‖ ^ 2 = ∑ k, c k ^ 2 := by
    have : x = bV.repr.symm (WithLp.toLp 2 c) := by
      rw [← bV.sum_repr_symm]
    rw [this, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  have hT : ∀ a b, T.apply (bU a) (bU b) x = ∑ k, T.apply (bU a) (bU b) (bV k) * c k := by
    intro a b
    simp only [x, apply, Submodule.coe_sum, Submodule.coe_smul, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun k _ => by ring
  have := hs x
  simp only [hT, hx] at this
  exact this

/-- **The defect bound** (paper, proof of Lemma 6.6):
`(3/2) d ≤ 3 ‖G_UUVV‖ + ‖(λ_a μ_i + 1/2)‖ + L J + √s K + 2 J²`, with `L² = Σ T_{UUU}²`,
`J² = Σ T_{UVV}²` (one placement), `K² = Σ T_{VVV}²` and `s` a bound for the square
of the norm of the map `x ↦ T(·,·,x)` from `V` to `U ⊗ U`, with the Frobenius norm on `U ⊗ U`. -/
theorem three_halves_sqrt_defectSq_le (he : ‖e‖ = 1)
    (hU : ∀ a, T.L e (bU a) = lamU a • (bU a : E))
    (hV : ∀ i, T.L e (bV i) = lamV i • (bV i : E)) (s : ℝ)
    (hs : ∀ x : F.V, ∑ a, ∑ b, T.apply (bU a) (bU b) x ^ 2 ≤ s * ‖x‖ ^ 2) :
    3 / 2 * Real.sqrt (defectSq (fun k => F.pencil (bV k))) ≤
      3 * Real.sqrt (∑ a, ∑ b, ∑ i, ∑ j, fourDefect T (bU a) (bU b) (bV i) (bV j) ^ 2) +
      Real.sqrt (∑ a, ∑ i, (lamU a * lamV i + 1 / 2) ^ 2) +
      Real.sqrt (∑ a, ∑ b, ∑ c, T.apply (bU a) (bU b) (bU c) ^ 2) *
        Real.sqrt (∑ a, ∑ i, ∑ j, T.apply (bU a) (bV i) (bV j) ^ 2) +
      Real.sqrt s * Real.sqrt (∑ i, ∑ j, ∑ k, T.apply (bV i) (bV j) (bV k) ^ 2) +
      2 * ∑ a, ∑ i, ∑ j, T.apply (bU a) (bV i) (bV j) ^ 2 := by
  rw [defectSq_eq_sum F bU bV]
  have h32 : 3 / 2 * Real.sqrt (∑ a, ∑ b, ∑ i, ∑ j,
        ⟪cliffordDefect (fun k => F.pencil (bV k)) i j (bU a), bU b⟫ ^ 2) =
      Real.sqrt (∑ a, ∑ b, ∑ i, ∑ j,
        (3 / 2 * ⟪cliffordDefect (fun k => F.pencil (bV k)) i j (bU a), bU b⟫) ^ 2) := by
    have : ∑ a, ∑ b, ∑ i, ∑ j,
        (3 / 2 * ⟪cliffordDefect (fun k => F.pencil (bV k)) i j (bU a), bU b⟫) ^ 2 =
        (3 / 2) ^ 2 * ∑ a, ∑ b, ∑ i, ∑ j,
          ⟪cliffordDefect (fun k => F.pencil (bV k)) i j (bU a), bU b⟫ ^ 2 := by
      simp only [mul_pow, Finset.mul_sum]
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h32]
  simp only [entry_defect F bU bV he hU hV, Finset.sum_add_distrib]
  -- Minkowski: split off the six pieces
  have m1 := sqrt_sum4_sub_le
    (fun a b i j => 3 * fourDefect T (bU a) (bU b) (bV i) (bV j) -
      (if a = b then 1 else 0) * (if i = j then 1 else 0) * (lamU a * lamV i + 1 / 2) -
      ∑ c, T.apply (bU a) (bU b) (bU c) * T.apply (bV i) (bV j) (bU c))
    (fun a b i j => ∑ k, T.apply (bU a) (bU b) (bV k) * T.apply (bV i) (bV j) (bV k) +
      ∑ k, T.apply (bU a) (bV i) (bV k) * T.apply (bU b) (bV j) (bV k) +
      ∑ k, T.apply (bU a) (bV j) (bV k) * T.apply (bU b) (bV i) (bV k))
  have m2 := sqrt_sum4_sub_le
    (fun a b i j => 3 * fourDefect T (bU a) (bU b) (bV i) (bV j) -
      (if a = b then 1 else 0) * (if i = j then 1 else 0) * (lamU a * lamV i + 1 / 2))
    (fun a b i j => ∑ c, T.apply (bU a) (bU b) (bU c) * T.apply (bV i) (bV j) (bU c))
  have m3 := sqrt_sum4_sub_le
    (fun a b i j => 3 * fourDefect T (bU a) (bU b) (bV i) (bV j))
    (fun a b i j => (if a = b then 1 else 0) * (if i = j then 1 else 0) *
      (lamU a * lamV i + 1 / 2))
  have m4 := sqrt_sum4_add_le
    (fun a b i j => ∑ k, T.apply (bU a) (bU b) (bV k) * T.apply (bV i) (bV j) (bV k) +
      ∑ k, T.apply (bU a) (bV i) (bV k) * T.apply (bU b) (bV j) (bV k))
    (fun a b i j => ∑ k, T.apply (bU a) (bV j) (bV k) * T.apply (bU b) (bV i) (bV k))
  have m5 := sqrt_sum4_add_le
    (fun a b i j => ∑ k, T.apply (bU a) (bU b) (bV k) * T.apply (bV i) (bV j) (bV k))
    (fun a b i j => ∑ k, T.apply (bU a) (bV i) (bV k) * T.apply (bU b) (bV j) (bV k))
  beta_reduce at m1 m2 m3 m4 m5
  -- the six bounds
  set G2 := ∑ a, ∑ b, ∑ i, ∑ j, fourDefect T (bU a) (bU b) (bV i) (bV j) ^ 2
  set L2 := ∑ a, ∑ b, ∑ c, T.apply (bU a) (bU b) (bU c) ^ 2
  set J2 := ∑ a, ∑ i, ∑ j, T.apply (bU a) (bV i) (bV j) ^ 2
  set K2 := ∑ i, ∑ j, ∑ k, T.apply (bV i) (bV j) (bV k) ^ 2
  have hJ0 : 0 ≤ J2 := by positivity
  have hK0 : 0 ≤ K2 := by positivity
  have b1 : Real.sqrt (∑ a, ∑ b, ∑ i, ∑ j,
      (3 * fourDefect T (bU a) (bU b) (bV i) (bV j)) ^ 2) = 3 * Real.sqrt G2 := by
    have : ∑ a, ∑ b, ∑ i, ∑ j, (3 * fourDefect T (bU a) (bU b) (bV i) (bV j)) ^ 2 =
        3 ^ 2 * G2 := by simp only [G2, mul_pow, Finset.mul_sum]
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have b2 : ∑ a, ∑ b, ∑ i, ∑ j, ((if a = b then 1 else 0) * (if i = j then 1 else 0) *
      (lamU a * lamV i + 1 / 2)) ^ 2 = ∑ a, ∑ i, (lamU a * lamV i + 1 / 2) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  have b3 : Real.sqrt (∑ a, ∑ b, ∑ i, ∑ j,
      (∑ c, T.apply (bU a) (bU b) (bU c) * T.apply (bV i) (bV j) (bU c)) ^ 2) ≤
      Real.sqrt L2 * Real.sqrt J2 := by
    have h := sum4_sq_contract_le (fun a b c => T.apply (bU a) (bU b) (bU c))
      (fun i j c => T.apply (bV i) (bV j) (bU c))
    have hJ' : ∑ i, ∑ j, ∑ c, T.apply (bV i) (bV j) (bU c) ^ 2 = J2 := by
      simp only [fun i j c => (T.apply_swap₂₃ (bV i : E) (bV j) (bU c)).trans
        (T.apply_swap₁₂ (bV i : E) (bU c) (bV j))]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
      exact Finset.sum_comm
    rw [hJ'] at h
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h
  have b4 : Real.sqrt (∑ a, ∑ b, ∑ i, ∑ j,
      (∑ k, T.apply (bU a) (bU b) (bV k) * T.apply (bV i) (bV j) (bV k)) ^ 2) ≤
      Real.sqrt s * Real.sqrt K2 := by
    have h : ∑ a, ∑ b, ∑ i, ∑ j,
        (∑ k, T.apply (bU a) (bU b) (bV k) * T.apply (bV i) (bV j) (bV k)) ^ 2 ≤ s * K2 := by
      rw [sum_comm₂₃, sum_comm₁₂, sum_comm₃₄, sum_comm₂₃]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        slice_coord_le F bU bV s hs (fun k => T.apply (bV i) (bV j) (bV k))).trans (le_of_eq ?_)
      simp only [K2, Finset.mul_sum]
    rw [← Real.sqrt_mul' s hK0]
    exact Real.sqrt_le_sqrt h
  have b5 : Real.sqrt (∑ a, ∑ b, ∑ i, ∑ j,
      (∑ k, T.apply (bU a) (bV i) (bV k) * T.apply (bU b) (bV j) (bV k)) ^ 2) ≤ J2 := by
    have h := sum4_sq_contract_cross_le (fun a i k => T.apply (bU a) (bV i) (bV k))
      (fun a i k => T.apply (bU a) (bV i) (bV k))
    rw [← Real.sqrt_mul_self hJ0]
    exact Real.sqrt_le_sqrt h
  have b6 : Real.sqrt (∑ a, ∑ b, ∑ i, ∑ j,
      (∑ k, T.apply (bU a) (bV j) (bV k) * T.apply (bU b) (bV i) (bV k)) ^ 2) ≤ J2 := by
    have h := sum4_sq_contract_cross_le (fun a i k => T.apply (bU a) (bV i) (bV k))
      (fun a i k => T.apply (bU a) (bV i) (bV k))
    rw [sum_comm₃₄, ← Real.sqrt_mul_self hJ0]
    exact Real.sqrt_le_sqrt h
  rw [b1, b2] at m3
  linarith

end

end CubicRigidity
