module

public import CubicRigidity.Flow.Squares.Residual
public import CubicRigidity.Floor.CartanSphere
public import CubicRigidity.Core.Cartan
public import ThirteenPlanes.PencilFlow.Gradient.Floor

/-!
# The equality case of the floor

The residual `E(Y)` vanishes exactly when `Y` is harmonic (zero trace vector) and eikonal
(`‖Y(x,x)‖² = ‖x‖⁴`). By Cartan's classification (Theorem 2.3, formalized as
`CubicRigidity.eikonal_traceFree_classification`) this happens, in dimension `n ≥ 3`, exactly on
the orbit of the Cartan cubic. With the sum of squares this gives the equality case of the floor:
`A(κ) = A*` iff `κ ∈ k · 𝒪`, `k² = 2/(n+10)` (paper, Lemma 6.3).

## Main results

* `residual_eq_zero_iff`: `E(Y) = 0 ↔ h(Y) = 0 ∧ ∀ x, ‖Y(x,x)‖² = ‖x‖⁴`.
* `residual_eq_zero_iff_mem_orbit`: for `n ≥ 3`, `E(Y) = 0 ↔ Y ∈ 𝒪`.
* `aFunction_eq_floorA_iff`: for `n ≥ 3`, `A(κ) = A* ↔ κ ∈ k • 𝒪`.

## References

* É. Cartan, Sur des familles remarquables d'hypersurfaces isoparamétriques dans les espaces
  sphériques, Math. Z. 45 (1939); V. G. Tkachev, Proc. Amer. Math. Soc. 138 (2010), Theorem 1.1.
-/

@[expose] public section

open scoped RealInnerProductSpace Pointwise

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.Quartic ThirteenPlanes.Peirce

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)

/-- Every cubic of the Cartan orbit is harmonic and eikonal (paper, Lemma 3.2). -/
theorem traceFree_and_eikonal_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    C.TraceFree ∧ ∀ x : V, ‖C.squareMap x‖ ^ 2 = ‖x‖ ^ 4 := by
  rcases hC with ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩
  · obtain ⟨h1, h2, -, -⟩ := realCartan_pullback I
    exact ⟨h2, fun x => by rw [h1 x]; ring⟩
  · obtain ⟨h1, h2, -, -⟩ := complexCartan_pullback I
    exact ⟨h2, fun x => by rw [h1 x]; ring⟩
  · obtain ⟨h1, h2, -, -⟩ := quaternionCartan_pullback I
    exact ⟨h2, fun x => by rw [h1 x]; ring⟩
  · obtain ⟨h1, h2, -, -⟩ := nativeCartan_pullback I
    exact ⟨h2, fun x => by rw [h1 x]; ring⟩

/-- Cartan's classification in orbit form (Theorem 2.3): in dimension `n ≥ 3` a harmonic
eikonal cubic lies in the Cartan orbit. -/
theorem mem_orbit_of_traceFree_eikonal (hn : 3 ≤ Module.finrank ℝ V) {T : SymmetricCubic V}
    (hT : T.TraceFree) (hsq : ∀ x : V, ‖T.squareMap x‖ ^ 2 = ‖x‖ ^ 4) : T ∈ orbit V := by
  rcases eikonal_traceFree_classification hn T hT hsq with
    ⟨-, I, h⟩ | ⟨-, I, h⟩ | ⟨-, I, h⟩ | ⟨-, I, h⟩
  · exact Or.inl ⟨I, h⟩
  · exact Or.inr (Or.inl ⟨I, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨I, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨I, h⟩))

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
/-- Every coordinate vector comes from a vector of `V`. -/
theorem exists_coords_eq (φ : ι → ℝ) : ∃ y : V, (fun i => ⟪e i, y⟫) = φ := by
  refine ⟨e.repr.symm (WithLp.toLp 2 φ), ?_⟩
  funext i; rw [← e.repr_apply_apply]; simp

/-- **Zero set of the residual**: `E(Y) = 0` iff `Y` is harmonic and eikonal. -/
theorem residual_eq_zero_iff (Y : SymmetricCubic V) :
    residual e Y = 0 ↔ Y.TraceFree ∧ ∀ x : V, ‖Y.squareMap x‖ ^ 2 = ‖x‖ ^ 4 := by
  have hsum := norm_residual_sq_eq_sum e Y
  have hD0 := qinner_self_nonneg (fun a b c d => responseArray e Y a b c d - referenceArray a b c d)
  have hm := minner_self_nonneg
    (fun i j => mMat (Y.coefficient e) i j - halfDim (Module.finrank ℝ V) * dlt i j)
  have hv := vinner_self_nonneg (trVec (Y.coefficient e))
  have hc := coefficient_symm e Y
  constructor
  · intro h0
    rw [h0, norm_zero] at hsum
    have hDz : qinner (fun a b c d => responseArray e Y a b c d - referenceArray a b c d)
        (fun a b c d => responseArray e Y a b c d - referenceArray a b c d) = 0 := by nlinarith
    have hvz : vinner (trVec (Y.coefficient e)) (trVec (Y.coefficient e)) = 0 := by nlinarith
    refine ⟨PencilFlow.Proofs.traceFree_of_traceVec_eq_zero e Y ((vinner_self_eq_zero _).mp hvz),
      fun x => ?_⟩
    have := form4_response_sub_reference e Y x
    rw [(qinner_self_eq_zero _).mp hDz] at this
    simp only [form4, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at this
    linarith
  · rintro ⟨hT, hsq⟩
    -- The trace vector vanishes.
    have htr : trVec (Y.coefficient e) = 0 := by
      have hw : Y.trVector = 0 := by
        have : (LinearMap.trace ℝ V).comp Y.L = 0 := LinearMap.ext hT
        simp only [trVector, this, map_zero]
      funext i
      have := traceVec_apply e Y i
      rw [hw, inner_zero_right] at this
      exact this
    -- `F = R`: the quartic `F − R` vanishes on every vector, and is symmetric.
    have hDsym : QSymm (fun a b c d => responseArray e Y a b c d - referenceArray a b c d) := by
      have hS := sq4_symm hc
      have hP := piT_symm (ι := ι)
      refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;>
        simp only [responseArray, referenceArray]
      · rw [hS.s12, hP.s12]
      · rw [hS.s23, hP.s23]
      · rw [hS.s34, hP.s34]
    have hDz := eq_zero_of_form4 hDsym fun φ => by
      obtain ⟨y, rfl⟩ := exists_coords_eq e φ
      rw [form4_response_sub_reference, hsq, sub_self]
    have hDpt : ∀ a b c d, responseArray e Y a b c d - referenceArray a b c d = 0 :=
      fun a b c d => congrFun (congrFun (congrFun (congrFun hDz a) b) c) d
    have hSP : ∀ a b c d, sq4 (Y.coefficient e) a b c d = piT a b c d := fun a b c d => by
      have := hDpt a b c d
      simp only [responseArray, referenceArray] at this
      linarith
    -- `M = lI`, by contracting `S = Π`.
    have hM : ∀ i j, mMat (Y.coefficient e) i j - halfDim (Module.finrank ℝ V) * dlt i j = 0 := by
      intro i j
      have h1 := contr_sq4 hc i j
      have h2 := contr_piT (ι := ι) i j
      have h3 : contr (sq4 (Y.coefficient e)) i j = contr piT i j := by
        simp only [contr, hSP]
      simp only [htr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h1
      rw [halfDim, ← dim_eq_finrank e]
      linarith
    have hE : ‖residual e Y‖ ^ 2 = 0 := by
      rw [hsum, htr]
      simp only [hDpt, hM, minner, qinner, vinner, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      norm_num
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hE)

/-- In dimension `n ≥ 3`, `E(Y) = 0` exactly on the Cartan orbit (paper, Lemma 6.3). -/
theorem residual_eq_zero_iff_mem_orbit (hn : 3 ≤ Module.finrank ℝ V) (Y : SymmetricCubic V) :
    residual e Y = 0 ↔ Y ∈ orbit V := by
  rw [residual_eq_zero_iff]
  exact ⟨fun h => mem_orbit_of_traceFree_eikonal hn h.1 h.2,
    traceFree_and_eikonal_of_mem_orbit⟩

/-- **Equality case of the floor** (paper, Lemma 6.3). For `n ≥ 3`, `A(κ) = A*` exactly when
`κ ∈ k • 𝒪`, `k = √(2/(n+10))`. -/
theorem aFunction_eq_floorA_iff (hn : 3 ≤ Module.finrank ℝ V) (κ : SymmetricCubic V) :
    aFunction κ = floorA (Module.finrank ℝ V) ↔
      κ ∈ Real.sqrt (kSq (Module.finrank ℝ V)) • orbit V := by
  set k := Real.sqrt (kSq (Module.finrank ℝ V))
  have hk : 0 < k := Real.sqrt_pos.mpr (kSq_pos _)
  let e := stdOrthonormalBasis ℝ V
  have hY : k • (k⁻¹ • κ) = κ := by rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have h := norm_residual_sq_eq_aFunction e (k⁻¹ • κ)
  rw [show Real.sqrt (kSq (Module.finrank ℝ V)) = k from rfl, hY] at h
  have hpos : 0 < 4 / (3 * k ^ 4) := by positivity
  rw [Set.mem_smul_set]
  constructor
  · intro hA
    rw [hA, sub_self, mul_zero] at h
    have h0 : residual e (k⁻¹ • κ) = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    exact ⟨k⁻¹ • κ, (residual_eq_zero_iff_mem_orbit e hn _).mp h0, hY⟩
  · rintro ⟨C, hC, rfl⟩
    have hC' : k⁻¹ • k • C = C := by rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    rw [hC', (residual_eq_zero_iff_mem_orbit e hn C).mpr hC, norm_zero, zero_pow two_ne_zero] at h
    have := (mul_eq_zero.mp h.symm).resolve_left hpos.ne'
    linarith

end

end CubicRigidity
