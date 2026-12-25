module

public import CubicRigidity.Flow.Squares
public import CubicRigidity.Core.Frame
public import CubicRigidity.Flow.Coarse.Placements

/-!
# The quartic part of the residual in an adapted basis

The first component of the residual `E(T)` of Lemma 6.3 is the coefficient array of
`G = F(T) − R`, the symmetric quartic form

`G(x,y,z,w) = (⟪T(x,y),T(z,w)⟫ + ⟪T(x,z),T(y,w)⟫ + ⟪T(x,w),T(y,z)⟫
              − ⟪x,y⟫⟪z,w⟫ − ⟪x,z⟫⟪y,w⟫ − ⟪x,w⟫⟪y,z⟫)/3`

(`fourDefect`). On the sphere `‖T‖² = N` the sum of its squared coefficients in any orthonormal
basis is at most `X(T)` (`sum_sq_fourDefect_le_X`).

For a unit vector `e` with a frame `e⊥ = U ⊕ V` and orthonormal bases of `U` and `V`, the family
`(e, U-basis, V-basis)` is an orthonormal basis of the space, the adapted basis (`frameBasis`). Counting placements
in it gives the inequality behind `ξ² + α² + β² + γ² ≤ u²` in the proof of Lemma 6.6
(`fourDefect_placements_le_X`).
-/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.Quartic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symmetric quartic form `G = F(T) − R` (paper, Lemma 6.3 and Lemma 6.6):
`G(x,y,z,w)` is one third of the sum over the three pairings of
`⟪T(·,·),T(·,·)⟫ − ⟪·,·⟫⟪·,·⟫`. -/
def fourDefect (T : SymmetricCubic E) (x y z w : E) : ℝ :=
  (⟪T.L x y, T.L z w⟫ + ⟪T.L x z, T.L y w⟫ + ⟪T.L x w, T.L y z⟫ -
    (⟪x, y⟫ * ⟪z, w⟫ + ⟪x, z⟫ * ⟪y, w⟫ + ⟪x, w⟫ * ⟪y, z⟫)) / 3

theorem fourDefect_swap₁₂ (T : SymmetricCubic E) (x y z w : E) :
    fourDefect T x y z w = fourDefect T y x z w := by
  unfold fourDefect
  rw [T.L_comm y x, real_inner_comm (T.L y z) (T.L x w), real_inner_comm (T.L y w) (T.L x z),
    real_inner_comm y x]
  ring

theorem fourDefect_swap₂₃ (T : SymmetricCubic E) (x y z w : E) :
    fourDefect T x y z w = fourDefect T x z y w := by
  unfold fourDefect
  rw [T.L_comm z y, real_inner_comm y z]
  ring

theorem fourDefect_swap₃₄ (T : SymmetricCubic E) (x y z w : E) :
    fourDefect T x y z w = fourDefect T x y w z := by
  unfold fourDefect
  rw [T.L_comm z w, real_inner_comm w z]
  ring

section Coordinates

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficients of `F(T) − R` in an orthonormal basis are the values of `fourDefect` on
basis vectors. -/
theorem responseArray_sub_referenceArray (b : OrthonormalBasis ι ℝ E) (T : SymmetricCubic E)
    (i j k l : ι) :
    responseArray b T i j k l - referenceArray i j k l =
      fourDefect T (b i) (b j) (b k) (b l) := by
  have hP : ∀ X Y : E, ∑ m, ⟪X, b m⟫ * ⟪Y, b m⟫ = ⟪X, Y⟫ := fun X Y => by
    rw [← b.sum_inner_mul_inner X Y]
    exact Finset.sum_congr rfl fun m _ => by rw [real_inner_comm Y]
  have hd : ∀ i j, dlt i j = ⟪b i, b j⟫ := fun i j => by
    rw [orthonormal_iff_ite.mp b.orthonormal i j]; rfl
  simp only [responseArray, referenceArray, sq4, piT, hd, coefficient, apply,
    Finset.sum_add_distrib, hP, fourDefect]
  ring

/-- On the sphere `‖T‖² = N`, the squared coefficients of `G` in any orthonormal basis sum to at
most `X(T)` (the first component of the residual, Lemma 6.3). -/
theorem sum_sq_fourDefect_le_X (b : OrthonormalBasis ι ℝ E) {T : SymmetricCubic E}
    (hT : ‖T‖ ^ 2 = N (finrank ℝ E)) :
    ∑ i, ∑ j, ∑ k, ∑ l, fourDefect T (b i) (b j) (b k) (b l) ^ 2 ≤ X T := by
  have h := norm_residual_sq_ge_qinner b T
  rw [norm_residual_sq_eq_X b hT] at h
  refine le_trans (le_of_eq ?_) h
  simp only [qinner, responseArray_sub_referenceArray, sq]

end Coordinates

/-! ### The adapted basis -/

section FrameBasis

variable {T : SymmetricCubic E} {e : E} (F : Frame T e)
  {κU κV : Type*} [Fintype κU] [Fintype κV]
  (bU : OrthonormalBasis κU ℝ F.U) (bV : OrthonormalBasis κV ℝ F.V)

/-- The family `(e, U-basis, V-basis)` indexed by `Unit ⊕ (κU ⊕ κV)`. -/
def frameVec : Unit ⊕ (κU ⊕ κV) → E :=
  Sum.elim (fun _ => e) (Sum.elim (fun a => (bU a : E)) (fun i => (bV i : E)))

theorem orthonormal_frameVec (he : ‖e‖ = 1) : Orthonormal ℝ (frameVec F bU bV) := by
  classical
  rw [orthonormal_iff_ite]
  have hU := orthonormal_iff_ite.mp bU.orthonormal
  have hV := orthonormal_iff_ite.mp bV.orthonormal
  rintro (⟨⟩ | a | i) (⟨⟩ | b | j) <;>
    simp only [frameVec, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false, Sum.inr.injEq,
      Sum.inl.injEq]
  · rw [real_inner_self_eq_norm_sq, he]; norm_num
  · exact F.inner_e_of_mem_U (bU b).2
  · exact F.inner_e_of_mem_V (bV j).2
  · rw [real_inner_comm]; exact F.inner_e_of_mem_U (bU a).2
  · rw [← Submodule.coe_inner, hU]
  · exact F.inner_of_mem_U_of_mem_V (bU a).2 (bV j).2
  · rw [real_inner_comm]; exact F.inner_e_of_mem_V (bV i).2
  · rw [real_inner_comm]; exact F.inner_of_mem_U_of_mem_V (bU b).2 (bV i).2
  · rw [← Submodule.coe_inner, hV]

variable [FiniteDimensional ℝ E]

include F bU bV in
theorem card_frameIndex (he : ‖e‖ = 1) :
    Fintype.card (Unit ⊕ (κU ⊕ κV)) = finrank ℝ E := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  rw [← F.finrank_add_finrank_add_one he0, finrank_eq_card_basis bU.toBasis,
    finrank_eq_card_basis bV.toBasis]
  simp only [Fintype.card_sum, Fintype.card_unit]
  ring

/-- The orthonormal basis `(e, U-basis, V-basis)` of the whole space. -/
def frameBasis (he : ‖e‖ = 1) : OrthonormalBasis (Unit ⊕ (κU ⊕ κV)) ℝ E :=
  OrthonormalBasis.mk (orthonormal_frameVec F bU bV he) (by
    rw [← coe_basisOfOrthonormalOfCardEqFinrank (orthonormal_frameVec F bU bV he)
      (card_frameIndex F bU bV he), Basis.span_eq])

@[simp] theorem frameBasis_apply (he : ‖e‖ = 1) (i : Unit ⊕ (κU ⊕ κV)) :
    frameBasis F bU bV he i = frameVec F bU bV i := by
  simp [frameBasis]

/-- **Placements in the adapted basis** (paper, proof of Lemma 6.6: `ξ² + α² + β² + γ² ≤ u²`).
On `‖T‖² = N`, with `u_a`, `v_i` the basis vectors of `U` and `V`:
`G(e,e,e,e)² + 6 Σ_{w,w' ∈ W} G(e,e,w,w')² + 4 Σ_{w₁,w₂,w₃ ∈ W} G(e,w₁,w₂,w₃)²
  + 6 Σ G(u_a,u_b,v_i,v_j)² ≤ X(T)`, where `W` runs over the joint basis of `e⊥`. -/
theorem fourDefect_placements_le_X (he : ‖e‖ = 1) (hT : ‖T‖ ^ 2 = N (finrank ℝ E)) :
    fourDefect T e e e e ^ 2 +
        6 * ∑ w, ∑ w', fourDefect T e e (frameVec F bU bV (.inr w))
          (frameVec F bU bV (.inr w')) ^ 2 +
        4 * ∑ w₁, ∑ w₂, ∑ w₃, fourDefect T e (frameVec F bU bV (.inr w₁))
          (frameVec F bU bV (.inr w₂)) (frameVec F bU bV (.inr w₃)) ^ 2 +
        6 * ∑ a, ∑ b, ∑ i, ∑ j, fourDefect T (bU a) (bU b) (bV i) (bV j) ^ 2 ≤ X T := by
  classical
  have hX := sum_sq_fourDefect_le_X (frameBasis F bU bV he) hT
  simp only [frameBasis_apply] at hX
  set g := fun i j k l => fourDefect T (frameVec F bU bV i) (frameVec F bU bV j)
    (frameVec F bU bV k) (frameVec F bU bV l)
  have hunit := sum_sq_ge_of_symm_unit g (fun _ _ _ _ => fourDefect_swap₁₂ _ _ _ _ _)
    (fun _ _ _ _ => fourDefect_swap₂₃ _ _ _ _ _) (fun _ _ _ _ => fourDefect_swap₃₄ _ _ _ _ _)
  have hmix := sum_sq_ge_of_symm_mixed (fun i j k l => g (.inr i) (.inr j) (.inr k) (.inr l))
    (fun _ _ _ _ => fourDefect_swap₁₂ _ _ _ _ _)
    (fun _ _ _ _ => fourDefect_swap₂₃ _ _ _ _ _) (fun _ _ _ _ => fourDefect_swap₃₄ _ _ _ _ _)
  simp only [g, frameVec, Sum.elim_inl, Sum.elim_inr] at hunit hmix hX ⊢
  linarith

end FrameBasis

end

end CubicRigidity
