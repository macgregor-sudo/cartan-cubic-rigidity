module

public import CubicRigidity.Floor.Classification
public import ThirteenPlanes.Quaternionic.ClosedFramePlanes
public import ThirteenPlanes.Quaternionic.FrameDictionary
public import ThirteenPlanes.ClosedBlocks.Transport
public import QuaternionicMUB.DimensionThree.Solution
public import QuaternionicMUB.DimensionThree.BasisEquivalence

/-!
# Five closed planes force the octonionic Cartan cubic

Paper, Corollary 5.12. If `δ(T) = 0` and five mutually orthogonal two-planes `Wᵢ`
satisfy `T(x,x) ∈ Wᵢ` for `x ∈ Wᵢ` (closed planes), then `n = 26` and `T/√r_T` lies in the Cartan orbit.

## Main results

* `CubicRigidity.neg_mem_orbit`: the Cartan orbit is closed under `C ↦ −C` (a cubic is odd).
* `CubicRigidity.inv_sqrt_reference_smul_mem_orbit`: for `n ≥ 3`, `T ≠ 0` and `δ(T) = 0`,
  `T/√r_T ∈ orbit E` (Proposition 3.3, equality case, after normalization).
* `CubicRigidity.finrank_eq_twentySix_of_five_closedPlanes` (Corollary 5.12).

## Method

Equality in Proposition 3.3 puts `T/√r_T` in the orbit. The five planes span ten dimensions, so
`n ∈ {14, 26}`. In the quaternionic model every closed two-plane is the traceless diagonal plane
of a quaternionic orthonormal basis (`QuaternionicMUB.closedPlane_has_frame`), and orthogonal
diagonal planes come from mutually unbiased bases (`QuaternionicMUB.Frame.centeredPlane_orthogonal_iff`).
Five mutually unbiased bases of `ℍ³` do not exist (`QuaternionicMUB.DimensionThree.maximum_four`).

## References

* Cartan (1939), Tkachev (2010, Theorem 1.1): the classification behind Proposition 3.3.
* Earlier AI-generated work of the author: the quaternionic mutually unbiased bases bound,
  Theorem 7 (`QuaternionicMUB.DimensionThree.maximum_four`), gives at most four such bases in `ℍ³`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.Peirce

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **Cartan orbit is closed under negation**: a cubic is odd, so `−C` is the pullback of `C`
by the isometry `x ↦ −x`. -/
theorem neg_mem_orbit {C : SymmetricCubic E} (hC : C ∈ orbit E) : -C ∈ orbit E := by
  have h : -C = C.pullback (LinearIsometryEquiv.neg ℝ (E := E)).toLinearMap := by
    ext x y z
    rw [pullback_apply]
    simp [SymmetricCubic.apply]
  rw [h]
  exact pullback_mem_orbit hC _

/-- **Normalization at zero deviation** (paper, Proposition 3.3 equality case). For `n ≥ 3`, a
nonzero cubic with `δ(T) = 0` satisfies `T/√r_T ∈ orbit E`. -/
theorem inv_sqrt_reference_smul_mem_orbit (hn : 3 ≤ finrank ℝ E) {T : SymmetricCubic E}
    (hT : T ≠ 0) (hdev : deviation T = 0) : (Real.sqrt (reference T))⁻¹ • T ∈ orbit E := by
  rcases (deviation_eq_zero_iff hn hT).mp hdev with h0 | ⟨c, C, hC, rfl⟩
  · exact absurd h0 hT
  have hc : c ≠ 0 := by
    rintro rfl
    exact hT (zero_smul _ _)
  rw [reference_smul, reference_of_mem_orbit hC, mul_one, Real.sqrt_sq_eq_abs, smul_smul]
  rcases lt_or_gt_of_ne hc with h | h
  · rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hc, neg_one_smul]
    exact neg_mem_orbit hC
  · rw [abs_of_pos h, inv_mul_cancel₀ hc, one_smul]
    exact hC

/-- **Five planes** (paper, Corollary 5.12). Let `T` be a cubic with `δ(T) = 0` and
let `W₀, …, W₄` be five mutually orthogonal two-planes with `T(x,x) ∈ Wᵢ` for every `x ∈ Wᵢ`.
Then `n = 26` and `T/√r_T` lies in the Cartan orbit. (`T ≠ 0` and `n ≥ 3` are automatic: the zero
cubic has deviation one, and the planes span ten dimensions.) -/
theorem finrank_eq_twentySix_of_five_closedPlanes {T : SymmetricCubic E}
    (hdev : deviation T = 0) (W : Fin 5 → Submodule ℝ E) (hdim : ∀ i, finrank ℝ (W i) = 2)
    (hortho : Pairwise fun i j => W i ⟂ W j)
    (hclosed : ∀ i, ∀ x ∈ W i, T.squareMap x ∈ W i) :
    finrank ℝ E = 26 ∧ (Real.sqrt (reference T))⁻¹ • T ∈ orbit E := by
  classical
  -- the five planes span ten dimensions
  have hsup : finrank ℝ (⨆ i, W i : Submodule ℝ E) = 10 := by
    have hf : OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ) :=
      OrthogonalFamily.of_pairwise hortho
    rw [Submodule.iSup_eq_range_dfinsupp_lsum,
      LinearMap.finrank_range_of_inj hf.independent.dfinsupp_lsum_injective]
    change finrank ℝ (DirectSum (Fin 5) (fun i => ↥(W i))) = _
    rw [Module.finrank_directSum]
    simp [hdim]
  have h10 : 10 ≤ finrank ℝ E := hsup ▸ Submodule.finrank_le _
  -- the zero cubic has deviation one
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨x, -, hx⟩ := exists_deviation_eq (0 : SymmetricCubic E) (by omega)
    rw [hdev] at hx
    simp [SymmetricCubic.squareMap, reference] at hx
  have hC := inv_sqrt_reference_smul_mem_orbit (by omega) hT hdev
  refine ⟨?_, hC⟩
  set C := (Real.sqrt (reference T))⁻¹ • T with hCdef
  -- each plane is closed under the bilinear product of `C`
  have hclosedC : ∀ i, IsClosedPiece C (W i) := by
    intro i x y hx hy
    have hpol : (2 : ℝ) • T.L x y =
        T.squareMap (x + y) - T.squareMap x - T.squareMap y := by
      simp only [SymmetricCubic.squareMap, map_add, LinearMap.add_apply, T.L_comm y x]
      module
    have hL : T.L x y ∈ W i := by
      have h2 : (2 : ℝ) • T.L x y ∈ W i := by
        rw [hpol]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (hclosed i _ (Submodule.add_mem _ hx hy))
          (hclosed i x hx)) (hclosed i y hy)
      have := Submodule.smul_mem (W i) (1 / 2 : ℝ) h2
      rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
    rw [hCdef, map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hL
  rcases allowed_of_mem_orbit hC with h | h | h | h
  · omega
  · omega
  · exfalso
    -- the quaternionic model: five closed planes would give five mutually unbiased bases
    rcases hC with ⟨I, -⟩ | ⟨I, -⟩ | ⟨I, hI⟩ | ⟨I, -⟩
    · have := I.toLinearEquiv.finrank_eq
      rw [finrank_realModel] at this
      omega
    · have := I.toLinearEquiv.finrank_eq
      rw [finrank_complexModel] at this
      omega
    · let S : Fin 5 → Submodule ℝ QuaternionicMUB.TracelessHilbert :=
        fun i => (W i).map I.toLinearMap
      have hSdim : ∀ i, finrank ℝ (S i) = 2 := fun i =>
        (LinearEquiv.finrank_map_eq I.toLinearEquiv (W i)).trans (hdim i)
      have hSortho : Pairwise fun i j => S i ⟂ S j := by
        intro i j hij
        rw [Submodule.isOrtho_iff_inner_eq]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        change ⟪I x, I y⟫ = 0
        rw [LinearIsometryEquiv.inner_map_map]
        exact (hortho hij).inner_eq hx hy
      have hSclosed : ∀ i, IsClosedPiece QuaternionicMUB.quaternionTraceCubic (S i) := by
        intro i x y hx hy
        have h6 := RoundCubics.isClosedPiece_map_isometry I hI (hclosedC i) hx hy
        have hs : (Real.sqrt 6)⁻¹ • quaternionCartanCubic.L x y =
            QuaternionicMUB.quaternionTraceCubic.L x y := by
          rw [quaternionCartanCubic, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
            smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
        rw [← hs]
        exact Submodule.smul_mem _ _ h6
      choose F hF using fun i =>
        QuaternionicMUB.closedPlane_has_frame (S i) (hSdim i) (hSclosed i)
      choose B hB using fun i => QuaternionicMUB.frame_has_basis (F i)
      have hUB : ∀ i j, i ≠ j → (B i).MutuallyUnbiased (B j) := by
        intro i j hij
        have hFG : (F i).MutuallyUnbiased (F j) := by
          apply ((F i).centeredPlane_orthogonal_iff (F j)).mp
          rw [← hF i, ← hF j]
          exact hSortho hij
        apply ((B i).mutuallyUnbiased_iff_toFrame (B j)).mpr
        intro a b
        simp only [QuaternionicMUB.QBasis.toFrame_point, hB i, hB j]
        exact hFG a b
      let e := QuaternionicMUB.DimensionThree.basisEquivQBasis
      let f : Fin 5 → QuaternionicMUB.DimensionThree.Basis := fun i => e.symm (B i)
      have hf_inj : Function.Injective f := by
        intro i j hij
        by_contra hne
        have hBij : B i = B j := e.symm.injective hij
        have h := hUB i j hne
        rw [hBij] at h
        exact (B j).not_mutuallyUnbiased_self h
      have hpair : (Set.range f).Pairwise QuaternionicMUB.DimensionThree.MutuallyUnbiased := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        have hij : i ≠ j := fun h => hne (by rw [h])
        apply (QuaternionicMUB.DimensionThree.basisEquivQBasis_unbiased _ _).mp
        simp only [f, e, Equiv.apply_symm_apply]
        exact hUB i j hij
      have hcard := (QuaternionicMUB.DimensionThree.maximum_four.1 _ hpair).2
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card,
        Fintype.card_fin] at hcard
      omega
    · have := I.toLinearEquiv.finrank_eq
      rw [finrank_nativeModel] at this
      omega
  · exact h

end

end CubicRigidity
