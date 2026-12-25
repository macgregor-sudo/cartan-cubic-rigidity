module

public import CubicRigidity.Rigidity.Split
public import CubicRigidity.Rigidity.Blocks
public import CubicRigidity.Rigidity.Pencil
public import CubicRigidity.Rigidity.SharpPencil
public import CubicRigidity.Rigidity.Product

/-!
# The splitting chain at a maximizer

The estimates of §§5.1–5.3 and the formalization appendix (Lemma 5.1 and Lemma 5.2, (5.3), Lemma 5.4, the sharp
pencil bounds of the formal proof, Lemma 5.5) combine into `SpineRule`: under the standing
hypotheses (`n ≥ 4`, `‖T‖² = N`, `δ(T) ≤ δ ≤ 1/14`) a unit maximizer of `f_T` exists, and at
every unit maximizer one frame `e⊥ = U ⊕ V` carries all five specifications.

## Main results

* `spineRule : SpineRule`;
* `allowed_of_deviation_le`: in dimension `n ≥ 4`, a nonzero cubic with `δ(T) ≤ 1/14` forces
  `n ∈ {5, 8, 14, 26}` (the dimension clause of Lemma 5.5, after rescaling to `‖T‖² = N`).

## References

* Tkachev (2010), Proposition 2.1 and §3: the exact splitting perturbed in Lemma 5.1.
* Bott and Milnor (1958), Corollary 1, and Adams (1962), Theorem 1.1, cited by the paper for
  `m ∈ {1, 2, 4, 8}`, either of which suffices; here replaced by the
  elementary dimension step of `CubicRigidity.Rigidity.PencilDim`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-- **The splitting chain** (Lemmas 5.1–5.5 and the formalization appendix). Under the standing
hypotheses a unit maximizer exists, and at every unit maximizer the frame produced by Lemma 5.1
carries the block, pencil, sharp pencil and product specifications. -/
theorem spineRule : SpineRule := by
  intro E _ _ _ T δ hS
  obtain ⟨hex, hall⟩ := splitRule E T δ hS
  refine ⟨hex, fun e he => ?_⟩
  -- one frame from Lemma 5.1; every later statement applies to that same frame
  obtain ⟨F, hsplit⟩ := hall e he
  have hblocks := blocksRule E T δ e F hS he hsplit
  have hpencil := pencilRule E T δ e F hS he hsplit hblocks
  have hsharp := sharpPencilRule E T δ e F hS he hsplit hblocks hpencil
  exact ⟨F, hsplit, hblocks, hpencil, hsharp,
    productRule E T δ e F hS he hsplit hblocks hpencil hsharp⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Rescaling a nonzero cubic to squared Frobenius norm `N`: `c = √N/‖T‖` is nonzero and
`‖c • T‖² = N`. -/
theorem exists_smul_norm_sq_eq_N {T : SymmetricCubic E} (hT : T ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ‖c • T‖ ^ 2 = N (finrank ℝ E) := by
  have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hN : 0 < N (finrank ℝ E) := N_pos (finrank_pos_of_ne_zero hT)
  refine ⟨Real.sqrt (N (finrank ℝ E)) / ‖T‖, div_ne_zero (Real.sqrt_pos.mpr hN).ne' hpos.ne', ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hpos.le),
    div_mul_cancel₀ _ hpos.ne', Real.sq_sqrt hN.le]

/-- **Dimension clause of Lemma 5.5, scale-free form.** In dimension `n ≥ 4`, a nonzero cubic
with `δ(T) ≤ 1/14` forces `n ∈ {5, 8, 14, 26}`: rescale to `‖T‖² = N` (the deviation is
invariant under scaling), apply the splitting chain at a unit maximizer and read off the
dimension from `ProductSpec`. -/
theorem allowed_of_deviation_le (hn : 4 ≤ finrank ℝ E) {T : SymmetricCubic E} (hT : T ≠ 0)
    (hdev : deviation T ≤ 1 / 14) : allowed (finrank ℝ E) := by
  obtain ⟨c, hc, hnorm⟩ := exists_smul_norm_sq_eq_N hT
  have hS : Standing (c • T) (1 / 14) :=
    ⟨hn, hnorm, by rw [deviation_smul hc]; exact hdev, le_rfl⟩
  obtain ⟨⟨e, he⟩, hall⟩ := spineRule E (c • T) (1 / 14) hS
  obtain ⟨F, -, -, -, -, m, -, -, -, -, -, hallowed, -⟩ := hall e he
  exact hallowed

/-- **Contrapositive form.** In a dimension `n ≥ 4` outside `{5, 8, 14, 26}`, every nonzero
cubic has `δ(T) > 1/14` (the strict part of Theorem 5.6 for `n ≥ 4`). -/
theorem one_div_fourteen_lt_deviation (hn : 4 ≤ finrank ℝ E) (hna : ¬ allowed (finrank ℝ E))
    {T : SymmetricCubic E} (hT : T ≠ 0) : 1 / 14 < deviation T :=
  lt_of_not_ge fun h => hna (allowed_of_deviation_le hn hT h)

end

end CubicRigidity
