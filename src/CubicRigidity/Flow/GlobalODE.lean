module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Forward solutions of autonomous ordinary differential equations

This file is the abstract ordinary-differential-equation layer used by the flow section: an
autonomous equation `u' = F u` on a real inner product space `E`, solved forward in time on the
closed half-line `[0, ∞)`.

A forward solution from `x₀` (`Solves F x₀ u`) is a map `u : ℝ → E` with `u 0 = x₀` whose
derivative within `[0, ∞)` at every `s ≥ 0` is `F (u s)`. Values at negative times are
unconstrained. Because the derivative is taken within the fixed set `[0, ∞)`, a solution is
differentiable from both sides at every positive time.

## Main results

* `CubicRigidity.ODE.Solves.eqOn`: uniqueness for a locally Lipschitz field (in particular a
  `C¹` field), and `Solves.eqOn_of_eq` for agreement at a later common time (backward
  uniqueness).
* `CubicRigidity.ODE.Solves.norm_le_of_trap`: if the field points inward outside a ball,
  `⟪F x, x⟫ ≤ 0` for `R ≤ ‖x‖`, every solution satisfies `‖u s‖ ≤ max ‖x₀‖ R`.
* `CubicRigidity.ODE.exists_solves_of_trap`: global forward existence for a `C¹` field on a
  finite-dimensional space under the same condition.
* `CubicRigidity.ODE.Solves.ne_zero`: a solution from a nonzero point of a field vanishing at
  zero never reaches zero.
* `CubicRigidity.ODE.Solves.mem_submodule`: invariant subspaces of the field are invariant
  under the flow; `Solves.eqOn_comp_linearIsometry` and
  `exists_solves_eqOn_comp_linearIsometry` transport solutions along an isometric embedding
  that intertwines two fields.
* `CubicRigidity.ODE.le_mul_exp_of_hasDerivWithinAt_le` and
  `CubicRigidity.ODE.antitoneOn_Ici_of_hasDerivWithinAt_nonpos`: scalar comparison.

## References

* Picard–Lindelöf and Grönwall: Mathlib `Mathlib.Analysis.ODE.PicardLindelof`,
  `Mathlib.Analysis.ODE.Gronwall`, `Mathlib.Analysis.ODE.ExistUnique`.
* The truncation argument (solve a globally Lipschitz cut-off field, glue the solutions on
  `[0, n]` by uniqueness, then use the a priori bound to stay where the cut-off is one) is the
  standard continuation argument for ordinary differential equations.

## Source credit

Earlier AI-generated work of the author: [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes),
Apache-2.0, commit `1757cc7c89275ab7add4f8bbde4ca7171422bbc4`.
`exists_solves_of_lipschitzWith` extends `ThirteenPlanes.exists_forward_of_lipschitz`
(`src/ThirteenPlanes/Basins/Existence.lean`, lines 68–108), from `ℝ × ℝ` to a complete real inner
product space. The gluing block is reproduced verbatim. This version uses `Solves` and proves
right differentiability within the construction.

Thanks to the author and contributors of that formalization.
“If I have seen further it is by standing on the sholders of Giants.” — Isaac Newton, letter to
Robert Hooke, 1676.
-/

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

@[expose] public section

namespace CubicRigidity.ODE

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Solves F x₀ u`: the map `u` is a forward solution of `u' = F u` from `x₀`, i.e. `u 0 = x₀`
and `u` has derivative `F (u s)` within `[0, ∞)` at every time `s ≥ 0`. Values of `u` at negative
times are unconstrained. -/
def Solves (F : E → E) (x₀ : E) (u : ℝ → E) : Prop :=
  u 0 = x₀ ∧ ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u s)) (Ici 0) s

namespace Solves

variable {F : E → E} {x₀ : E} {u v : ℝ → E}

/-- The initial value of a forward solution. -/
theorem apply_zero (hu : Solves F x₀ u) : u 0 = x₀ := hu.1

/-- The derivative law of a forward solution, within `[0, ∞)`. -/
theorem hasDerivWithinAt (hu : Solves F x₀ u) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt u (F (u s)) (Ici 0) s := hu.2 s hs

/-- The right derivative of a forward solution at every time `s ≥ 0`. -/
theorem hasDerivWithinAt_Ici_self (hu : Solves F x₀ u) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt u (F (u s)) (Ici s) s :=
  (hu.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)

/-- At a positive time a forward solution has a two-sided derivative. -/
theorem hasDerivAt (hu : Solves F x₀ u) {s : ℝ} (hs : 0 < s) : HasDerivAt u (F (u s)) s :=
  (hu.hasDerivWithinAt hs.le).hasDerivAt (Ici_mem_nhds hs)

/-- A forward solution is continuous on `[0, ∞)`. -/
theorem continuousOn (hu : Solves F x₀ u) : ContinuousOn u (Ici 0) :=
  fun _ hs ↦ (hu.hasDerivWithinAt hs).continuousWithinAt

/-- The squared norm along a forward solution has derivative `2⟪F (u s), u s⟫` within `[0, ∞)`. -/
theorem hasDerivWithinAt_norm_sq (hu : Solves F x₀ u) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t ↦ ‖u t‖ ^ 2) (2 * ⟪F (u s), u s⟫) (Ici 0) s := by
  have h := (hu.hasDerivWithinAt hs).norm_sq
  rwa [real_inner_comm] at h

end Solves

/-! ### Uniqueness -/

/-- Uniqueness on a compact time interval `[a, b] ⊆ [0, ∞)` for a locally Lipschitz field:
two forward solutions that agree at time `a` agree on `[a, b]`. -/
theorem Solves.eqOn_Icc {F : E → E} (hF : LocallyLipschitz F) {x₀ y₀ : E} {u v : ℝ → E}
    (hu : Solves F x₀ u) (hv : Solves F y₀ v) {a b : ℝ} (ha : 0 ≤ a) (hab : u a = v a) :
    EqOn u v (Icc a b) := by
  have hsub : Icc a b ⊆ Ici 0 := fun r hr ↦ le_trans ha hr.1
  -- the field is Lipschitz on the compact set swept out by both solutions on `[a, b]`
  set S : Set E := u '' Icc a b ∪ v '' Icc a b with hS
  have hSc : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn (hu.continuousOn.mono hsub)).union
      (isCompact_Icc.image_of_continuousOn (hv.continuousOn.mono hsub))
  obtain ⟨K, hK⟩ := (hF.locallyLipschitzOn (s := S)).exists_lipschitzOnWith_of_compact hSc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ S) (K := K)
    (fun _ _ ↦ hK) (hu.continuousOn.mono hsub)
    (fun t ht ↦ hu.hasDerivWithinAt_Ici_self (le_trans ha ht.1))
    (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) (hv.continuousOn.mono hsub)
    (fun t ht ↦ hv.hasDerivWithinAt_Ici_self (le_trans ha ht.1))
    (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) hab

/-- **Uniqueness.** For a locally Lipschitz field (for instance a `C¹` field, see
`Solves.eqOn_of_contDiff`), two forward solutions from the same point agree on `[0, ∞)`. -/
theorem Solves.eqOn {F : E → E} (hF : LocallyLipschitz F) {x₀ : E} {u v : ℝ → E}
    (hu : Solves F x₀ u) (hv : Solves F x₀ v) : EqOn u v (Ici 0) := fun _ hs ↦
  Solves.eqOn_Icc hF hu hv le_rfl (hu.1.trans hv.1.symm) ⟨hs, le_rfl⟩

/-- **Uniqueness** for a `C¹` field: two forward solutions from the same point agree on
`[0, ∞)`. -/
theorem Solves.eqOn_of_contDiff {F : E → E} (hF : ContDiff ℝ 1 F) {x₀ : E} {u v : ℝ → E}
    (hu : Solves F x₀ u) (hv : Solves F x₀ v) : EqOn u v (Ici 0) :=
  hu.eqOn hF.locallyLipschitz hv

/-- **Backward uniqueness.** For a locally Lipschitz field, two forward solutions (from any
initial points) that agree at some time `t ≥ 0` agree on all of `[0, ∞)`. -/
theorem Solves.eqOn_of_eq {F : E → E} (hF : LocallyLipschitz F) {x₀ y₀ : E} {u v : ℝ → E}
    (hu : Solves F x₀ u) (hv : Solves F y₀ v) {t : ℝ} (ht : 0 ≤ t) (huv : u t = v t) :
    EqOn u v (Ici 0) := by
  -- backward agreement on `[0, t]`, from the two-sided derivatives at positive times
  have hback : EqOn u v (Icc 0 t) := by
    set S : Set E := u '' Icc 0 t ∪ v '' Icc 0 t with hS
    have hsub : Icc 0 t ⊆ Ici 0 := fun r hr ↦ hr.1
    have hSc : IsCompact S :=
      (isCompact_Icc.image_of_continuousOn (hu.continuousOn.mono hsub)).union
        (isCompact_Icc.image_of_continuousOn (hv.continuousOn.mono hsub))
    obtain ⟨K, hK⟩ := (hF.locallyLipschitzOn (s := S)).exists_lipschitzOnWith_of_compact hSc
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ F) (s := fun _ ↦ S) (K := K)
      (fun _ _ ↦ hK) (hu.continuousOn.mono hsub)
      (fun r hr ↦ (hu.hasDerivAt hr.1).hasDerivWithinAt)
      (fun r hr ↦ Or.inl ⟨r, Ioc_subset_Icc_self hr, rfl⟩) (hv.continuousOn.mono hsub)
      (fun r hr ↦ (hv.hasDerivAt hr.1).hasDerivWithinAt)
      (fun r hr ↦ Or.inr ⟨r, Ioc_subset_Icc_self hr, rfl⟩) huv
  intro s hs
  rcases le_total s t with hst | hts
  · exact hback ⟨hs, hst⟩
  · exact Solves.eqOn_Icc hF hu hv ht huv ⟨hts, le_rfl⟩

/-! ### Fields pointing inward outside a ball, and global existence -/

/-- **A priori bound.** If `⟪F x, x⟫ ≤ 0` whenever `R ≤ ‖x‖`, every forward solution from `x₀`
satisfies `‖u s‖ ≤ max ‖x₀‖ R` for all `s ≥ 0`. No regularity of `F` is needed. -/
theorem Solves.norm_le_of_trap {F : E → E} {R : ℝ} (hR : 0 ≤ R)
    (htrap : ∀ x : E, R ≤ ‖x‖ → ⟪F x, x⟫ ≤ 0) {x₀ : E} {u : ℝ → E} (hu : Solves F x₀ u)
    {s : ℝ} (hs : 0 ≤ s) : ‖u s‖ ≤ max ‖x₀‖ R := by
  set M := max ‖x₀‖ R with hM
  have hM0 : 0 ≤ M := le_trans hR (le_max_right _ _)
  -- compare `‖u‖²` with the barriers `M² + ε (1 + t)`, `ε > 0`, on `[0, s]`
  have hδ : ∀ ε > 0, ‖u s‖ ^ 2 ≤ M ^ 2 + ε * (1 + s) := by
    intro ε hε
    exact image_le_of_deriv_right_lt_deriv_boundary (f := fun t ↦ ‖u t‖ ^ 2)
      (f' := fun t ↦ 2 * ⟪F (u t), u t⟫) (B := fun t ↦ M ^ 2 + ε * (1 + t)) (B' := fun _ ↦ ε)
      (a := 0) (b := s)
      ((hu.continuousOn.mono Icc_subset_Ici_self).norm.pow 2)
      (fun t ht ↦ (hu.hasDerivWithinAt_norm_sq ht.1).mono (Ici_subset_Ici.mpr ht.1))
      (by
        simp only [hu.1]
        have := pow_le_pow_left₀ (norm_nonneg x₀) (le_max_left ‖x₀‖ R) 2
        nlinarith)
      (fun t ↦ by
        simpa using ((hasDerivAt_id t).const_add 1).const_mul ε |>.const_add (M ^ 2))
      (fun t ht hft ↦ by
        have hRt : R ≤ ‖u t‖ := by
          have h1 : R ^ 2 ≤ ‖u t‖ ^ 2 := by
            have := pow_le_pow_left₀ hR (le_max_right ‖x₀‖ R) 2
            have : 0 ≤ ε * (1 + t) := mul_nonneg hε.le (by linarith [ht.1])
            linarith
          exact (pow_le_pow_iff_left₀ hR (norm_nonneg _) two_ne_zero).mp h1
        have := htrap _ hRt
        linarith)
      ⟨hs, le_rfl⟩
  have key : ‖u s‖ ^ 2 ≤ M ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 : 0 < 1 + s := by linarith
    have := hδ (ε / (1 + s)) (div_pos hε h1)
    rwa [div_mul_cancel₀ _ h1.ne'] at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM0 two_ne_zero).mp key

/-- A globally Lipschitz bounded autonomous field on a complete space has a forward solution on
`[0, ∞)` from every point: Picard–Lindelöf on each `[0, n]`, glued by uniqueness. -/
theorem exists_solves_of_lipschitzWith [CompleteSpace E] {g : E → E} {K : ℝ≥0} {L : ℝ}
    (hg : LipschitzWith K g) (hL : ∀ x, ‖g x‖ ≤ L) (x₀ : E) : ∃ u : ℝ → E, Solves g x₀ u := by
  set L' : ℝ≥0 := Real.toNNReal L
  have hPL : ∀ n : ℕ, IsPicardLindelof (fun _ ↦ g)
      (⟨0, ⟨le_rfl, Nat.cast_nonneg n⟩⟩ : Icc (0 : ℝ) n) x₀ (L' * n) 0 L' K := fun n ↦
    IsPicardLindelof.of_time_independent
      (fun x _ ↦ le_trans (hL x) (Real.le_coe_toNNReal L)) hg.lipschitzOnWith (by simp)
  choose α hα0 hα using fun n : ℕ ↦
    IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ (hPL n)
  have hcont : ∀ n : ℕ, ContinuousOn (α n) (Icc 0 n) := fun n t ht ↦
    (hα n t ht).continuousWithinAt
  -- a derivative within `[0, n]` at an interior-from-the-right point is a right derivative
  have hright : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → t < n →
      HasDerivWithinAt (α n) (g (α n t)) (Ici t) t := fun n t ht htn ↦
    (hα n t ⟨ht, htn.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iic_mem_nhds htn))
        fun _ hr ↦ ⟨le_trans ht hr.1, hr.2⟩)
  have hcons : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Icc 0 n) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    apply ODE_solution_unique (v := fun _ ↦ g) (K := K) (fun _ ↦ hg) (hcont n)
      (fun t ht ↦ hright n t ht.1 ht.2)
      ((hcont m).mono (Icc_subset_Icc_right hnm'))
      (fun t ht ↦ hright m t ht.1 (lt_of_lt_of_le ht.2 hnm'))
    exact (hα0 n).trans (hα0 m).symm
  set y : ℝ → E := fun t ↦ α (⌈t⌉₊ + 1) t
  have hy : ∀ (m : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) m → y t = α m t := by
    intro m t ht
    have hk : t ∈ Icc (0 : ℝ) ((⌈t⌉₊ + 1 : ℕ) : ℝ) := ⟨ht.1, by
      push_cast; linarith [Nat.le_ceil t]⟩
    rcases le_total (⌈t⌉₊ + 1) m with h | h
    · exact hcons _ _ h hk
    · exact (hcons _ _ h ht).symm
  refine ⟨y, ?_, fun t ht ↦ ?_⟩
  · rw [hy 1 0 ⟨le_rfl, by norm_num⟩]
    exact hα0 1
  · set m := ⌈t⌉₊ + 1
    have htm : t < m := by simp only [m]; push_cast; linarith [Nat.le_ceil t]
    have hmem : Icc (0 : ℝ) m ∈ 𝓝[Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds htm)) fun _ hr ↦ ⟨hr.1, hr.2⟩
    have h1 := (hα m t ⟨ht, htm.le⟩).mono_of_mem_nhdsWithin hmem
    rw [← hy m t ⟨ht, htm.le⟩] at h1
    exact h1.congr_of_eventuallyEq (mem_of_superset hmem fun r hr ↦ hy m r hr)
      (hy m t ⟨ht, htm.le⟩)

/-- **Global forward existence.** Let `F` be a `C¹` field on a finite-dimensional real inner
product space, pointing inward outside a ball: `⟪F x, x⟫ ≤ 0` whenever `R ≤ ‖x‖`. Then every point has a
forward solution on `[0, ∞)`.

Proof: multiply `F` by a smooth bump function equal to one on the ball of radius
`max ‖x₀‖ R + 1`; the product is `C¹` with compact support, hence globally Lipschitz and
bounded, and still satisfies this inequality. Its global solution obeys the a priori bound
`Solves.norm_le_of_trap`, so it stays where the bump is one and solves the original equation. -/
theorem exists_solves_of_trap [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ 1 F)
    {R : ℝ} (hR : 0 ≤ R) (htrap : ∀ x : E, R ≤ ‖x‖ → ⟪F x, x⟫ ≤ 0) (x₀ : E) :
    ∃ u : ℝ → E, Solves F x₀ u := by
  set M := max ‖x₀‖ R with hM
  have hM0 : 0 ≤ M := le_trans hR (le_max_right _ _)
  let φ : ContDiffBump (0 : E) := ⟨M + 1, M + 2, by linarith, by linarith⟩
  set g : E → E := fun x ↦ φ x • F x with hg
  have hgC : ContDiff ℝ 1 g := φ.contDiff.smul hF
  have hgS : HasCompactSupport g := φ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hgC.lipschitzWith_of_hasCompactSupport hgS one_ne_zero
  obtain ⟨L, hL⟩ := hgS.exists_bound_of_continuous hgC.continuous
  have hgtrap : ∀ x : E, R ≤ ‖x‖ → ⟪g x, x⟫ ≤ 0 := fun x hx ↦ by
    simp only [hg, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos φ.nonneg (htrap x hx)
  obtain ⟨u, hu⟩ := exists_solves_of_lipschitzWith hK hL x₀
  -- the truncated solution stays in the ball where the bump equals one
  have hball : ∀ s, 0 ≤ s → g (u s) = F (u s) := fun s hs ↦ by
    have hb := hu.norm_le_of_trap hR hgtrap hs
    have h1 : φ (u s) = 1 :=
      φ.one_of_mem_closedBall (by
        rw [mem_closedBall, dist_zero_right]
        change ‖u s‖ ≤ M + 1
        linarith)
    simp [hg, h1]
  exact ⟨u, hu.1, fun s hs ↦ by rw [← hball s hs]; exact hu.2 s hs⟩

/-! ### Nonvanishing -/

/-- **Nonvanishing.** If the locally Lipschitz field vanishes at the origin, a forward solution
from a nonzero point never reaches the origin: otherwise backward uniqueness against the zero
solution would force `x₀ = 0`. -/
theorem Solves.ne_zero {F : E → E} (hF : LocallyLipschitz F) (h0 : F 0 = 0) {x₀ : E}
    (hx₀ : x₀ ≠ 0) {u : ℝ → E} (hu : Solves F x₀ u) {s : ℝ} (hs : 0 ≤ s) : u s ≠ 0 := by
  intro hus
  have hz : Solves F 0 (fun _ ↦ (0 : E)) :=
    ⟨rfl, fun _ _ ↦ by rw [h0]; exact hasDerivWithinAt_const _ _ _⟩
  have := hu.eqOn_of_eq hF hz hs hus (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  exact hx₀ (hu.1.symm.trans this)

/-! ### Invariant subspaces and transport along isometric embeddings -/

/-- **Invariant subspace.** If a locally Lipschitz field maps a subspace `W` (with orthogonal
projection, e.g. any subspace of a finite-dimensional space) into itself, every forward solution
starting in `W` stays in `W`.

Proof: the component `f = u - P_W u` orthogonal to `W` has derivative `P_{W⊥} F(u)`, and since
`F (P_W u) ∈ W` this equals `P_{W⊥}(F u - F (P_W u))`, of norm at most `K ‖f‖` (Lipschitz
constant on a compact set); Grönwall gives `f = 0`. -/
theorem Solves.mem_submodule {F : E → E} (hF : LocallyLipschitz F) (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (hW : ∀ x ∈ W, F x ∈ W) {x₀ : E} (hx₀ : x₀ ∈ W) {u : ℝ → E}
    (hu : Solves F x₀ u) {s : ℝ} (hs : 0 ≤ s) : u s ∈ W := by
  set P := W.starProjection
  set Q := Wᗮ.starProjection
  have hsub : Icc 0 s ⊆ Ici 0 := fun r hr ↦ hr.1
  have huc : ContinuousOn u (Icc 0 s) := hu.continuousOn.mono hsub
  set S : Set E := u '' Icc 0 s ∪ (fun t ↦ P (u t)) '' Icc 0 s with hS
  have hSc : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn huc).union
      (isCompact_Icc.image_of_continuousOn (P.continuous.comp_continuousOn huc))
  obtain ⟨K, hK⟩ := (hF.locallyLipschitzOn (s := S)).exists_lipschitzOnWith_of_compact hSc
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun t ↦ Q (u t))
    (f' := fun t ↦ Q (F (u t))) (K := K) (Q.continuous.comp_continuousOn huc)
    (fun t ht ↦ Q.hasFDerivAt.comp_hasDerivWithinAt t
      (hu.hasDerivWithinAt_Ici_self ht.1))
    (by simp [hu.1, Q, W.starProjection_eq_self_iff.mpr hx₀])
    (fun t ht ↦ by
      have hPu : F (P (u t)) ∈ W := hW _ (W.starProjection_apply_mem _)
      have hQ0 : Q (F (P (u t))) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).mpr
          (fun w hw ↦ (Submodule.mem_orthogonal' _ _).mp hw _ hPu)
      have ht' : t ∈ Icc 0 s := Ico_subset_Icc_self ht
      calc ‖Q (F (u t))‖ = ‖Q (F (u t) - F (P (u t)))‖ := by rw [map_sub, hQ0, sub_zero]
        _ ≤ ‖F (u t) - F (P (u t))‖ := Wᗮ.norm_starProjection_apply_le _
        _ ≤ K * ‖u t - P (u t)‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact hK.dist_le_mul _ (Or.inl ⟨t, ht', rfl⟩) _ (Or.inr ⟨t, ht', rfl⟩)
        _ = K * ‖Q (u t)‖ := by simp [Q, P])
    s ⟨hs, le_rfl⟩
  have hQ : Q (u s) = 0 := hzero
  rw [← W.starProjection_eq_self_iff]
  simp only [Q, Submodule.starProjection_orthogonal_val, sub_eq_zero] at hQ
  exact hQ.symm

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-- The image of a forward solution under a linear isometry that intertwines the fields
(`F (ι y) = ι (G y)`) is a forward solution. -/
theorem Solves.map_linearIsometry {F : E → E} {G : E' → E'} (ι : E' →ₗᵢ[ℝ] E)
    (hFG : ∀ y, F (ι y) = ι (G y)) {y₀ : E'} {w : ℝ → E'} (hw : Solves G y₀ w) :
    Solves F (ι y₀) (fun s ↦ ι (w s)) := by
  refine ⟨by simp [hw.1], fun s hs ↦ ?_⟩
  rw [hFG]
  exact ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (hw.hasDerivWithinAt hs)

/-- **Transport.** Let `ι : E' → E` be a linear isometry intertwining the fields,
`F (ι y) = ι (G y)`, with `F` locally Lipschitz. Every forward `F`-solution from `ι y₀` equals
`ι ∘ w` on `[0, ∞)` for any forward `G`-solution `w` from `y₀`. -/
theorem Solves.eqOn_comp_linearIsometry {F : E → E} {G : E' → E'} (hF : LocallyLipschitz F)
    (ι : E' →ₗᵢ[ℝ] E) (hFG : ∀ y, F (ι y) = ι (G y)) {y₀ : E'} {u : ℝ → E} {w : ℝ → E'}
    (hu : Solves F (ι y₀) u) (hw : Solves G y₀ w) : EqOn u (fun s ↦ ι (w s)) (Ici 0) :=
  hu.eqOn hF (hw.map_linearIsometry ι hFG)

/-- The condition `⟪F x, x⟫ ≤ 0` for `R ≤ ‖x‖` passes from `F` to an intertwined field `G` along a linear isometry. -/
theorem trap_of_linearIsometry {F : E → E} {G : E' → E'} (ι : E' →ₗᵢ[ℝ] E)
    (hFG : ∀ y, F (ι y) = ι (G y)) {R : ℝ} (htrap : ∀ x : E, R ≤ ‖x‖ → ⟪F x, x⟫ ≤ 0) :
    ∀ y : E', R ≤ ‖y‖ → ⟪G y, y⟫ ≤ 0 := fun y hy ↦ by
  have h := htrap (ι y) (by rwa [ι.norm_map])
  rwa [hFG, ι.inner_map_map] at h

/-- **Transport with existence.** Let `ι : E' → E` be a linear isometry with
`F (ι y) = ι (G y)`, `F` locally Lipschitz, `G` a `C¹` field on a finite-dimensional space with
`⟪G y, y⟫ ≤ 0` for `R ≤ ‖y‖`. Then there is a forward `G`-solution `w` from `y₀`,
and every forward `F`-solution from `ι y₀` is `ι ∘ w` on `[0, ∞)`. -/
theorem exists_solves_eqOn_comp_linearIsometry [FiniteDimensional ℝ E'] {F : E → E}
    {G : E' → E'} (hF : LocallyLipschitz F) (hG : ContDiff ℝ 1 G) (ι : E' →ₗᵢ[ℝ] E)
    (hFG : ∀ y, F (ι y) = ι (G y)) {R : ℝ} (hR : 0 ≤ R)
    (htrap : ∀ y : E', R ≤ ‖y‖ → ⟪G y, y⟫ ≤ 0) (y₀ : E') :
    ∃ w : ℝ → E', Solves G y₀ w ∧
      ∀ u : ℝ → E, Solves F (ι y₀) u → EqOn u (fun s ↦ ι (w s)) (Ici 0) := by
  obtain ⟨w, hw⟩ := exists_solves_of_trap hG hR htrap y₀
  exact ⟨w, hw, fun u hu ↦ hu.eqOn_comp_linearIsometry hF ι hFG hw⟩

end Transport

/-! ### Scalar comparison -/

/-- A real function on `[0, ∞)` with derivative `φ' ≤ 0` within `[0, ∞)` is antitone there. -/
theorem antitoneOn_Ici_of_hasDerivWithinAt_nonpos {φ φ' : ℝ → ℝ}
    (hφ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ici 0) s)
    (hle : ∀ s ∈ Ici (0 : ℝ), φ' s ≤ 0) : AntitoneOn φ (Ici 0) := by
  intro a ha b hb hab
  have hc : ContinuousOn φ (Icc a b) := fun r hr ↦
    ((hφ r (le_trans ha hr.1)).continuousWithinAt).mono fun x hx ↦ le_trans ha hx.1
  exact image_le_of_deriv_right_le_deriv_boundary (f' := φ') (B := fun _ ↦ φ a) (B' := fun _ ↦ 0)
    hc (fun r hr ↦ (hφ r (le_trans ha hr.1)).mono (Ici_subset_Ici.mpr (le_trans ha hr.1)))
    le_rfl continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
    (fun r hr ↦ hle r (le_trans ha hr.1)) ⟨hab, le_rfl⟩

/-- **Exponential comparison.** If `φ` has derivative `φ'` within `[0, ∞)` and
`φ' s ≤ -c * φ s` there, then `φ s ≤ φ 0 * exp (-c * s)` for all `s ≥ 0` (Grönwall's
inequality in differential form; `c` is any real number). -/
theorem le_mul_exp_of_hasDerivWithinAt_le {φ φ' : ℝ → ℝ} {c : ℝ}
    (hφ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ici 0) s)
    (hle : ∀ s ∈ Ici (0 : ℝ), φ' s ≤ -c * φ s) {s : ℝ} (hs : 0 ≤ s) :
    φ s ≤ φ 0 * Real.exp (-c * s) := by
  -- `ψ = φ · exp (c ·)` is antitone on `[0, ∞)`
  have hψ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ φ r * Real.exp (c * r))
      (φ' t * Real.exp (c * t) + φ t * (Real.exp (c * t) * c)) (Ici 0) t := fun t ht ↦ by
    have he : HasDerivAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    exact (hφ t ht).mul he.hasDerivWithinAt
  have hanti := antitoneOn_Ici_of_hasDerivWithinAt_nonpos hψ (fun t ht ↦ by
    have h1 := hle t ht
    have h2 : 0 < Real.exp (c * t) := Real.exp_pos _
    nlinarith)
  have h := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show s ∈ Ici 0 from hs) hs
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have hexp : Real.exp (c * s) * Real.exp (-c * s) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc φ s = φ s * Real.exp (c * s) * Real.exp (-c * s) := by rw [mul_assoc, hexp, mul_one]
    _ ≤ φ 0 * Real.exp (-c * s) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

end

end CubicRigidity.ODE
