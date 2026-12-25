module

public import CubicRigidity.Bridge.Flow
public import CubicRigidity.Flow.Basin
public import CubicRigidity.Flow.Existence
public import CubicRigidity.Flow.Squares

/-!
# Theorem B in coordinates

Theorem B of the paper for a real symmetric cubic tensor `T` on `ℝⁿ`, `n ≥ 3`, in the
coordinate form of the compared statement (`Challenge.CartanRigidity.theorem_B`):

* the floor `A* ≤ A(T)` of the one-loop potential, with equality exactly on the scaled Cartan
  orbit `k𝒪`, `k = √(2/(n+10))` (Lemma 6.3);
* outside the dimensions `5, 8, 14, 26`, the potential gap `A(T) − A* > 1/(66(n+10)²)` and,
  for `T ≠ 0`, the excess gap `X(T) > 1/196` (Proposition 6.4);
* for `T ≠ 0`: `X(T) ≥ 0`, existence and uniqueness of the forward flow, which stays symmetric,
  nonzero, with `X ≥ 0` nonincreasing; and from the sublevel `X(T) ≤ 1/196`: Cartan dimension,
  convergence to a point `kC` with `C` in the orbit, `dist(shape T, 𝒪) ≤ √X(T)/2` and length of
  the shape curve at most `(2/3)√X(T)` (Theorem 6.10, Lemma 6.8).

`theorem_B_of` derives the statement from two coordinate-free hypotheses: the two clauses of
Proposition 6.4 (`hgap`) and the coarse distance bound Lemma 6.6 (`hcoarse`). From these,
`gradientRule_of_coarse` gives the local gradient inequality `GradientRule` through
`lojasiewicz_of_coarse`, and `Solves.basin_endpoint` gives the sublevel block. Each clause is
transported from the cubic `κ = toCubic n ⟨T, hT⟩` on `ℝⁿ` through the dictionaries of
`CubicRigidity.Bridge.Cubic`, `CubicRigidity.Bridge.Cartan` and `CubicRigidity.Bridge.Flow`.

The endpoint is written inside `namespace Challenge.CartanRigidity`, so that the names of the
statement file resolve to its definitions and the text is that of the compared statement; the
declaration itself is `CubicRigidity.theorem_B_of`.

## References

* Cartan (1939) and Tkachev (2010, Theorem 1.1): the classification behind the equality case.
* Łojasiewicz (1963): the gradient-inequality route to convergence of a gradient flow.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
open Metric Set Filter Topology

namespace CubicRigidity

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-- **The local gradient inequality from the coarse bound** (Lemma 6.8 with Lemma 6.6).
In dimension `n ≥ 3`, if every nonzero cubic with `X ≤ 1/196` forces a Cartan dimension
(Proposition 6.4) and every cubic on the sphere `‖T‖² = N` with `√X(T) ≤ 1/14` lies within `4√X(T)` of
the Cartan orbit (Lemma 6.6), then on that sphere and sublevel the dimension is Cartan,
`dist(T, 𝒪) ≤ √X(T)/2` and `3√X(T) ≤ ‖∇_S X(T)‖`. -/
theorem gradientRule_of_coarse {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hn : 3 ≤ Module.finrank ℝ V)
    (hallow : ∀ κ : SymmetricCubic V, κ ≠ 0 → X κ ≤ 1 / 196 → allowed (Module.finrank ℝ V))
    (hcoarse : ∀ T : SymmetricCubic V, ‖T‖ ^ 2 = N (Module.finrank ℝ V) →
      Real.sqrt (X T) ≤ 1 / 14 → infDist T (orbit V) ≤ 4 * Real.sqrt (X T)) :
    GradientRule V := by
  intro T hT hu
  -- the sphere `‖T‖² = N` does not contain `0`, since `N > 0`
  have hT0 : T ≠ 0 := by
    intro h
    have hN := N_pos (n := Module.finrank ℝ V) (by omega)
    rw [h, norm_zero] at hT
    norm_num at hT
    linarith
  -- `X(T) = (√X(T))² ≤ 1/196`
  have hX0 : 0 ≤ X T := X_nonneg hT0
  have hX : X T ≤ 1 / 196 := by
    calc X T = Real.sqrt (X T) ^ 2 := (Real.sq_sqrt hX0).symm
      _ ≤ (1 / 14) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
      _ = 1 / 196 := by norm_num
  have ha := hallow T hT0 hX
  exact ⟨ha, lojasiewicz_of_coarse ha hT hu (hcoarse T hT hu)⟩

end CubicRigidity

namespace Challenge.CartanRigidity

open ThirteenPlanes ThirteenPlanes.SymmetricCubic CubicRigidity.Bridge

/-- **Theorem B from Proposition 6.4 and Lemma 6.6.** Global lower bound, the gaps in dimensions
other than 5, 8, 14 and 26, existence and uniqueness, monotonicity and convergence of the
one-loop flow, for a real symmetric
cubic tensor on `ℝⁿ`, `n ≥ 3`. The hypotheses are coordinate-free: `hgap` is Proposition 6.4 (in
dimension `≥ 3`, `X ≤ 1/196` at a nonzero cubic forces a Cartan dimension, and outside the
Cartan dimensions `A − A* > 1/(66(n+10)²)` at every cubic), `hcoarse` is Lemma 6.6
(`dist(T, 𝒪) ≤ 4√X(T)` on the sphere `‖T‖² = N` when `√X(T) ≤ 1/14`). The text after the
hypotheses is that of the compared statement. -/
theorem _root_.CubicRigidity.theorem_B_of
    (hgap : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
      3 ≤ Module.finrank ℝ V →
      (∀ κ : SymmetricCubic V, κ ≠ 0 → CubicRigidity.X κ ≤ 1 / 196 →
          CubicRigidity.allowed (Module.finrank ℝ V)) ∧
        (¬ CubicRigidity.allowed (Module.finrank ℝ V) → ∀ κ : SymmetricCubic V,
          1 / (66 * ((Module.finrank ℝ V : ℝ) + 10) ^ 2) <
            aFunction κ - CubicRigidity.floorA (Module.finrank ℝ V)))
    (hcoarse : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V], 3 ≤ Module.finrank ℝ V →
      ∀ T : SymmetricCubic V, ‖T‖ ^ 2 = CubicRigidity.N (Module.finrank ℝ V) →
        Real.sqrt (CubicRigidity.X T) ≤ 1 / 14 →
        infDist T (CubicRigidity.orbit V) ≤ 4 * Real.sqrt (CubicRigidity.X T))
    (n : ℕ) (hn : 3 ≤ n) (T : Tensor n) (hT : Sym T) :
    floorA n ≤ A T ∧ (A T = floorA n ↔ ∃ C ∈ orbit n, T = scale n • C) ∧
    (¬ allowed n → 1 / (66 * ((n : ℝ) + 10)^2) < A T - floorA n) ∧
    (T ≠ 0 →
      0 ≤ X T ∧ (¬ allowed n → 1/196 < X T) ∧
      (∃ u, solves T u) ∧
      (∀ u v, solves T u → solves T v → EqOn u v (Ici 0)) ∧
      ∀ u, solves T u →
        (∀ s ∈ Ici (0 : ℝ), Sym (u s) ∧ u s ≠ 0 ∧ 0 ≤ X (u s)) ∧
        AntitoneOn (X ∘ u) (Ici 0) ∧
        (X T ≤ 1/196 → allowed n ∧
          (∃ C ∈ orbit n, Tendsto u atTop (𝓝 (scale n • C))) ∧
          infDist (shape T) (orbit n) ≤ Real.sqrt (X T) / 2 ∧
          eVariationOn (shape ∘ u) (Ici 0) ≤ ENNReal.ofReal (2/3 * Real.sqrt (X T)))) := by
  have hfin : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hn' : 3 ≤ Module.finrank ℝ (E n) := hfin.symm ▸ hn
  obtain ⟨hallow, hgapA⟩ := hgap (E n) hn'
  have hG : CubicRigidity.GradientRule (E n) :=
    CubicRigidity.gradientRule_of_coarse hn' hallow (hcoarse (E n) hn')
  set κ := toCubic n ⟨T, hT⟩ with hκ
  have hallow' : allowed n ↔ CubicRigidity.allowed (Module.finrank ℝ (E n)) := by
    rw [hfin]; exact allowed_iff
  refine ⟨?_, ?_, ?_, fun hT0 => ?_⟩
  · -- the floor (Lemma 6.3)
    rw [A_eq_aFunction hT, floorA_eq_floorA_finrank]
    exact CubicRigidity.floorA_le_aFunction κ
  · -- the equality case: `κ ∈ k • 𝒪`
    rw [A_eq_aFunction hT, floorA_eq_floorA_finrank,
      CubicRigidity.aFunction_eq_floorA_iff hn' κ, Set.mem_smul_set, ← scale_eq_sqrt_kSq]
    constructor
    · rintro ⟨C, hC, hCκ⟩
      refine ⟨embed n C, (embed_mem_orbit_iff C).2 hC, ?_⟩
      rw [← embed_smul, hCκ, hκ, embed_toCubic]
    · rintro ⟨C, hC, rfl⟩
      refine ⟨toCubic n ⟨C, hC.1⟩, (orbit_iff hC.1).1 hC, embed_injective ?_⟩
      rw [embed_smul, embed_toCubic, hκ, embed_toCubic]
  · -- the potential gap (Proposition 6.4)
    intro hna
    have h := hgapA (hallow'.not.mp hna) κ
    rw [hfin] at h
    rw [A_eq_aFunction hT, floorA_eq_floorA_finrank, hfin]
    exact h
  -- from here on `T ≠ 0`
  have hκ0 : κ ≠ 0 := fun h => hT0 ((eq_zero_iff hT).mpr h)
  -- every array trajectory is the coefficient array of the cubic trajectory `w = ofTensor ∘ u`
  have hw : ∀ u, solves T u → CubicRigidity.Solves κ (fun s => ofTensor n (u s)) :=
    fun u hu => solves_ofTensor hT hu
  have hX_u : ∀ u, solves T u → ∀ s, 0 ≤ s → X (u s) = CubicRigidity.X (ofTensor n (u s)) := by
    intro u hu s hs
    rw [← X_embed, embed_ofTensor_of_solves hT hu hs]
  have hshape_u : ∀ u, solves T u → EqOn (shape ∘ u)
      (fun s => embed n (CubicRigidity.shape (ofTensor n (u s)))) (Ici 0) := by
    intro u hu s hs
    simp only [Function.comp_apply]
    rw [← shape_embed, embed_ofTensor_of_solves hT hu hs]
  refine ⟨?_, fun hna => ?_, ?_, fun u v hu hv => solves_eqOn hu hv, fun u hu => ?_⟩
  · rw [X_eq hT]; exact CubicRigidity.X_nonneg hκ0
  · rw [X_eq hT]
    by_contra h
    push Not at h
    exact hna (hallow'.mpr (hallow κ hκ0 h))
  · obtain ⟨w, hw⟩ := CubicRigidity.exists_solves κ
    have := solves_embed hw
    rw [hκ, embed_toCubic] at this
    exact ⟨_, this⟩
  have hwu := hw u hu
  refine ⟨fun s hs => ⟨sym_of_solves hT hu hs, ?_, ?_⟩, ?_, fun hX => ?_⟩
  · rw [← embed_ofTensor_of_solves hT hu hs, Ne, embed_eq_zero_iff]
    exact hwu.ne_zero hκ0 hs
  · rw [hX_u u hu s hs]
    exact hwu.X_nonneg hκ0 hs
  · intro s hs t ht hst
    simp only [Function.comp_apply]
    rw [hX_u u hu s hs, hX_u u hu t ht]
    exact hwu.antitoneOn_X hκ0 hs ht hst
  -- the sublevel block (Theorem 6.10)
  rw [X_eq hT] at hX
  obtain ⟨ha, ⟨C, hC, hlim⟩, hdist, hlen⟩ := hwu.basin_endpoint hG hκ0 hX
  refine ⟨hallow'.mpr ha, ⟨embed n C, (embed_mem_orbit_iff C).2 hC, ?_⟩, ?_, ?_⟩
  · rw [scale_eq_sqrt_kSq, ← embed_smul]
    have h := (tendsto_embed_iff (n := n)).mpr hlim
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    exact embed_ofTensor_of_solves hT hu hs
  · rw [shape_eq_embed hT, infDist_embed_orbit, X_eq hT]
    exact hdist
  · rw [eVariationOn.eq_of_eqOn (hshape_u u hu), eVariationOn_embed, X_eq hT]
    exact hlen

end Challenge.CartanRigidity
