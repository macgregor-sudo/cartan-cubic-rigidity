module

public import CubicRigidity.Rigidity.Spine
public import CubicRigidity.Core.DeviationContinuity
public import CubicRigidity.Floor.Classification

/-!
# The gap theorem (Theorem 5.6) and the averaging bound

* `floorRule : FloorRule`: Proposition 3.3 in the form of `FloorRule`, restated from
  `CubicRigidity.Floor.Classification`.
* `exists_deviation_minimizer`: in positive dimension the deviation attains its minimum over
  nonzero cubics. The deviation is invariant under nonzero scaling and continuous on nonzero
  cubics, so it suffices to minimize over the unit sphere of the finite-dimensional space of
  cubics, which is compact and consists of nonzero cubics.
* `gapRule_of : TernaryRule → GapRule` (Theorem 5.6, (5.8)): in a dimension `n ≥ 3` outside
  `{5, 8, 14, 26}`, every nonzero cubic has `δ(T) ≥ 1/14`, with equality exactly for `n = 3`
  and `T` ternary, and a minimizer exists. For `n = 3` this is Proposition 3.7 (the hypothesis);
  for `n ≥ 4` the splitting chain gives the strict inequality.
* `gap_minimizer_of`: at the minimizer, `δ(T₀) > 1/14` for `n ≥ 4` and `δ(T₀) = 1/14` for
  `n = 3`.

## References

* Cartan (1939) and Tkachev (2010, Theorem 1.1): the classification behind Proposition 3.3.
* Bott and Milnor (1958), Corollary 1, and Adams (1962), Theorem 1.1, cited by the paper for the
  dimension list, either of which suffices; replaced here by the
  elementary dimension step used in `CubicRigidity.Rigidity.Product`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module Metric

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-- **Proposition 3.3** (peak form), in the form of `FloorRule`: for `n ≥ 3` and `T ≠ 0`,
`r_T ≤ max_{‖x‖=1} ‖T(x,x)‖²`, with equality exactly on the Cartan cone. -/
theorem floorRule : FloorRule := by
  intro E _ _ _ hn T hT
  exact ⟨reference_le_peak T, eq_comm.trans (peak_eq_reference_iff hn hT)⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cube of a linear form, `T(x,y,z) = ⟪e,x⟫⟪e,y⟫⟪e,z⟫`, as a symmetric cubic (its bilinear
map is `(x, y) ↦ ⟪e,x⟫⟪e,y⟫ e`). -/
def linearCube (e : E) : SymmetricCubic E :=
  ofProduct
    (LinearMap.mk₂ ℝ (fun x y => (⟪e, x⟫ * ⟪e, y⟫) • e)
      (fun x x' y => by simp only [inner_add_right, add_mul, add_smul])
      (fun c x y => by simp only [real_inner_smul_right, smul_smul, mul_assoc])
      (fun x y y' => by simp only [inner_add_right, mul_add, add_smul])
      (fun c x y => by
        simp only [real_inner_smul_right, smul_smul]
        ring_nf))
    (fun x y => by simp only [LinearMap.mk₂_apply, mul_comm])
    (fun x y z => by
      rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, real_inner_smul_left, real_inner_smul_left]
      ring)

omit [FiniteDimensional ℝ E] in
theorem linearCube_apply (e x y z : E) :
    (linearCube e).apply x y z = ⟪e, x⟫ * ⟪e, y⟫ * ⟪e, z⟫ := by
  simp only [linearCube, apply_ofProduct, LinearMap.mk₂_apply, real_inner_smul_left,
    real_inner_comm z e]

/-- In positive dimension there is a nonzero cubic (the cube of a nonzero linear form). -/
theorem exists_symmetricCubic_ne_zero (hn : 0 < finrank ℝ E) :
    ∃ T : SymmetricCubic E, T ≠ 0 := by
  obtain ⟨e, he⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hn
  refine ⟨linearCube e, fun h => ?_⟩
  have h1 := linearCube_apply e e e e
  rw [h, apply_zero] at h1
  have h2 : ⟪e, e⟫ ≠ 0 := inner_self_ne_zero.mpr he
  exact h2 (by
    have : ⟪e, e⟫ * ⟪e, e⟫ * ⟪e, e⟫ = 0 := h1.symm
    simpa [mul_self_eq_zero] using this)

/-- **Attainment in Theorem 5.6.** In positive dimension the deviation attains its minimum over
nonzero cubics: minimize the continuous deviation over the compact unit sphere of the space of
cubics, then use invariance under nonzero scaling. -/
theorem exists_deviation_minimizer (hn : 0 < finrank ℝ E) :
    ∃ T₀ : SymmetricCubic E, T₀ ≠ 0 ∧
      ∀ T : SymmetricCubic E, T ≠ 0 → deviation T₀ ≤ deviation T := by
  obtain ⟨T₁, hT₁⟩ := exists_symmetricCubic_ne_zero hn
  have hsub : sphere (0 : SymmetricCubic E) 1 ⊆ {T | T ≠ 0} := fun T hT h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hT
    exact zero_ne_one hT
  have hne : (sphere (0 : SymmetricCubic E) 1).Nonempty :=
    ⟨‖T₁‖⁻¹ • T₁, by
      rw [mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm hT₁⟩
  obtain ⟨T₀, hT₀, hmin⟩ := (isCompact_sphere (0 : SymmetricCubic E) 1).exists_isMinOn hne
    (continuousOn_deviation.mono hsub)
  refine ⟨T₀, hsub hT₀, fun T hT => ?_⟩
  -- the unit rescaling of `T` lies on the sphere and has the same deviation
  have hu : ‖T‖⁻¹ • T ∈ sphere (0 : SymmetricCubic E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm hT
  have hc : ‖T‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hT)
  calc deviation T₀ ≤ deviation (‖T‖⁻¹ • T) := hmin hu
    _ = deviation T := deviation_smul hc T

/-- **Theorem 5.6** (5.8), from Proposition 3.7. In every dimension `n ≥ 3` outside
`{5, 8, 14, 26}`, every nonzero cubic has `δ(T) ≥ 1/14`, with equality exactly when `n = 3`
and `T` is ternary, and the minimum of `δ` over nonzero cubics is attained. For `n = 3` the
bound and the equality case are Proposition 3.7; for `n ≥ 4` the splitting chain
(`allowed_of_deviation_le`) gives the strict inequality `δ(T) > 1/14`. -/
theorem gapRule_of (ht : TernaryRule) : GapRule := by
  intro E _ _ _ hn hna
  refine ⟨fun T hT => ?_, exists_deviation_minimizer (by omega)⟩
  rcases Nat.lt_or_ge (finrank ℝ E) 4 with h3 | h4
  · -- dimension three: Proposition 3.7
    have h3' : finrank ℝ E = 3 := by omega
    obtain ⟨hle, hiff⟩ := (ht E h3').1 T hT
    exact ⟨hle, hiff.trans ⟨fun h => ⟨h3', h⟩, fun h => h.2⟩⟩
  · -- dimension at least four: strict inequality from the splitting chain
    have hlt := one_div_fourteen_lt_deviation h4 hna hT
    refine ⟨hlt.le, ⟨fun h => absurd h hlt.ne', fun h => ?_⟩⟩
    omega

/-- **Endpoint of Theorem 5.6.** In a dimension `n ≥ 3` outside `{5, 8, 14, 26}`, a minimizer `T₀`
of `δ` over nonzero cubics has `δ(T₀) > 1/14` when `n ≥ 4`, and `δ(T₀) = 1/14` when `n = 3`
(attained by a ternary cubic, which exists by Proposition 3.7). -/
theorem gap_minimizer_of (ht : TernaryRule)
    (hna : ¬ allowed (finrank ℝ E)) {T₀ : SymmetricCubic E} (hT₀ : T₀ ≠ 0)
    (hmin : ∀ T : SymmetricCubic E, T ≠ 0 → deviation T₀ ≤ deviation T) :
    (4 ≤ finrank ℝ E → 1 / 14 < deviation T₀) ∧
      (finrank ℝ E = 3 → deviation T₀ = 1 / 14) := by
  refine ⟨fun h4 => one_div_fourteen_lt_deviation h4 hna hT₀, fun h3 => ?_⟩
  obtain ⟨hall, Tt, hTt, htern⟩ := ht E h3
  have hTt' : deviation Tt = 1 / 14 := ((hall Tt hTt).2).mpr htern
  exact le_antisymm (hTt' ▸ hmin Tt hTt) (hall T₀ hT₀).1

end

end CubicRigidity
