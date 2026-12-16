module

public import CubicRigidity.Flow.Hessian
public import CubicRigidity.Floor.Classification
public import ThirteenPlanes.CubicRotationChart

/-!
# The local gradient inequality

For `n ≥ 3` and `‖T‖² = N` put `u = √X(T)`. The paper's Lemma 6.8 says that `u ≤ 1/14`
implies `dist(T, 𝒪) ≤ u/2` and `‖∇_S X(T)‖ ≥ 3u`. Its proof starts from the coarse bound
`dist(T, 𝒪) ≤ 4u` of Lemma 6.6. The proof of `lojasiewicz_of_coarse` uses this bound and the restriction
`n ∈ {5, 8, 14, 26}` from Proposition 6.4.

1. the Cartan orbit is nonempty and closed (the zero set of the residual `E`), so `T` has a
   nearest point `C` on it;
2. `Y = T − C` is normal to the orbit at `C`, by differentiating the distance along the
   rotation chart of cartan-cubic-planes (`rotationChart_slice`, `rotationChart_hasFDerivAt`);
3. `E(T) = D_C Y + Q(Y)` with `‖D_C Y‖² ≥ ((n+10)/3)‖Y‖²` (Lemma 6.7) and
   `‖Q(Y)‖ ≤ √(7/6)‖Y‖²`, which with `z = ‖Y‖ ≤ 4u ≤ 2/7` gives `z ≤ u/2`;
4. with the tangent projection `w = Y − (z²/(2N))T` of `Y`, the pairing identity
   `⟪∇_S X, w⟫ = 2⟪E(T), D_T w⟫` and the backward expansions `D_T Y = E(T) + Q(Y)`,
   `D_T T = E(T) + Q(T) − E(0)` give `⟪∇_S X, w⟫ ≥ 1.9u²`, hence `‖∇_S X‖ ≥ 3u`.

Step 4 bounds `‖D_T T‖` by `u + √(7/6)N + ‖E(0)‖ ≤ u + 2.081N`. The paper instead obtains
`⟪E(T), D_T T⟫ = 2X(T)` by radial differentiation.

## Main results

* `continuous_residual`, `isClosed_orbit`.
* `sub_mem_orthogonal_rotationSpace_of_isMinOn`: the difference to a nearest orbit point is
  normal to the orbit.
* `lojasiewicz_of_coarse`: Lemma 6.8 given Lemma 6.6 and the allowed dimension.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology

namespace CubicRigidity

noncomputable section

open Filter Metric
open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)

/-! ### The orbit is closed -/

/-- The residual `E` is continuous: it is the sum of a constant, a linear map and a quadratic
term bounded by `√(7/6)‖Y‖²` around every point. -/
theorem continuous_residual : Continuous (residual e) := by
  rw [continuous_iff_continuousAt]
  intro C
  have hD : Continuous (residualDeriv e C) := LinearMap.continuous_of_finiteDimensional _
  have hQ : Tendsto (fun Y => residualQuad e Y) (𝓝 0) (𝓝 0) := by
    apply squeeze_zero_norm (fun Y => norm_residualQuad_le e Y)
    have : Continuous fun Y : SymmetricCubic V => Real.sqrt (7 / 6) * ‖Y‖ ^ 2 := by fun_prop
    simpa using this.tendsto 0
  have hsub : Tendsto (fun Y : SymmetricCubic V => Y - C) (𝓝 C) (𝓝 0) := by
    exact tendsto_sub_nhds_zero_iff.mpr tendsto_id
  have h : ∀ Y, residual e C + residualDeriv e C (Y - C) + residualQuad e (Y - C) =
      residual e Y := fun Y => by
    rw [← residual_add, add_sub_cancel]
  have hlim := (tendsto_const_nhds (x := residual e C)).add ((hD.tendsto 0).comp hsub)
    |>.add (hQ.comp hsub)
  rw [map_zero, add_zero, add_zero] at hlim
  exact hlim.congr h

/-- The Cartan orbit is closed in dimension at least three: it is the zero set of the
continuous residual (Lemma 6.3). -/
theorem isClosed_orbit (hn : 3 ≤ Module.finrank ℝ V) : IsClosed (orbit V) := by
  have h : orbit V = residual (stdOrthonormalBasis ℝ V) ⁻¹' {0} := by
    ext Y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (residual_eq_zero_iff_mem_orbit _ hn Y).symm
  rw [h]
  exact isClosed_singleton.preimage (continuous_residual _)

/-! ### The normal condition at a nearest point -/

/-- If `C` is a point of the Cartan orbit nearest to `T`, then `T − C` is normal to the orbit at
`C`: it is orthogonal to every infinitesimal rotation `C.insert A`, `A` skew. The derivative of
`‖T − γ(t)‖²` along the rotation curve `γ` of that chart vanishes at the minimum `t = 0`. -/
theorem sub_mem_orthogonal_rotationSpace_of_isMinOn {T C : SymmetricCubic V} (hC : C ∈ orbit V)
    (hmin : ∀ C' ∈ orbit V, ‖T - C‖ ≤ ‖T - C'‖) : T - C ∈ (rotationSpace C)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro p hp
  let P : rotationSpace C := ⟨p, hp⟩
  let γ : ℝ → SymmetricCubic V := fun t => rotationChart C (t • P, 0)
  have hl : HasDerivAt (fun t : ℝ => ((t • P, (0 : rotationNormal C)) :
      rotationSpace C × rotationNormal C)) (P, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const P).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : rotationNormal C))
  have hγ : HasDerivAt γ p 0 := by
    have h2 : HasDerivAt γ ((rotationChartLinearEquiv C).toContinuousLinearMap (P, 0)) 0 :=
      (rotationChart_hasFDerivAt C).comp_hasDerivAt_of_eq (0 : ℝ) hl (by rw [zero_smul]; rfl)
    have hv : (rotationChartLinearEquiv C).toContinuousLinearMap (P, 0) = p := by
      change rotationChartLinearEquiv C (P, 0) = p
      rw [rotationChartLinearEquiv_apply]
      simp [P]
    rwa [hv] at h2
  have hmem : ∀ t, γ t ∈ orbit V := fun t => by
    obtain ⟨U, hU⟩ := rotationChart_slice C (t • P)
    simp only [γ]
    rw [hU]
    exact pullback_mem_orbit hC U
  have hγ0 : γ 0 = C := by
    simp only [γ, zero_smul]
    exact rotationChart_zero C
  have hf : HasDerivAt (fun t => ‖T - γ t‖ ^ 2) (2 * ⟪T - C, -p⟫) 0 := by
    have := ((hasDerivAt_const (0 : ℝ) T).sub hγ).norm_sq
    simpa [hγ0] using this
  have hloc : IsLocalMin (fun t => ‖T - γ t‖ ^ 2) 0 :=
    Filter.Eventually.of_forall fun t => by
      simp only [hγ0]
      exact pow_le_pow_left₀ (norm_nonneg _) (hmin _ (hmem t)) 2
  have h0 := hloc.hasDerivAt_eq_zero hf
  rw [inner_neg_right] at h0
  rw [real_inner_comm]
  linarith

/-! ### Scalar steps -/

/-- The numerical chain of step 3: from `2.236 z ≤ u + 1.081 z²`, `z ≤ 4u` and `u ≤ 1/14`
follows `2z ≤ u`. -/
theorem two_mul_le_of_quadratic {u z : ℝ} (hz0 : 0 ≤ z) (hu : u ≤ 1 / 14)
    (hzc : z ≤ 4 * u) (h : 2.236 * z ≤ u + 1.081 * z ^ 2) : 2 * z ≤ u := by
  have hz27 : z ≤ 2 / 7 := by linarith
  have h1 : 1.081 * z ^ 2 ≤ 1.081 * (2 / 7) * z := by nlinarith
  have hz04 : z ≤ 0.04 := by linarith
  have h2 : 1.081 * z ^ 2 ≤ 1.081 * 0.04 * z := by nlinarith
  linarith

/-- The numerical chain of step 4: if `⟪G,w⟫ ≥ u² − 1.081uz² − 1.55uz²`, `⟪G,w⟫ ≤ ‖G‖u/2`,
`2z ≤ u` and `0 ≤ u ≤ 1/14`, then `3u ≤ ‖G‖`. -/
theorem three_mul_le_of_pairing {u z g p : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 14) (hz0 : 0 ≤ z)
    (hz2 : 2 * z ≤ u) (hg : 0 ≤ g)
    (hlow : 2 * (u ^ 2 - u * (1.081 * z ^ 2) - u * (1.55 * z ^ 2)) ≤ p)
    (hup : p ≤ g * (u / 2)) : 3 * u ≤ g := by
  have hz2' : z ^ 2 ≤ u ^ 2 / 4 := by nlinarith
  have huz : u * z ^ 2 ≤ u ^ 2 / 56 := by
    have h1 : u * z ^ 2 ≤ u * (u ^ 2 / 4) := mul_le_mul_of_nonneg_left hz2' hu0
    have h2 : u * (u ^ 2 / 4) ≤ u ^ 2 / 56 := by nlinarith
    linarith
  have hp : 1.9 * u ^ 2 ≤ p := by nlinarith
  rcases hu0.lt_or_eq with hpos | hzero
  · by_contra hlt
    push Not at hlt
    have : g * (u / 2) < 3 * u * (u / 2) := mul_lt_mul_of_pos_right hlt (by linarith)
    nlinarith
  · rw [← hzero]; simpa using hg

/-! ### Lemma 6.8 -/

/-- A nearest point of the Cartan orbit exists, and the difference to it is normal to the
orbit. -/
theorem exists_nearest_mem_orbit (hn : allowed (Module.finrank ℝ V)) (T : SymmetricCubic V) :
    ∃ C ∈ orbit V, infDist T (orbit V) = ‖T - C‖ ∧ T - C ∈ (rotationSpace C)ᗮ := by
  have hn3 : 3 ≤ Module.finrank ℝ V := by rcases hn with h | h | h | h <;> omega
  obtain ⟨C, hC, hdist⟩ :=
    (isClosed_orbit hn3).exists_infDist_eq_dist (orbit_nonempty_iff.mpr hn) T
  refine ⟨C, hC, by rw [hdist, dist_eq_norm], ?_⟩
  refine sub_mem_orthogonal_rotationSpace_of_isMinOn hC fun C' h => ?_
  rw [← dist_eq_norm, ← dist_eq_norm, ← hdist]
  exact infDist_le_dist_of_mem h

/-- Step 3 of Lemma 6.8: if `C` is on the orbit, `Y = T − C` is normal to the orbit at `C`,
`‖E(T)‖ = u ≤ 1/14` and `‖Y‖ ≤ 4u`, then `2‖Y‖ ≤ u`. -/
theorem two_mul_norm_le_of_normal {T C : SymmetricCubic V} {u : ℝ} (hC : C ∈ orbit V)
    (hY : T - C ∈ (rotationSpace C)ᗮ) (hET : ‖residual e T‖ = u) (hu : u ≤ 1 / 14)
    (hzc : ‖T - C‖ ≤ 4 * u) : 2 * ‖T - C‖ ≤ u := by
  have hn3 : 3 ≤ Module.finrank ℝ V := three_le_finrank_of_mem_orbit hC
  have hn5 : 5 ≤ Module.finrank ℝ V := by
    rcases allowed_of_mem_orbit hC with h | h | h | h <;> omega
  have hnR : (5 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := by exact_mod_cast hn5
  set Y := T - C with hY_def
  set z := ‖Y‖
  have hE0C : residual e C = 0 := (residual_eq_zero_iff_mem_orbit e hn3 C).mpr hC
  have hexpC : residual e T = residualDeriv e C Y + residualQuad e Y := by
    have h := residual_add e C Y
    rw [hY_def, add_sub_cancel, hE0C, zero_add] at h
    exact h
  have hσ : Real.sqrt (7 / 6) ≤ 1.081 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hDY := norm_residualDeriv_sq_ge_of_normal e hC hY
  have hQY : ‖residualQuad e Y‖ ≤ 1.081 * z ^ 2 :=
    (norm_residualQuad_le e Y).trans (by gcongr)
  have hD5 : 2.236 * z ≤ ‖residualDeriv e C Y‖ := by
    have h5 : 5 * z ^ 2 ≤ ‖residualDeriv e C Y‖ ^ 2 := by
      have : (5 : ℝ) ≤ ((Module.finrank ℝ V : ℝ) + 10) / 3 := by linarith
      nlinarith [sq_nonneg z]
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (residualDeriv e C Y), norm_nonneg Y]
  have hDle : ‖residualDeriv e C Y‖ ≤ u + 1.081 * z ^ 2 := by
    have h : residualDeriv e C Y = residual e T - residualQuad e Y := by
      rw [hexpC]; abel
    rw [h, ← hET]
    exact (norm_sub_le _ _).trans (by linarith)
  exact two_mul_le_of_quadratic (norm_nonneg _) hu hzc (hD5.trans hDle)

/-- The backward expansion `D_T Y = E(T) + Q(Y)` when `E(T − Y) = 0`. -/
theorem residualDeriv_eq_of_residual_sub_eq_zero {T Y : SymmetricCubic V}
    (h0 : residual e (T - Y) = 0) :
    residualDeriv e T Y = residual e T + residualQuad e Y := by
  have h := residual_add e T (-Y)
  have hneg : residualQuad e (-Y) = residualQuad e Y := by
    rw [← neg_one_smul ℝ Y, residualQuad_smul]; norm_num
  rw [hneg, map_neg, ← sub_eq_add_neg T Y, h0] at h
  calc residualDeriv e T Y = residualDeriv e T Y + 0 := (add_zero _).symm
    _ = residualDeriv e T Y +
        (residual e T + -residualDeriv e T Y + residualQuad e Y) := by rw [h]
    _ = residual e T + residualQuad e Y := by abel

/-- `‖E(0)‖ ≤ N` in dimension at least five (from `‖E(0)‖² = n(n+2)(n+10)/24`). -/
theorem norm_residual_zero_le (hn : 5 ≤ Module.finrank ℝ V) :
    ‖residual e (0 : SymmetricCubic V)‖ ≤ N (Module.finrank ℝ V) := by
  have hnR : (5 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := by exact_mod_cast hn
  have hA : A4 (0 : SymmetricCubic V) = 0 := by
    have := A4_smul (0 : ℝ) (0 : SymmetricCubic V)
    rw [zero_smul] at this
    linarith [show (0 : ℝ) ^ 4 * A4 (0 : SymmetricCubic V) = 0 by ring]
  have h := norm_residual_sq e (0 : SymmetricCubic V)
  rw [hA, norm_zero] at h
  have hsq : ‖residual e (0 : SymmetricCubic V)‖ ^ 2 ≤ N (Module.finrank ℝ V) ^ 2 := by
    rw [h, N]
    have hm : 0 ≤ (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) + 2) := by positivity
    have h6 : (Module.finrank ℝ V : ℝ) + 10 ≤
        6 * ((Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) + 2)) := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 hm
    norm_num
    nlinarith
  have hN : 0 ≤ N (Module.finrank ℝ V) := by unfold N; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hN (by norm_num)).mp hsq

/-- `‖D_T T‖ ≤ u + 1.081N + N` on the sphere `‖T‖² = N`, with `u = ‖E(T)‖`. -/
theorem norm_residualDeriv_self_le {T : SymmetricCubic V} (hn : 5 ≤ Module.finrank ℝ V)
    (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) :
    ‖residualDeriv e T T‖ ≤
      ‖residual e T‖ + 1.081 * N (Module.finrank ℝ V) + N (Module.finrank ℝ V) := by
  have hDTT : residualDeriv e T T = residual e T + residualQuad e T - residual e 0 := by
    have h := residual_add e T (-T)
    have hneg : residualQuad e (-T) = residualQuad e T := by
      rw [← neg_one_smul ℝ T, residualQuad_smul]; norm_num
    rw [hneg, map_neg, add_neg_cancel] at h
    rw [h]; abel
  have hσ : Real.sqrt (7 / 6) ≤ 1.081 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hQT : ‖residualQuad e T‖ ≤ 1.081 * N (Module.finrank ℝ V) := by
    have := norm_residualQuad_le e T
    rw [hT] at this
    have hN : 0 ≤ N (Module.finrank ℝ V) := by unfold N; positivity
    exact this.trans (by gcongr)
  rw [hDTT]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (residual e T) (residualQuad e T)
  linarith [norm_residual_zero_le e hn]

/-- Step 4 of Lemma 6.8: if `C` is on the orbit, `‖T‖² = N`, `‖E(T)‖ = u ≤ 1/14` and
`2‖T − C‖ ≤ u`, then `‖∇_S X(T)‖ ≥ 3u`. -/
theorem three_mul_le_norm_sphereGradX {T C : SymmetricCubic V} {u : ℝ} (hC : C ∈ orbit V)
    (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) (hET : ‖residual e T‖ = u) (hu : u ≤ 1 / 14)
    (hz2 : 2 * ‖T - C‖ ≤ u) : 3 * u ≤ ‖sphereGradX T‖ := by
  have hn3 : 3 ≤ Module.finrank ℝ V := three_le_finrank_of_mem_orbit hC
  have hn5 : 5 ≤ Module.finrank ℝ V := by
    rcases allowed_of_mem_orbit hC with h | h | h | h <;> omega
  have hnR : (5 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := by exact_mod_cast hn5
  set NN := N (Module.finrank ℝ V) with hNN
  have hN : 17 ≤ NN := by rw [hNN, N]; nlinarith
  have hu0 : 0 ≤ u := hET ▸ norm_nonneg _
  set Y := T - C with hY_def
  set z := ‖Y‖ with hz_def
  have hz0 : 0 ≤ z := norm_nonneg _
  have hσ : Real.sqrt (7 / 6) ≤ 1.081 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hE0C : residual e C = 0 := (residual_eq_zero_iff_mem_orbit e hn3 C).mpr hC
  -- the tangent projection `w` of `Y` at `T`
  have hC2 : ‖C‖ ^ 2 = NN := norm_sq_of_mem_orbit hC
  have hTY : ⟪T, Y⟫ = z ^ 2 / 2 := by
    have h := norm_sub_sq_real T Y
    rw [hY_def, sub_sub_cancel, hC2, hT, ← hY_def] at h
    linarith
  have hNpos : 0 < NN := by linarith
  set c := z ^ 2 / (2 * NN) with hc_def
  have hc0 : 0 ≤ c := by positivity
  set w := Y - c • T with hw_def
  have hTw : ⟪T, w⟫ = 0 := by
    rw [hw_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hT, hTY,
      hc_def]
    field_simp
    ring
  have hw : ‖w‖ ≤ z := by
    have h : ‖w‖ ^ 2 = z ^ 2 - c * z ^ 2 + c ^ 2 * NN := by
      rw [hw_def, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, hTY, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs, hT]
      ring
    have hcz : c * NN = z ^ 2 / 2 := by rw [hc_def]; field_simp
    have hle : ‖w‖ ^ 2 ≤ z ^ 2 := by
      rw [h, show c ^ 2 * NN = c * (c * NN) by ring, hcz]
      nlinarith [mul_nonneg hc0 (sq_nonneg z)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hz0 (by norm_num)).mp hle
  -- the pairing `⟪∇_S X, w⟫ = 2⟪E(T), D_T w⟫` and the backward expansions
  have hDTY : residualDeriv e T Y = residual e T + residualQuad e Y :=
    residualDeriv_eq_of_residual_sub_eq_zero e (by rw [hY_def, sub_sub_cancel, hE0C])
  have hpair := inner_sphereGradX_eq e T hTw
  have hDw : residualDeriv e T w =
      residual e T + residualQuad e Y - c • residualDeriv e T T := by
    rw [hw_def, map_sub, map_smul, hDTY]
  have hexp : ⟪residual e T, residual e T + residualQuad e Y - c • residualDeriv e T T⟫ =
      u ^ 2 + ⟪residual e T, residualQuad e Y⟫ - c * ⟪residual e T, residualDeriv e T T⟫ := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hET]
  rw [hDw, hexp] at hpair
  have hQY : ‖residualQuad e Y‖ ≤ 1.081 * z ^ 2 :=
    (norm_residualQuad_le e Y).trans (by gcongr)
  have ha1 : -(u * (1.081 * z ^ 2)) ≤ ⟪residual e T, residualQuad e Y⟫ := by
    have h := abs_real_inner_le_norm (residual e T) (residualQuad e Y)
    rw [hET] at h
    have : u * ‖residualQuad e Y‖ ≤ u * (1.081 * z ^ 2) := mul_le_mul_of_nonneg_left hQY hu0
    linarith [neg_abs_le ⟪residual e T, residualQuad e Y⟫]
  have ha2 : ⟪residual e T, residualDeriv e T T⟫ ≤ u * (u + 1.081 * NN + NN) := by
    have h := real_inner_le_norm (residual e T) (residualDeriv e T T)
    have hD := norm_residualDeriv_self_le e hn5 hT
    rw [hET] at h hD
    exact h.trans (mul_le_mul_of_nonneg_left hD hu0)
  have hcb : c * (u + 1.081 * NN + NN) ≤ 1.55 * z ^ 2 := by
    rw [hc_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : z ^ 2 * u ≤ z ^ 2 * NN := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg z)
    nlinarith [sq_nonneg z]
  have hcu : c * ⟪residual e T, residualDeriv e T T⟫ ≤ u * (1.55 * z ^ 2) := by
    calc c * ⟪residual e T, residualDeriv e T T⟫ ≤ c * (u * (u + 1.081 * NN + NN)) :=
          mul_le_mul_of_nonneg_left ha2 hc0
      _ = u * (c * (u + 1.081 * NN + NN)) := by ring
      _ ≤ u * (1.55 * z ^ 2) := mul_le_mul_of_nonneg_left hcb hu0
  have hlow : 2 * (u ^ 2 - u * (1.081 * z ^ 2) - u * (1.55 * z ^ 2)) ≤
      ⟪sphereGradX T, w⟫ := by
    rw [hpair]; linarith
  have hup : ⟪sphereGradX T, w⟫ ≤ ‖sphereGradX T‖ * (u / 2) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  exact three_mul_le_of_pairing hu0 hu hz0 hz2 (norm_nonneg _) hlow hup

/-- Lemma 6.8, given Lemma 6.6. Let `n` be a Cartan dimension, `‖T‖² = N` and
`u = √X(T) ≤ 1/14`, and suppose the coarse bound `dist(T, 𝒪) ≤ 4u` of Lemma 6.6. Then
`dist(T, 𝒪) ≤ u/2` and the intrinsic sphere gradient satisfies `‖∇_S X(T)‖ ≥ 3u`. -/
theorem lojasiewicz_of_coarse {T : SymmetricCubic V} (hn : allowed (Module.finrank ℝ V))
    (hT : ‖T‖ ^ 2 = N (Module.finrank ℝ V)) (hu : Real.sqrt (X T) ≤ 1 / 14)
    (hcoarse : infDist T (orbit V) ≤ 4 * Real.sqrt (X T)) :
    infDist T (orbit V) ≤ Real.sqrt (X T) / 2 ∧ 3 * Real.sqrt (X T) ≤ ‖sphereGradX T‖ := by
  let e := stdOrthonormalBasis ℝ V
  obtain ⟨C, hC, hdist, hY⟩ := exists_nearest_mem_orbit hn T
  have hET : ‖residual e T‖ = Real.sqrt (X T) := by
    rw [← norm_residual_sq_eq_X e hT, Real.sqrt_sq (norm_nonneg _)]
  have hz2 := two_mul_norm_le_of_normal e hC hY hET hu (hdist ▸ hcoarse)
  exact ⟨by rw [hdist]; linarith, three_mul_le_norm_sphereGradX e hC hT hET hu hz2⟩

end

end CubicRigidity
