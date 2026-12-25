module

public import CubicRigidity.Flow.Rates.Rayleigh
public import CubicRigidity.Flow.Rates.Linearization
public import CubicRigidity.Flow.Basin

/-!
# The rates of approach to the Cartan orbit (paper, Corollary 6.13)

If `0 < X(κ₀) ≤ 1/196`, then in the time `s` of the flow `X(κ(s)) ∼ c e^{−2λs}` for some `c > 0`
and `λ ∈ {1, (3n+14)/(n+10)}`. As in Theorem 6.10, the local gradient inequality enters as the
hypothesis `GradientRule V`.

## Route

Let `C` be the limit of the shape (Theorem 6.10), `Z = κ̂ − C` and `H` the Hessian of the potential
at `kC`. By Lemma 6.9 and the linearization of the sphere gradient
(`exists_norm_sphereGradX_sub_le`), `Z' = −(ρ²/k²) H Z + g` with `‖g‖ ≤ K ‖Z‖²`, and the tail
length bound of Theorem 6.10 gives `‖Z(s)‖ ≤ D e^{−as}`. The general theorem
`Rates.exists_eigenvalue_tendsto_log_norm` (with `B(s) = s − log ρ²(s)`, whose derivative is
`ρ²/k² + 6Xρ²/N`) gives an eigenvalue `λ` of `H` with `log ‖Z(s)‖ + λB(s)` convergent and the
Rayleigh quotient tending to `λ`. A Grönwall bound keeps `Z ≠ 0`, since `X(κ₀) > 0`. The
eigenvalues of `H` are `0`, `1` and `(3n+14)/(n+10)` (the spectral decomposition of cartan-cubic-planes); `λ = 0` is
excluded because `Z → 0`. Finally `X = (2/(3k²))⟪HZ, Z⟫ + O(‖Z‖³)` gives
`X e^{2λs} → (2λ/(3k²)) c₁² > 0`, where `‖Z‖e^{λs} → c₁`.

The printed proof passes to the time `θ = τ/k²`; the formal proof stays in the time `s` and
absorbs the change of time variable in `B`.

## Main results

* `Solves.rates`: Corollary 6.13.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Set Filter

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.PencilFlow.Statements
  ThirteenPlanes.PencilFlow.HessianBridge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A point is within the tail variation of the limit: if `f → c` and the variation of `f` on
`[s, ∞)` is at most `D ≥ 0`, then `‖f s − c‖ ≤ D`. -/
theorem norm_sub_le_of_eVariationOn {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {c : E}
    {s D : ℝ} (hD : 0 ≤ D) (hlim : Tendsto f atTop (𝓝 c))
    (hv : eVariationOn f (Ici s) ≤ ENNReal.ofReal D) : ‖f s - c‖ ≤ D := by
  have h : ∀ t, s ≤ t → dist (f s) (f t) ≤ D := fun t ht =>
    (edist_le_ofReal hD).mp ((eVariationOn.edist_le f (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht)).trans hv)
  rw [← dist_eq_norm]
  exact le_of_tendsto ((tendsto_const_nhds (x := f s)).dist hlim)
    (eventually_atTop.mpr ⟨s, h⟩)

/-- The eigenvalues of the Hessian at a minimum point `kC` are `0`, `1` and `(3n+14)/(n+10)`
(the spectral decomposition `hessianOperator_decomp` of cartan-cubic-planes). -/
theorem eq_of_hasEigenvalue_hessianOperator {C : SymmetricCubic V} (hC : C ∈ orbit V) {lam : ℝ}
    (h : Module.End.HasEigenvalue
      (hessianOperator (Real.sqrt (kSq (Module.finrank ℝ V)) • C)) lam) :
    lam = 0 ∨ lam = 1 ∨ lam = traceEigenvalue (Module.finrank ℝ V) := by
  have hfl := aFunction_floor_of_mem_orbit hC
  have hn := finrank_pos_of_mem_orbit hC
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hHv := Module.End.mem_eigenspace_iff.mp hv.1
  obtain ⟨⟨⟨r, hr⟩, ⟨t, ht⟩, ⟨w, hw⟩⟩, hsum, -⟩ := existsUnique_decomposition hn hfl v
  simp only at hsum
  rw [← hsum, hessianOperator_decomp hn hfl hr ht hw] at hHv
  obtain ⟨p, _, huniq⟩ := existsUnique_decomposition hn hfl (lam • v)
  have h1 := huniq (⟨lam • r, (rotationSpace _).smul_mem lam hr⟩,
    ⟨lam • t, (traceSpace V).smul_mem lam ht⟩, ⟨lam • w, (complementSpace _).smul_mem lam hw⟩)
    (by rw [← hsum]; simp only [smul_add])
  have h2 := huniq (⟨0, (rotationSpace _).zero_mem⟩,
    ⟨traceEigenvalue (Module.finrank ℝ V) • t, (traceSpace V).smul_mem _ ht⟩, ⟨w, hw⟩)
    (by simp only [zero_add]; rw [← hsum, hHv])
  have h3 := h1.trans h2.symm
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h3
  obtain ⟨e1, e2, e3⟩ := h3
  by_contra hcon
  push Not at hcon
  obtain ⟨c0, c1, c2⟩ := hcon
  have hr0 : r = 0 := (smul_eq_zero.mp e1).resolve_left c0
  have ht0 : t = 0 := by
    have : (lam - traceEigenvalue (Module.finrank ℝ V)) • t = 0 := by rw [sub_smul, e2, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr c2)
  have hw0 : w = 0 := by
    have : (lam - 1) • w = 0 := by rw [sub_smul, e3, one_smul, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr c1)
  apply hv.2
  rw [← hsum, hr0, ht0, hw0, add_zero, add_zero]

/-- `X` vanishes on the orbit. -/
theorem X_eq_zero_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) : X C = 0 := by
  have hn3 := three_le_finrank_of_mem_orbit hC
  rw [← norm_residual_sq_eq_X (stdOrthonormalBasis ℝ V) (norm_sq_of_mem_orbit hC),
    (residual_eq_zero_iff_mem_orbit _ hn3 C).mpr hC, norm_zero]
  norm_num

/-- **Corollary 6.13.** Let `κ` solve the one-loop flow from `κ₀ ≠ 0` with `0 < X(κ₀) ≤ 1/196`, and
assume the local gradient inequality `GradientRule V` (Lemma 6.8 with Lemma 6.6, as in
Theorem 6.10). Then there are `c > 0` and `λ ∈ {1, (3n+14)/(n+10)}` with
`X(κ(s)) e^{2λs} → c` as `s → ∞`, that is `X(κ(s)) ∼ c e^{−2λs}`. -/
theorem Solves.rates {κ₀ : SymmetricCubic V} {u : ℝ → SymmetricCubic V} (hG : GradientRule V)
    (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) (hX0 : 0 < X κ₀) (hX : X κ₀ ≤ 1 / 196) :
    ∃ c > 0, ∃ lam ∈ ({1, (3 * (Module.finrank ℝ V : ℝ) + 14) /
        ((Module.finrank ℝ V : ℝ) + 10)} : Set ℝ),
      Tendsto (fun s => X (u s) * Real.exp (2 * lam * s)) atTop (𝓝 c) := by
  obtain ⟨C, hC, hshape⟩ := hu.exists_tendsto_shape hG hκ₀ hX
  have hρlim := hu.tendsto_strengthSq hG hκ₀ hX
  set n := Module.finrank ℝ V
  set kS := kSq n
  set H := hessianOperator (Real.sqrt kS • C)
  have hkS : 0 < kS := kSq_pos n
  have hNpos := N_pos_of_mem_orbit hC
  have hCN := norm_sq_of_mem_orbit hC
  -- the shape and its offset from the limit
  set Y : ℝ → SymmetricCubic V := fun s => shape (u s)
  set Z : ℝ → SymmetricCubic V := fun s => Y s - C
  have hYZ : ∀ s, C + Z s = Y s := fun s => by simp only [Z]; abel
  have hYN : ∀ s, 0 ≤ s → ‖Y s‖ ^ 2 = N n := fun s hs => norm_shape_sq (hu.ne_zero hκ₀ hs)
  have hTZ : ∀ s, 0 ≤ s → ‖C + Z s‖ ^ 2 = N n := fun s hs => by rw [hYZ]; exact hYN s hs
  set R := 2 * Real.sqrt (N n)
  have hnormN : ∀ x : SymmetricCubic V, ‖x‖ ^ 2 = N n → ‖x‖ = Real.sqrt (N n) := fun x hx => by
    rw [← hx, Real.sqrt_sq (norm_nonneg _)]
  have hZR : ∀ s, 0 ≤ s → ‖Z s‖ ≤ R := by
    intro s hs
    calc ‖Z s‖ ≤ ‖Y s‖ + ‖C‖ := norm_sub_le _ _
      _ = R := by rw [hnormN _ (hYN s hs), hnormN _ hCN]; simp only [R]; ring
  -- bounds for `ρ²`, the strength divided by `N`
  set m := strengthLower κ₀
  have hm : 0 < m := strengthLower_pos hκ₀
  set ρmax := max (strengthSq κ₀) kS
  have hρ : ∀ s, 0 ≤ s → m ≤ strengthSq (u s) ∧ strengthSq (u s) ≤ ρmax := fun s hs =>
    ⟨by simpa [max_eq_left hs] using hu.strengthLower_le hκ₀ s, hu.strengthSq_le hκ₀ hs⟩
  have hρmax : 0 < ρmax := lt_max_of_lt_right hkS
  -- exponential decay of `X` and of `Z`
  set a := 27 * m / 8
  have ha : 0 < a := by positivity
  set X₀ := X κ₀
  have hXdecay : ∀ s, 0 ≤ s → X (u s) ≤ X₀ * Real.exp (-(2 * a) * s) := by
    intro s hs
    refine (hu.X_le_mul_exp_flowTime hG hκ₀ hX hs).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hX0.le)
    have := hu.mul_le_flowTime hκ₀ hs
    simp only [a]; nlinarith
  have hXnn : ∀ s, 0 ≤ s → 0 ≤ X (u s) := fun s hs => hu.X_nonneg hκ₀ hs
  set D := 2 / 3 * Real.sqrt X₀
  have hZdecay : ∀ s, 0 ≤ s → ‖Z s‖ ≤ D * Real.exp (-a * s) := by
    intro s hs
    have h1 : ‖Z s‖ ≤ 2 / 3 * Real.sqrt (X (u s)) :=
      norm_sub_le_of_eVariationOn (by positivity) hshape (hu.eVariationOn_shape_Ici_le hG hκ₀ hX hs)
    have h2 : Real.sqrt (X (u s)) ≤ Real.sqrt X₀ * Real.exp (-a * s) := by
      have he : Real.exp (-(2 * a) * s) = Real.exp (-a * s) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      calc Real.sqrt (X (u s)) ≤ Real.sqrt (X₀ * Real.exp (-(2 * a) * s)) :=
            Real.sqrt_le_sqrt (hXdecay s hs)
        _ = Real.sqrt X₀ * Real.exp (-a * s) := by
            rw [Real.sqrt_mul hX0.le, he, Real.sqrt_sq (Real.exp_pos _).le]
    calc ‖Z s‖ ≤ 2 / 3 * Real.sqrt (X (u s)) := h1
      _ ≤ 2 / 3 * (Real.sqrt X₀ * Real.exp (-a * s)) := by gcongr
      _ = D * Real.exp (-a * s) := by simp only [D]; ring
  -- the linearized equation `Z' = −b H Z + g`
  obtain ⟨KG, hKG, hlinG⟩ := exists_norm_sphereGradX_sub_le hC R
  obtain ⟨KX, hKX, hlinX⟩ := exists_abs_X_sub_le hC R
  set b : ℝ → ℝ := fun s => strengthSq (u s) / kS
  set g : ℝ → SymmetricCubic V := fun s =>
    strengthSq (u s) • (-(3 / 4 : ℝ) • sphereGradX (Y s)) + b s • H (Z s)
  have hg_eq : ∀ s, g s = -(3 / 4 * strengthSq (u s)) •
      (sphereGradX (C + Z s) - (4 / (3 * kS)) • H (Z s)) := by
    intro s
    simp only [g, b, hYZ]
    have hk0 : kS ≠ 0 := hkS.ne'
    match_scalars <;> field_simp
  set cg := 3 / 4 * ρmax * KG
  have hgnorm : ∀ s, 0 ≤ s → ‖g s‖ ≤ cg * ‖Z s‖ ^ 2 := by
    intro s hs
    rw [hg_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by
      have := hm.trans_le (hρ s hs).1; positivity)]
    calc 3 / 4 * strengthSq (u s) * ‖sphereGradX (C + Z s) - (4 / (3 * kS)) • H (Z s)‖
        ≤ 3 / 4 * ρmax * (KG * ‖Z s‖ ^ 2) := by
          gcongr
          · exact (hρ s hs).2
          · exact hlinG (Z s) (hTZ s hs) (hZR s hs)
      _ = cg * ‖Z s‖ ^ 2 := by simp only [cg]; ring
  have hderiv : ∀ s, 0 ≤ s → HasDerivWithinAt Z (-(b s) • H (Z s) + g s) (Ici 0) s := by
    intro s hs
    have h := (hu.hasDerivWithinAt_shape hκ₀ hs).sub_const C
    convert h using 1
    simp only [g, Y]; module
  -- `Z` never vanishes
  have hZ0 : Z 0 ≠ 0 := by
    intro h0
    have hY0 : shape κ₀ = C := by
      have : Y 0 = C := sub_eq_zero.mp h0
      simpa [Y, hu.apply_zero] using this
    have := X_shape hκ₀
    rw [hY0, X_eq_zero_of_mem_orbit hC] at this
    linarith
  have hb_abs : ∀ s, 0 ≤ s → |b s| ≤ ρmax / kS := by
    intro s hs
    rw [abs_of_nonneg (by have := hm.trans_le (hρ s hs).1; simp only [b]; positivity)]
    exact div_le_div_of_nonneg_right (hρ s hs).2 hkS.le
  have hne : ∀ s, 0 ≤ s → Z s ≠ 0 := fun s hs =>
    Rates.ne_zero_of_hasDerivWithinAt (K := cg * R) hderiv hb_abs (fun t ht => by
      have h := hgnorm t ht
      have hc : 0 ≤ cg := by positivity
      calc ‖g t‖ ≤ cg * ‖Z t‖ ^ 2 := h
        _ = cg * ‖Z t‖ * ‖Z t‖ := by ring
        _ ≤ cg * R * ‖Z t‖ := by gcongr; exact hZR t ht) hZ0 hs
  -- the time variable `B(s) = s − log ρ²(s)`
  set B : ℝ → ℝ := fun s => s - Real.log (strengthSq (u s))
  set β : ℝ → ℝ := fun s => 6 * X (u s) * strengthSq (u s) / N n
  have hB : ∀ s, 0 < s → HasDerivAt B (b s + β s) s := by
    intro s hs
    have hρs := (hρ s hs.le).1
    have hρpos : 0 < strengthSq (u s) := hm.trans_le hρs
    have h := ((hu.hasDerivWithinAt_strengthSq hκ₀ hs.le).hasDerivAt
      (Ici_mem_nhds hs)).log hρpos.ne'
    have h2 := (hasDerivAt_id' s).sub h
    convert h2 using 1
    simp only [b, β, kS, n]
    have := hkS.ne'
    field_simp
    ring
  set K := max (cg * D) (6 * X₀ * ρmax / N n)
  have hKnn : 0 ≤ K := le_max_of_le_left (by positivity)
  have hβ : ∀ s, 0 < s → |β s| ≤ K * Real.exp (-a * s) := by
    intro s hs
    have hρs := hρ s hs.le
    have hX1 := hXdecay s hs.le
    have hX2 := hXnn s hs.le
    have hexp : Real.exp (-(2 * a) * s) ≤ Real.exp (-a * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonneg (by simp only [β]; have := hm.trans_le hρs.1; positivity)]
    calc β s = 6 * X (u s) * strengthSq (u s) / N n := rfl
      _ ≤ 6 * (X₀ * Real.exp (-a * s)) * ρmax / N n := by
          have h1 : X (u s) ≤ X₀ * Real.exp (-a * s) :=
            hX1.trans (mul_le_mul_of_nonneg_left hexp hX0.le)
          have hρ0 : 0 ≤ strengthSq (u s) := (hm.trans_le hρs.1).le
          apply div_le_div_of_nonneg_right _ hNpos.le
          exact mul_le_mul (by linarith) hρs.2 hρ0 (by positivity)
      _ = 6 * X₀ * ρmax / N n * Real.exp (-a * s) := by ring
      _ ≤ K * Real.exp (-a * s) := by gcongr; exact le_max_right _ _
  have hg : ∀ s, 0 < s → ‖g s‖ ≤ K * Real.exp (-a * s) * ‖Z s‖ := by
    intro s hs
    have hc : 0 ≤ cg := by positivity
    calc ‖g s‖ ≤ cg * ‖Z s‖ ^ 2 := hgnorm s hs.le
      _ = cg * ‖Z s‖ * ‖Z s‖ := by ring
      _ ≤ cg * (D * Real.exp (-a * s)) * ‖Z s‖ := by gcongr; exact hZdecay s hs.le
      _ = cg * D * Real.exp (-a * s) * ‖Z s‖ := by ring
      _ ≤ K * Real.exp (-a * s) * ‖Z s‖ := by gcongr; exact le_max_left _ _
  -- the general theorem: the Rayleigh quotient tends to an eigenvalue
  obtain ⟨lam, hEig, hray, L, hL⟩ := Rates.exists_eigenvalue_tendsto_log_norm
    (hessianOperator_isSymmetric hC) (b₀ := m / kS) (b₁ := ρmax / kS) ha hKnn
    (by positivity) (fun t ht => (hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht))
    (fun t ht => hne t ht.le)
    (fun t ht => ⟨div_le_div_of_nonneg_right (hρ t ht.le).1 hkS.le,
      div_le_div_of_nonneg_right (hρ t ht.le).2 hkS.le⟩) hg hB hβ
  -- `Z → 0`
  have hZlim : Tendsto (fun s => ‖Z s‖) atTop (𝓝 0) := by
    have h := (hshape.sub_const C).norm
    rw [sub_self, norm_zero] at h
    exact h
  have hexplog : ∀ s, 0 < s → Real.exp (Real.log ‖Z s‖) = ‖Z s‖ := fun s hs =>
    Real.exp_log (norm_pos_iff.mpr (hne s hs.le))
  -- the eigenvalue is `1` or `(3n+14)/(n+10)`
  have hlam : lam = 1 ∨ lam = traceEigenvalue n := by
    rcases eq_of_hasEigenvalue_hessianOperator hC hEig with h0 | h1 | h2
    · exfalso
      have h := (Real.continuous_exp.tendsto _).comp hL
      rw [h0] at h
      simp only [zero_mul, add_zero] at h
      have h' : Tendsto (fun s => ‖Z s‖) atTop (𝓝 (Real.exp L)) := by
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with s hs using hexplog s hs
      exact (Real.exp_pos L).ne' (tendsto_nhds_unique h' hZlim)
    · exact Or.inl h1
    · exact Or.inr h2
  have hlam_pos : 0 < lam := by
    rcases hlam with h | h
    · rw [h]; norm_num
    · rw [h]; exact one_pos.trans (one_lt_traceEigenvalue n)
  -- `‖Z‖ e^{λs}` converges to a positive limit
  have hlog : Tendsto (fun s => Real.log ‖Z s‖ + lam * s) atTop (𝓝 (L + lam * Real.log kS)) := by
    have h := hL.add ((hρlim.log hkS.ne').const_mul lam)
    refine h.congr fun s => ?_
    simp only [B]; ring
  set c₁ := Real.exp (L + lam * Real.log kS)
  have hc₁ : Tendsto (fun s => ‖Z s‖ * Real.exp (lam * s)) atTop (𝓝 c₁) := by
    refine ((Real.continuous_exp.tendsto _).comp hlog).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [Function.comp_apply, Real.exp_add, hexplog s hs]
  -- `X/‖Z‖²` converges to `(2/(3k²)) λ`
  have hratio : Tendsto (fun s => X (u s) / ‖Z s‖ ^ 2) atTop (𝓝 (2 / (3 * kS) * lam)) := by
    have hdiff : Tendsto (fun s => X (u s) / ‖Z s‖ ^ 2 -
        2 / (3 * kS) * Rates.rayleigh H (Z s)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hZlim.const_mul KX)
      filter_upwards [eventually_gt_atTop 0] with s hs
      have hn : 0 < ‖Z s‖ ^ 2 := by have := norm_pos_iff.mpr (hne s hs.le); positivity
      have hXs : X (u s) = X (C + Z s) := by
        rw [hYZ]; exact (X_shape (hu.ne_zero hκ₀ hs.le)).symm
      have h := hlinX (Z s) (hTZ s hs.le) (hZR s hs.le)
      rw [← hXs] at h
      rw [Real.norm_eq_abs, Rates.rayleigh, mul_div_assoc', div_sub_div_same, abs_div,
        abs_of_pos hn, div_le_iff₀ hn]
      calc _ ≤ KX * ‖Z s‖ ^ 3 := h
        _ = KX * ‖Z s‖ * ‖Z s‖ ^ 2 := by ring
    have h := hdiff.add (hray.const_mul (2 / (3 * kS)))
    rw [zero_add] at h
    exact h.congr fun s => by ring
  -- conclusion
  refine ⟨2 / (3 * kS) * lam * c₁ ^ 2, by positivity, lam, ?_, ?_⟩
  · rcases hlam with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; rfl)
  · have h := hratio.mul (hc₁.pow 2)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hn : ‖Z s‖ ≠ 0 := norm_ne_zero_iff.mpr (hne s hs.le)
    have he : Real.exp (lam * s) ^ 2 = Real.exp (2 * lam * s) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [mul_pow, he]
    field_simp

end

end CubicRigidity
