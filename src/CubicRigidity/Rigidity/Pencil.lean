module

public import CubicRigidity.Contracts.Rigidity
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# The pencil at a maximizer (Lemma 5.4)

At a unit maximizer `e` of the cubic form, with a frame `e⊥ = U ⊕ V` satisfying the splitting
specification (Lemma 5.1, Lemma 5.2) and the block bounds (5.3), the compressed pencil
`⟪P(v)u, w⟫ = 2T(u,w,v)/√3` (5.4) satisfies the two estimates (5.5):

* `|‖P(v)u‖² − ‖v‖²‖u‖²| ≤ 5δ‖v‖²‖u‖²` (the printed `‖P(v)² − I‖ ≤ 5δ`, on vectors);
* `Σᵢ ⟪P(vᵢ)u, u⟫² > 2/3` for every orthonormal basis `(vᵢ)` of `V` and unit `u ∈ U`;

and `q = dim V ≥ 2`.

## Method

The proof follows the paper. For unit `u ∈ U`, the components of `T(u,u)` along `e` and `U` are
small (eigenvalue bounds and the `UUU` block), so the `V` component carries squared norm above
`0.5184`; by Parseval this is `3/4` of the sum in (5.5). If `q = 1`, the unit sphere of `U`
(of dimension `n − 2 ≥ 2`) is preconnected, so `u ↦ T(u,u,v)` has constant sign; summing over an
orthonormal basis of `U` bounds the trace `⟪h(T), v⟫ = tr T(v,·)` below by `0.72(n − 2) − 1.1δ`,
which exceeds `n/3` and contradicts Lemma 5.2. Only the `v` component of `h(T)` is needed. The
first estimate comes from the deviation bound at `u ± v`, decomposing `⟪T(u,u), T(v,v)⟫` and
`‖T(u,v)‖²` along `e`, `U`, `V`; it is proved for unit vectors and extended by homogeneity.

## Main results

* `CubicRigidity.pencilRule`: the statement `PencilRule` (Lemma 5.4).

## References

* Tkachev (2010), on the cubic eikonal equation, Proposition 2.1 and §3: the exact splitting
  that this lemma perturbs (as cited in the paper, §5.1).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module Metric

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

namespace PencilBound

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Projections, orthonormal sums and traces -/

/-- If `|⟪w, y⟫| ≤ c‖y‖` for every `y` in a subspace `K`, the orthogonal projection of `w` onto
`K` has norm at most `c`. -/
theorem norm_starProjection_le_of_abs_inner_le (K : Submodule ℝ E) (w : E) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ y ∈ K, |⟪w, y⟫| ≤ c * ‖y‖) : ‖K.starProjection w‖ ≤ c := by
  set p := K.starProjection w with hp
  have hpK : p ∈ K := K.starProjection_apply_mem w
  have h1 : ⟪w, p⟫ = ‖p‖ ^ 2 := by
    have := Submodule.starProjection_inner_eq_zero w p hpK
    rw [inner_sub_left] at this
    rw [← real_inner_self_eq_norm_sq]
    linarith
  have h2 := h p hpK
  rw [h1, abs_of_nonneg (by positivity)] at h2
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg p]

/-- **Parseval on a subspace.** For an orthonormal basis `(bᵢ)` of `K`,
`Σᵢ ⟪bᵢ, w⟫² = ‖π_K w‖²`. -/
theorem sum_sq_inner_eq_norm_starProjection_sq (K : Submodule ℝ E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ K) (w : E) :
    ∑ i, ⟪(b i : E), w⟫ ^ 2 = ‖K.starProjection w‖ ^ 2 := by
  have h := b.sum_sq_inner_right (K.orthogonalProjectionOnto w)
  have hn : ‖K.orthogonalProjectionOnto w‖ = ‖K.starProjection w‖ := rfl
  rw [← hn, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (b i).2]

/-- The trace of `f ∘ π_K` is `Σᵢ ⟪bᵢ, f bᵢ⟫` for an orthonormal basis `(bᵢ)` of `K`. -/
theorem trace_comp_starProjection (K : Submodule ℝ E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ K) (f : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E (f ∘ₗ (K.starProjection : E →ₗ[ℝ] E)) =
      ∑ i, ⟪(b i : E), f (b i)⟫ := by
  have hsplit : f ∘ₗ (K.starProjection : E →ₗ[ℝ] E) =
      (f ∘ₗ K.subtype) ∘ₗ (K.orthogonalProjectionOnto : E →ₗ[ℝ] K) := by
    ext x; rfl
  rw [hsplit, LinearMap.trace_comp_comm', SymmetricCubic.trace_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.comp_apply, Submodule.coe_inner, ContinuousLinearMap.coe_coe,
    Submodule.subtype_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (b i).2]

/-! ### Decomposition along a frame -/

variable {T : SymmetricCubic E} {e : E}

/-- Inner products split along `ℝe ⊕ U ⊕ V`. -/
theorem inner_eq_frame (F : Frame T e) (he : ‖e‖ = 1) (w z : E) :
    ⟪w, z⟫ = ⟪e, w⟫ * ⟪e, z⟫ + ⟪F.projU w, F.projU z⟫ + ⟪F.projV w, F.projV z⟫ := by
  have hU : ⟪w, F.projU z⟫ = ⟪F.projU w, F.projU z⟫ := by
    show ⟪w, F.U.starProjection z⟫ = ⟪F.U.starProjection w, F.U.starProjection z⟫
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (F.U.starProjection_apply_mem z)]
  have hV : ⟪w, F.projV z⟫ = ⟪F.projV w, F.projV z⟫ := by
    show ⟪w, F.V.starProjection z⟫ = ⟪F.V.starProjection w, F.V.starProjection z⟫
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (F.V.starProjection_apply_mem z)]
  conv_lhs => rw [F.decomposition he z]
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_comm w e, hU, hV]
  ring

/-- Squared norms split along `ℝe ⊕ U ⊕ V`. -/
theorem norm_sq_eq_frame (F : Frame T e) (he : ‖e‖ = 1) (w : E) :
    ‖w‖ ^ 2 = ⟪e, w⟫ ^ 2 + ‖F.projU w‖ ^ 2 + ‖F.projV w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_eq_frame F he w w]
  ring

/-! ### The deviation bound under the standing hypotheses -/

/-- Under the standing hypotheses (`r_T = 1`), `|‖T(x,x)‖² − ‖x‖⁴| ≤ δ‖x‖⁴`. -/
theorem abs_norm_squareMap_sq_sub_le_of_standing {δ : ℝ} (hS : Standing T δ) (x : E) :
    |‖T.squareMap x‖ ^ 2 - ‖x‖ ^ 4| ≤ δ * ‖x‖ ^ 4 := by
  obtain ⟨hn, hT, hdev, -⟩ := hS
  have hN : 0 < N (finrank ℝ E) := N_pos (by omega)
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hT
    have : (0 : ℝ) = N (finrank ℝ E) := by simpa using hT
    linarith
  have href : reference T = 1 := by rw [reference, hT, div_self hN.ne']
  have h := abs_norm_squareMap_sq_sub_le hT0 x
  rw [href, one_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right hdev (by positivity))

/-! ### Component bounds for unit vectors -/

variable (F : Frame T e)

omit [FiniteDimensional ℝ E] in
/-- `⟪e, T(x,x)⟫ = ⟪T(e,x), x⟫`. -/
theorem inner_e_squareMap (x : E) : ⟪e, T.squareMap x⟫ = ⟪T.L e x, x⟫ := by
  rw [real_inner_comm]
  change T.apply x x e = T.apply e x x
  rw [T.apply_swap₂₃, T.apply_swap₁₂]

omit [FiniteDimensional ℝ E] in
/-- The `U` eigenvalue bound gives `|⟪T(e,u), u⟫ − 1/2| ≤ 1.26δ` for unit `u ∈ U`. -/
theorem abs_inner_slice_U_sub_half {δ : ℝ}
    (hU : ∀ u : F.U, ‖(F.AU - (1 / 2 : ℝ) • 1) u‖ ≤ 126 / 100 * δ * ‖u‖)
    {u : E} (hu : u ∈ F.U) (hu1 : ‖u‖ = 1) :
    |⟪T.L e u, u⟫ - 1 / 2| ≤ 126 / 100 * δ := by
  have h := hU ⟨u, hu⟩
  have hcoe : ((F.AU - (1 / 2 : ℝ) • 1) ⟨u, hu⟩ : E) = T.L e u - (1 / 2 : ℝ) • u := by
    simp [Frame.AU_apply]
  have hn : ‖(F.AU - (1 / 2 : ℝ) • 1) ⟨u, hu⟩‖ = ‖T.L e u - (1 / 2 : ℝ) • u‖ := by
    rw [← hcoe]; rfl
  have hnu : ‖(⟨u, hu⟩ : F.U)‖ = ‖u‖ := rfl
  rw [hn, hnu, hu1, mul_one] at h
  have heq : ⟪T.L e u, u⟫ - 1 / 2 = ⟪T.L e u - (1 / 2 : ℝ) • u, u⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu1]; ring
  rw [heq]
  calc _ ≤ ‖T.L e u - (1 / 2 : ℝ) • u‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ 126 / 100 * δ := by rw [hu1, mul_one]; exact h

omit [FiniteDimensional ℝ E] in
/-- The `V` eigenvalue bound gives `|⟪T(e,v), v⟫ + 1| ≤ 1.26δ` for unit `v ∈ V`. -/
theorem abs_inner_slice_V_add_one {δ : ℝ}
    (hV : ∀ v : F.V, ‖(F.AV + 1) v‖ ≤ 126 / 100 * δ * ‖v‖)
    {v : E} (hv : v ∈ F.V) (hv1 : ‖v‖ = 1) :
    |⟪T.L e v, v⟫ + 1| ≤ 126 / 100 * δ := by
  have h := hV ⟨v, hv⟩
  have hcoe : ((F.AV + 1) ⟨v, hv⟩ : E) = T.L e v + v := by
    simp [Frame.AV_apply]
  have hn : ‖(F.AV + 1) ⟨v, hv⟩‖ = ‖T.L e v + v‖ := by
    rw [← hcoe]; rfl
  have hnv : ‖(⟨v, hv⟩ : F.V)‖ = ‖v‖ := rfl
  rw [hn, hnv, hv1, mul_one] at h
  have heq : ⟪T.L e v, v⟫ + 1 = ⟪T.L e v + v, v⟫ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hv1]; ring
  rw [heq]
  calc _ ≤ ‖T.L e v + v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ 126 / 100 * δ := by rw [hv1, mul_one]; exact h

/-- For unit `u ∈ U`, the `V` component of `T(u,u)` has squared norm above `0.5184 = 0.72²`
(paper, equation (5.6)). -/
theorem norm_projV_squareMap_sq_gt {δ : ℝ} (hS : Standing T δ) (hsp : SplitSpec T e F δ)
    (hB : BlockBounds T F δ) (he : ‖e‖ = 1) {u : E} (hu : u ∈ F.U) (hu1 : ‖u‖ = 1) :
    324 / 625 < ‖F.projV (T.squareMap u)‖ ^ 2 := by
  obtain ⟨-, -, -, -, -, -, hUe, -, -, -, -⟩ := hsp
  have hδ0 : 0 ≤ δ := (deviation_nonneg T).trans hS.2.2.1
  have hδ1 : δ ≤ 1 / 14 := hS.2.2.2
  have hdev := abs_norm_squareMap_sq_sub_le_of_standing hS u
  rw [hu1] at hdev
  have hlam := abs_inner_slice_U_sub_half F hUe hu hu1
  have hpU : ‖F.projU (T.squareMap u)‖ ≤ 5 / 2 * δ :=
    norm_starProjection_le_of_abs_inner_le F.U _ (by positivity) fun y hy => by
      have := hB.1 u hu u hu y hy
      rw [hu1] at this
      change |T.apply u u y| ≤ _
      linarith
  have hdec := norm_sq_eq_frame F he (T.squareMap u)
  rw [inner_e_squareMap] at hdec
  set l := ⟪T.L e u, u⟫
  obtain ⟨hl1, hl2⟩ := abs_le.1 hlam
  obtain ⟨hd1, -⟩ := abs_le.1 hdev
  have hl : l ^ 2 ≤ (1 / 2 + 126 / 100 * δ) ^ 2 := by nlinarith
  have hp2 : ‖F.projU (T.squareMap u)‖ ^ 2 ≤ (5 / 2 * δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hpU 2
  nlinarith

/-- **Parseval for the second estimate.** For unit `u ∈ U` and an orthonormal basis `(vᵢ)` of
`V`, `Σᵢ ⟪P(vᵢ)u, u⟫² = (4/3) ‖π_V T(u,u)‖²`. -/
theorem sum_sq_inner_pencil {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ F.V) (u : F.U) :
    ∑ i, ⟪F.pencil (b i) u, u⟫ ^ 2 = 4 / 3 * ‖F.projV (T.squareMap u)‖ ^ 2 := by
  rw [show F.projV = F.V.starProjection from rfl,
    ← sum_sq_inner_eq_norm_starProjection_sq F.V b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Frame.inner_pencil, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    real_inner_comm]
  change (2 : ℝ) ^ 2 * T.apply u u (b i) ^ 2 / 3 = 4 / 3 * T.apply u u (b i) ^ 2
  ring

/-! ### The first estimate of (5.5) -/

/-- **Equation (5.5), first estimate, for unit vectors.** `|‖P(v)u‖² − 1| ≤ 5δ`. -/
theorem abs_norm_pencil_sq_sub_one_le {δ : ℝ} (hS : Standing T δ) (hsp : SplitSpec T e F δ)
    (hB : BlockBounds T F δ) (he : ‖e‖ = 1) (v : F.V) (u : F.U) (hv1 : ‖v‖ = 1)
    (hu1 : ‖u‖ = 1) : |‖F.pencil v u‖ ^ 2 - 1| ≤ 5 * δ := by
  obtain ⟨-, -, -, -, -, -, hUe, hVe, -, -, -⟩ := hsp
  have hδ0 : 0 ≤ δ := (deviation_nonneg T).trans hS.2.2.1
  have hδ1 : δ ≤ 1 / 14 := hS.2.2.2
  obtain ⟨hBUUU, hBUVV, hBVVV⟩ := hB
  have hu : (u : E) ∈ F.U := u.2
  have hv : (v : E) ∈ F.V := v.2
  have hu1' : ‖(u : E)‖ = 1 := hu1
  have hv1' : ‖(v : E)‖ = 1 := hv1
  set x : E := (u : E) with hx
  set y : E := (v : E) with hy
  set a := T.squareMap x with ha
  set b := T.squareMap y with hb
  set c := T.L x y with hc
  have huv : ⟪x, y⟫ = 0 := F.inner_of_mem_U_of_mem_V hu hv
  -- Deviation at `u`, `v`, `u + v`, `u − v`.
  have hda := abs_norm_squareMap_sq_sub_le_of_standing hS x
  have hdb := abs_norm_squareMap_sq_sub_le_of_standing hS y
  have hdp := abs_norm_squareMap_sq_sub_le_of_standing hS (x + y)
  have hdm := abs_norm_squareMap_sq_sub_le_of_standing hS (x - y)
  have hnp : ‖x + y‖ ^ 2 = 2 := by rw [norm_add_sq_real, huv, hu1', hv1']; norm_num
  have hnm : ‖x - y‖ ^ 2 = 2 := by rw [norm_sub_sq_real, huv, hu1', hv1']; norm_num
  have hsp' : T.squareMap (x + y) = (a + b) + (2 : ℝ) • c := by
    simp only [ha, hb, hc, squareMap, map_add, LinearMap.add_apply]
    rw [T.L_comm y x, two_smul]; abel
  have hsm : T.squareMap (x - y) = (a + b) - (2 : ℝ) • c := by
    simp only [ha, hb, hc, squareMap, map_sub, LinearMap.sub_apply]
    rw [T.L_comm y x, two_smul]; abel
  rw [hu1', ← ha] at hda
  rw [hv1', ← hb] at hdb
  rw [show ‖x + y‖ ^ 4 = (‖x + y‖ ^ 2) ^ 2 by ring, hnp, hsp'] at hdp
  rw [show ‖x - y‖ ^ 4 = (‖x - y‖ ^ 2) ^ 2 by ring, hnm, hsm] at hdm
  rw [norm_add_sq_real] at hdp
  rw [norm_sub_sq_real] at hdm
  have h2c : ‖(2 : ℝ) • c‖ ^ 2 = 4 * ‖c‖ ^ 2 := by
    rw [norm_smul, mul_pow]; norm_num
  have hab : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_add_sq_real a b
  rw [h2c, hab] at hdp hdm
  -- Components of `⟪T(u,u), T(v,v)⟫`.
  have hab' := inner_eq_frame F he a b
  rw [show ⟪e, a⟫ = ⟪T.L e x, x⟫ from inner_e_squareMap (T := T) (e := e) x,
    show ⟪e, b⟫ = ⟪T.L e y, y⟫ from inner_e_squareMap (T := T) (e := e) y] at hab'
  have hlu := abs_inner_slice_U_sub_half F hUe hu hu1'
  have hlv := abs_inner_slice_V_add_one F hVe hv hv1'
  set lu := ⟪T.L e x, x⟫
  set lv := ⟪T.L e y, y⟫
  have hpUa : ‖F.projU a‖ ≤ 5 / 2 * δ :=
    norm_starProjection_le_of_abs_inner_le F.U _ (by positivity) fun z hz => by
      have := hBUUU x hu x hu z hz
      rw [hu1'] at this
      change |T.apply x x z| ≤ _
      linarith only [this]
  have hpUb : ‖F.projU b‖ ≤ 5 / 2 * δ :=
    norm_starProjection_le_of_abs_inner_le F.U _ (by positivity) fun z hz => by
      have := hBUVV z hz y hv y hv
      rw [hv1'] at this
      change |T.apply y y z| ≤ _
      rw [T.apply_swap₂₃, T.apply_swap₁₂]
      linarith only [this]
  have hpVb : ‖F.projV b‖ ≤ 11 / 10 * δ :=
    norm_starProjection_le_of_abs_inner_le F.V _ (by positivity) fun z hz => by
      have := hBVVV y hv y hv z hz
      rw [hv1'] at this
      change |T.apply y y z| ≤ _
      linarith only [this]
  have hpVc : ‖F.projV c‖ ≤ 5 / 2 * δ :=
    norm_starProjection_le_of_abs_inner_le F.V _ (by positivity) fun z hz => by
      have := hBUVV x hu y hv z hz
      rw [hu1', hv1'] at this
      change |T.apply x y z| ≤ _
      linarith only [this]
  -- `‖T(u,u)‖ ≤ 1.04` and so `‖π_V T(u,u)‖ ≤ 1.04`.
  have hna : ‖a‖ ≤ 104 / 100 := by
    obtain ⟨-, h⟩ := abs_le.1 hda
    nlinarith only [h, norm_nonneg a, hδ1]
  have hpVa : ‖F.projV a‖ ≤ 104 / 100 := by
    have h := norm_sq_eq_frame F he a
    have : ‖F.projV a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
      nlinarith only [h, sq_nonneg ⟪e, a⟫, sq_nonneg ‖F.projU a‖]
    nlinarith only [this, hna, norm_nonneg (F.projV a), norm_nonneg a]
  have hsU : |⟪F.projU a, F.projU b⟫| ≤ 5 / 2 * δ * (5 / 2 * δ) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hpUa hpUb (norm_nonneg _) (by positivity))
  have hsV : |⟪F.projV a, F.projV b⟫| ≤ 104 / 100 * (11 / 10 * δ) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hpVa hpVb (norm_nonneg _) (by norm_num))
  -- `|λ_U λ_V + 1/2| ≤ (1.26 · 1.09 + 0.63) δ`.
  have hlv' : |lv| ≤ 109 / 100 := by
    rw [abs_le] at hlv ⊢; constructor <;> linarith only [hlv.1, hlv.2, hδ0, hδ1]
  have hprod : |(lu - 1 / 2) * lv| ≤ 126 / 100 * δ * (109 / 100) := by
    rw [abs_mul]; exact mul_le_mul hlu hlv' (abs_nonneg _) (by positivity)
  -- Components of `T(u,v)`.
  have hc' := norm_sq_eq_frame F he c
  have hec : ⟪e, c⟫ = 0 := by
    rw [real_inner_comm]
    change T.apply x y e = 0
    rw [T.apply_swap₂₃, T.apply_swap₁₂]
    exact F.inner_of_mem_U_of_mem_V (F.mapsTo_U x hu) hv
  have hPc : ‖F.pencil v u‖ ^ 2 = 4 / 3 * ‖F.projU c‖ ^ 2 := by
    have hcoe : (F.pencil v u : E) = (2 / Real.sqrt 3 : ℝ) • F.projU c := by
      rw [Frame.pencil_apply, Submodule.coe_smul, Submodule.coe_orthogonalProjectionOnto_apply,
        hc, T.L_comm x y]
      rfl
    have hn : ‖F.pencil v u‖ = ‖(F.pencil v u : E)‖ := rfl
    rw [hn, hcoe, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hec] at hc'
  have hpVc2 : ‖F.projV c‖ ^ 2 ≤ (5 / 2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpVc 2
  have hδ2 : δ * δ ≤ δ / 14 := by
    have := mul_le_mul_of_nonneg_left hδ1 hδ0
    linarith only [this]
  obtain ⟨hda1, hda2⟩ := abs_le.1 hda
  obtain ⟨hdb1, hdb2⟩ := abs_le.1 hdb
  obtain ⟨hdp1, hdp2⟩ := abs_le.1 hdp
  obtain ⟨hdm1, hdm2⟩ := abs_le.1 hdm
  obtain ⟨hsU1, hsU2⟩ := abs_le.1 hsU
  obtain ⟨hsV1, hsV2⟩ := abs_le.1 hsV
  obtain ⟨hpr1, hpr2⟩ := abs_le.1 hprod
  obtain ⟨hlv1, hlv2⟩ := abs_le.1 hlv
  have hlam : lu * lv + 1 / 2 = (lu - 1 / 2) * lv + 1 / 2 * (lv + 1) := by ring
  rw [abs_le]
  constructor <;>
    linarith only [hda1, hda2, hdb1, hdb2, hdp1, hdp2, hdm1, hdm2, hab', hc', hPc, hsU1, hsU2,
      hsV1, hsV2, hpr1, hpr2, hlv1, hlv2, hlam, hpVc2, hδ2, hδ0, hδ1, sq_nonneg ‖F.projV c‖]

end PencilBound

open PencilBound

/-- **Lemma 5.4** (paper, Lemma 5.4 with (5.5)). Under the standing hypotheses, at a
unit maximizer with a frame satisfying the splitting specification and the block bounds, the
compressed pencil satisfies `q = dim V ≥ 2`, `|‖P(v)u‖² − ‖v‖²‖u‖²| ≤ 5δ‖v‖²‖u‖²`, and
`Σᵢ ⟪P(vᵢ)u, u⟫² > 2/3` for every orthonormal basis `(vᵢ)` of `V` and unit `u ∈ U`.
The case `q = 1` is excluded by the preconnectedness of the unit sphere of `U` and the trace
bound `‖h(T)‖ < n/3` of Lemma 5.2. -/
theorem pencilRule : PencilRule := by
  intro E _ _ _ T δ e F hS hmax hsp hB
  have he : ‖e‖ = 1 := hmax.1
  have hδ0 : 0 ≤ δ := (deviation_nonneg T).trans hS.2.2.1
  have hδ1 : δ ≤ 1 / 14 := hS.2.2.2
  -- The second estimate.
  have hsum : ∀ (ι : Type) [Fintype ι] (b : OrthonormalBasis ι ℝ F.V) (u : F.U), ‖u‖ = 1 →
      2 / 3 < ∑ i, ⟪F.pencil (b i) u, u⟫ ^ 2 := by
    intro ι _ b u hu1
    rw [sum_sq_inner_pencil F b u]
    have := norm_projV_squareMap_sq_gt F hS hsp hB he u.2 hu1
    linarith
  -- Dimension count and a unit vector of `U`.
  have hdim := F.finrank_add_finrank_add_one (e := e) (by rw [← norm_ne_zero_iff, he]; norm_num)
  have hn4 : 4 ≤ finrank ℝ E := hS.1
  have hp0 : 0 < finrank ℝ F.U := hsp.2.2.2.2.2.2.2.2.2.2
  have htr : ‖T.trVector‖ < finrank ℝ E / 3 := hsp.2.2.2.2.2.2.2.2.2.1
  set bU := stdOrthonormalBasis ℝ F.U
  have hbU1 : ∀ i, ‖(bU i : E)‖ = 1 := fun i => bU.orthonormal.1 i
  set u₀ : F.U := bU ⟨0, hp0⟩
  have hq : 2 ≤ finrank ℝ F.V := by
    by_contra hq
    push Not at hq
    interval_cases hq' : finrank ℝ F.V
    · -- `q = 0`: the `V` component of `T(u₀,u₀)` would vanish.
      have hbot : F.V = ⊥ := Submodule.finrank_eq_zero.1 hq'
      have h := norm_projV_squareMap_sq_gt F hS hsp hB he u₀.2 (hbU1 _)
      have h0 : F.projV (T.squareMap u₀) = 0 := by
        have := F.projV_mem (T.squareMap u₀)
        rw [hbot] at this
        exact (Submodule.mem_bot ℝ).1 this
      rw [h0, norm_zero] at h
      norm_num at h
    · -- `q = 1`.
      set bV := (stdOrthonormalBasis ℝ F.V).reindex (finCongr hq')
      set v₀ : E := (bV 0 : E)
      have hv₀ : v₀ ∈ F.V := (bV 0).2
      have hv₀1 : ‖v₀‖ = 1 := bV.orthonormal.1 0
      -- For unit `u ∈ U`, `T(u,u,v₀)² > 0.5184`.
      have hG : ∀ x : E, x ∈ F.U → ‖x‖ = 1 → 324 / 625 < T.apply x x v₀ ^ 2 := by
        intro x hx hx1
        have h := norm_projV_squareMap_sq_gt F hS hsp hB he hx hx1
        rw [show F.projV = F.V.starProjection from rfl,
          ← sum_sq_inner_eq_norm_starProjection_sq F.V bV, Fin.sum_univ_one,
          real_inner_comm] at h
        exact h
      -- The unit sphere of `U` is preconnected.
      have hrank : 1 < Module.rank ℝ F.U := by
        rw [← Module.finrank_eq_rank]
        exact_mod_cast (by omega : 1 < finrank ℝ F.U)
      have hconn := isPreconnected_sphere hrank (0 : F.U) 1
      let g : F.U → ℝ := fun x => T.apply x x v₀
      have hgc : Continuous g := by
        have : g = (fun z : E => ⟪T.squareMap z, v₀⟫) ∘ (Subtype.val : F.U → E) := rfl
        rw [this]
        exact ((continuous_squareMap T).inner continuous_const).comp continuous_subtype_val
      have hgne : ∀ x ∈ sphere (0 : F.U) 1, 324 / 625 < g x ^ 2 := fun x hx =>
        hG x x.2 (by simpa using hx)
      have hu₀s : u₀ ∈ sphere (0 : F.U) 1 := by simpa using hbU1 ⟨0, hp0⟩
      -- Choose the sign of `v` so that `T(u,u,v) > 0.72` on the whole unit sphere of `U`.
      obtain ⟨s, hs1, hspos⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ x ∈ sphere (0 : F.U) 1, 0 < s * g x := by
        rcases lt_or_gt_of_ne (show g u₀ ≠ 0 by
            intro h0; have := hgne u₀ hu₀s; rw [h0] at this; norm_num at this) with hneg | hpos
        · refine ⟨-1, by norm_num, fun x hx => ?_⟩
          by_contra hle
          push Not at hle
          have hx0 : 0 ≤ g x := by linarith
          obtain ⟨y, hy, hy0⟩ := hconn.intermediate_value hu₀s hx hgc.continuousOn
            ⟨hneg.le, hx0⟩
          have := hgne y hy
          rw [hy0] at this; norm_num at this
        · refine ⟨1, by norm_num, fun x hx => ?_⟩
          by_contra hle
          push Not at hle
          have hx0 : g x ≤ 0 := by linarith
          obtain ⟨y, hy, hy0⟩ := hconn.intermediate_value hx hu₀s hgc.continuousOn
            ⟨hx0, hpos.le⟩
          have := hgne y hy
          rw [hy0] at this; norm_num at this
      set v₁ : E := s • v₀
      have hv₁ : v₁ ∈ F.V := F.V.smul_mem s hv₀
      have hv₁1 : ‖v₁‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hs1, hv₀1, one_mul]
      have hlow : ∀ i, 18 / 25 < T.apply (bU i) (bU i) v₁ := by
        intro i
        have hxs : bU i ∈ sphere (0 : F.U) 1 := by simp
        have h1 := hspos _ hxs
        have h2 := hgne _ hxs
        have hval : T.apply (bU i) (bU i) v₁ = s * g (bU i) := by
          simp only [v₁, g, apply_smul₃]
        rw [hval]
        have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs1]; norm_num
        have : (s * g (bU i)) ^ 2 = g (bU i) ^ 2 := by rw [mul_pow, hs2, one_mul]
        nlinarith
      -- The trace `⟪h(T), v₁⟫ = tr T(v₁,·)` along `ℝe ⊕ U ⊕ V`.
      have hid : T.L v₁ = (innerₛₗ ℝ e).smulRight (T.L v₁ e) +
          T.L v₁ ∘ₗ (F.U.starProjection : E →ₗ[ℝ] E) +
          T.L v₁ ∘ₗ (F.V.starProjection : E →ₗ[ℝ] E) := by
        ext x
        conv_lhs => rw [F.decomposition he x]
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
          innerₛₗ_apply_apply, ContinuousLinearMap.coe_coe, map_add, map_smul]
        rfl
      have htrace : ⟪T.trVector, v₁⟫ =
          ⟪e, T.L v₁ e⟫ + ∑ i, ⟪(bU i : E), T.L v₁ (bU i)⟫ +
            ∑ j, ⟪(bV j : E), T.L v₁ (bV j)⟫ := by
        rw [trVector, inner_riesz, LinearMap.comp_apply]
        conv_lhs => rw [hid]
        rw [map_add, map_add,
          LinearMap.trace_smulRight, trace_comp_starProjection F.U bU,
          trace_comp_starProjection F.V bV, innerₛₗ_apply_apply]
      have he0 : ⟪e, T.L v₁ e⟫ = 0 := by
        rw [real_inner_comm]
        change T.apply v₁ e e = 0
        rw [T.apply_swap₁₂, T.apply_swap₂₃, T.apply_swap₁₂]
        change ⟪T.squareMap e, v₁⟫ = 0
        rw [hsp.1, real_inner_smul_left, F.inner_e_of_mem_V hv₁, mul_zero]
      have hUsum : (finrank ℝ F.U : ℝ) * (18 / 25) ≤
          ∑ i, ⟪(bU i : E), T.L v₁ (bU i)⟫ := by
        have : ∀ i ∈ Finset.univ, (18 / 25 : ℝ) ≤ ⟪(bU i : E), T.L v₁ (bU i)⟫ := by
          intro i _
          rw [real_inner_comm]
          change (18 / 25 : ℝ) ≤ T.apply v₁ (bU i) (bU i)
          rw [T.apply_swap₁₂, T.apply_swap₂₃]
          exact (hlow i).le
        have h := Finset.sum_le_sum this
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm] using h
      have hVsum : -(11 / 10 * δ) ≤ ∑ j, ⟪(bV j : E), T.L v₁ (bV j)⟫ := by
        rw [Fin.sum_univ_one, real_inner_comm]
        change -(11 / 10 * δ) ≤ T.apply v₁ (bV 0) (bV 0)
        have h := hB.2.2 v₁ hv₁ (bV 0) (bV 0).2 (bV 0) (bV 0).2
        rw [hv₁1, hv₀1] at h
        have : |T.apply v₁ (bV 0) (bV 0)| ≤ 11 / 10 * δ := by simpa using h
        linarith [(abs_le.1 this).1]
      have hle : ⟪T.trVector, v₁⟫ ≤ ‖T.trVector‖ := by
        have := real_inner_le_norm T.trVector v₁
        rwa [hv₁1, mul_one] at this
      have hpn : (finrank ℝ F.U : ℝ) + 2 = finrank ℝ E := by
        have : finrank ℝ F.U + 2 = finrank ℝ E := by omega
        exact_mod_cast this
      have hp2 : (2 : ℝ) ≤ finrank ℝ F.U := by exact_mod_cast (by omega : 2 ≤ finrank ℝ F.U)
      rw [htrace, he0] at hle
      linarith
  refine ⟨hq, ?_, hsum⟩
  -- The first estimate, by homogeneity from unit vectors.
  intro v u
  by_cases hv0 : v = 0
  · simp [hv0]
  by_cases hu0 : u = 0
  · simp [hu0]
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  set v' : F.V := ‖v‖⁻¹ • v
  set u' : F.U := ‖u‖⁻¹ • u
  have hv'1 : ‖v'‖ = 1 := norm_smul_inv_norm hv0
  have hu'1 : ‖u'‖ = 1 := norm_smul_inv_norm hu0
  have hunit := abs_norm_pencil_sq_sub_one_le F hS hsp hB he v' u' hv'1 hu'1
  have hscale : F.pencil v u = (‖v‖ * ‖u‖) • F.pencil v' u' := by
    have hv' : ‖v‖ • v' = v := by
      simp only [v', smul_smul, mul_inv_cancel₀ hnv, one_smul]
    have hu' : ‖u‖ • u' = u := by
      simp only [u', smul_smul, mul_inv_cancel₀ hnu, one_smul]
    calc F.pencil v u = F.pencil (‖v‖ • v') (‖u‖ • u') := by rw [hv', hu']
      _ = (‖v‖ * ‖u‖) • F.pencil v' u' := by
        simp only [map_smul, LinearMap.smul_apply, smul_smul]
        rw [mul_comm ‖u‖]
  have hnorm : ‖F.pencil v u‖ ^ 2 = ‖v‖ ^ 2 * ‖u‖ ^ 2 * ‖F.pencil v' u'‖ ^ 2 := by
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  rw [hnorm]
  have hk : 0 ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 := by positivity
  calc |‖v‖ ^ 2 * ‖u‖ ^ 2 * ‖F.pencil v' u'‖ ^ 2 - ‖v‖ ^ 2 * ‖u‖ ^ 2|
      = ‖v‖ ^ 2 * ‖u‖ ^ 2 * |‖F.pencil v' u'‖ ^ 2 - 1| := by
        rw [← abs_of_nonneg hk, ← abs_mul, abs_of_nonneg hk]; ring_nf
    _ ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 * (5 * δ) := mul_le_mul_of_nonneg_left hunit hk
    _ = 5 * δ * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by ring

end

end CubicRigidity
