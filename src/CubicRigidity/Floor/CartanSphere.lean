module

public import ThirteenPlanes.Peirce.CartanIdentification
public import ThirteenPlanes.Peirce.UnitIdempotent
public import ThirteenPlanes.Peirce.CartanModelConditions
public import ThirteenPlanes.ClosedBlocks.Transport
public import ThirteenPlanes.FourPlanes
public import ThirteenPlanes.NativeFramesCarrier
public import ThirteenPlanes.Quaternionic.NativeTraceModel
public import ThirteenPlanes.SphereMoments.Energy
public import ThirteenPlanes.CubicMetric

/-!
# The four Cartan cubics: vector square, harmonicity, norm and classification

Élie Cartan's four isoparametric cubics are the polynomials `f(x) = √6 · Re tr(X³)` on the
trace-free Hermitian `3 × 3` matrices over `ℝ, ℂ, ℍ` and the octonions, in the trace metric.
The package cartan-cubic-planes realizes them as `ThirteenPlanes.Peirce.realCartanCubic`,
`complexCartanCubic`, `quaternionCartanCubic` and `nativeCartanCubic`, each already with the
factor `√6`; their normalization therefore agrees with the paper's (the conversion factor is `1`).

## Main results

* `CubicRigidity.realCartan_norm_squareMap` and its three companions: `‖C(x,x)‖ = ‖x‖²`
  (paper Lemma 3.2).
* `CubicRigidity.realCartan_traceFree` and companions: the trace vector vanishes.
* `CubicRigidity.realCartan_norm_sq` and companions: `‖C‖² = n(n+2)/2`, `n = 5, 8, 14, 26`.
* `CubicRigidity.realCartan_pullback` and companions: all of the above for the pullback of a
  model by a linear isometry equivalence.
* `CubicRigidity.eikonal_traceFree_classification` (paper Theorem 2.3): a trace-free cubic
  with `‖T(x,x)‖² = ‖x‖⁴` in dimension at least three is the pullback of one of the four models.

## Method

Harmonicity is proved once for every cubic with Cartan's normal form in marked coordinates
`(α, β, u, p, q)` (`traceFree_of_cartanNormalForm`): in the orthonormal basis adapted to these
coordinates the trace of `C(x, ·)` is a sum of explicit coefficients which cancel. The vector
square of the real model is checked in the same basis; the other three come from the square laws
of the package. The norm follows from the sphere mean of `‖C(x,x)‖²`
(`ThirteenPlanes.sphereAverage_norm_squareMap_sq`) without coordinates. The classification is
`ThirteenPlanes.Peirce.harmonicRoundCubic_identification` applied at a unit idempotent.

## References

* É. Cartan, Sur des familles remarquables d'hypersurfaces isoparamétriques dans les espaces
  sphériques, Math. Z. 45 (1939), Part I §I (17), Part II §§VIII–IX.
* V. G. Tkachev, A generalization of Cartan's theorem on isoparametric cubics,
  Proc. Amer. Math. Soc. 138 (2010), Theorem 1.1.
-/

open scoped RealInnerProductSpace BigOperators

@[expose] public section

namespace CubicRigidity

open ThirteenPlanes ThirteenPlanes.Peirce

noncomputable section

/-! ### Invariance under linear isometry equivalences -/

section Pullback

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- The vector square of a pulled-back cubic is the pulled-back vector square. -/
theorem cartan_squareMap_pullback (g : SymmetricCubic W) (I : V ≃ₗᵢ[ℝ] W) (x : V) :
    I ((g.pullback I.toLinearMap).squareMap x) = g.squareMap (I x) :=
  pullback_intertwines_product I rfl x x

omit [FiniteDimensional ℝ W] in
/-- The norm of the vector square is invariant under pullback by a linear isometry equivalence. -/
theorem cartan_norm_squareMap_pullback (g : SymmetricCubic W) (I : V ≃ₗᵢ[ℝ] W) (x : V) :
    ‖(g.pullback I.toLinearMap).squareMap x‖ = ‖g.squareMap (I x)‖ := by
  rw [← cartan_squareMap_pullback g I x, I.norm_map]

omit [FiniteDimensional ℝ W] in
/-- The vector-square identity `‖C(x,x)‖ = ‖x‖²` is invariant under pullback by a linear
isometry equivalence. -/
theorem norm_squareMap_pullback_iff (g : SymmetricCubic W) (I : V ≃ₗᵢ[ℝ] W) :
    (∀ x : V, ‖(g.pullback I.toLinearMap).squareMap x‖ = ‖x‖ ^ 2) ↔
      ∀ y : W, ‖g.squareMap y‖ = ‖y‖ ^ 2 := by
  constructor
  · intro hx y
    obtain ⟨x, rfl⟩ := I.surjective y
    rw [← cartan_norm_squareMap_pullback, hx, I.norm_map]
  · intro hy x
    rw [cartan_norm_squareMap_pullback, hy, I.norm_map]

omit [FiniteDimensional ℝ W] in
/-- Harmonicity (zero trace vector) is invariant under pullback by a linear isometry
equivalence. -/
theorem traceFree_pullback_iff (g : SymmetricCubic W) (I : V ≃ₗᵢ[ℝ] W) :
    (g.pullback I.toLinearMap).TraceFree ↔ g.TraceFree :=
  RoundCubics.traceFree_pullback_iff g I

/-- The Frobenius norm of a cubic is invariant under pullback by a linear isometry
equivalence. -/
theorem cartan_norm_pullback (g : SymmetricCubic W) (I : V ≃ₗᵢ[ℝ] W) :
    ‖g.pullback I.toLinearMap‖ = ‖g‖ := by
  -- Compute both coefficient pairings in a basis of `V` and its image under `I`.
  let b := stdOrthonormalBasis ℝ V
  have hpair : (g.pullback I.toLinearMap).tensorPairing (g.pullback I.toLinearMap) =
      g.tensorPairing g := by
    rw [SymmetricCubic.tensorPairing_eq_sum b, SymmetricCubic.tensorPairing_eq_sum (b.map I)]
    simp [SymmetricCubic.coefficient]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, SymmetricCubic.inner_eq_tensorPairing,
    SymmetricCubic.inner_eq_tensorPairing, hpair]

end Pullback

/-! ### The norm of a harmonic cubic with the vector-square identity -/

section Norm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Norm of a harmonic eikonal cubic.** If `T` has zero trace vector and `‖T(x,x)‖ = ‖x‖²`
for all `x`, then `‖T‖² = n(n+2)/2`, `n = dim V ≥ 1`: the sphere mean of `‖T(x,x)‖²` is `1`
and equals `2‖T‖²/(n(n+2))` for harmonic `T`. -/
theorem norm_sq_of_traceFree_of_norm_squareMap [Nontrivial V] (T : SymmetricCubic V)
    (hT : T.TraceFree) (hsq : ∀ x : V, ‖T.squareMap x‖ = ‖x‖ ^ 2) :
    ‖T‖ ^ 2 = (Module.finrank ℝ V * (Module.finrank ℝ V + 2) : ℝ) / 2 := by
  classical
  let e := stdOrthonormalBasis ℝ V
  have hmean := sphereAverage_norm_squareMap_sq e T
  -- On the unit sphere the squared length `‖T(x,x)‖²` is identically one.
  have hone : sphereAverage (fun x : V => ‖T.squareMap x‖ ^ 2) = 1 := by
    rw [sphereAverage_congr_sphere (g := fun _ : V => (1 : ℝ)) (fun x hx => by
      rw [hsq, hx]; norm_num), sphereAverage_const]
  -- The trace vector vanishes.
  have hzero : T.traceNormSq e = 0 := by
    simp [SymmetricCubic.traceNormSq, hT _]
  rw [hone, hzero, zero_add] at hmean
  have hn : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast Module.finrank_pos
  have hd : (0 : ℝ) < Module.finrank ℝ V * (Module.finrank ℝ V + 2) := by positivity
  rw [← real_inner_self_eq_norm_sq, SymmetricCubic.inner_eq_tensorPairing]
  rw [eq_div_iff hd.ne'] at hmean
  linarith

end Norm

/-! ### Harmonicity from Cartan's normal form -/

section NormalForm

variable {V K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

/-- The marked coordinate vectors adapted to an orthonormal basis `f` of the slot space `K`:
the two scalar axes, then `f` in each of the three slots. -/
def cartanFrame {ι : Type*} [Fintype ι] (f : OrthonormalBasis ι ℝ K) :
    Fin 2 ⊕ ι ⊕ ι ⊕ ι → CartanCoordinates K :=
  Sum.elim ![(1, 0, 0, 0, 0), (0, 1, 0, 0, 0)]
    (Sum.elim (fun i => (0, 0, f i, 0, 0))
      (Sum.elim (fun i => (0, 0, 0, f i, 0)) (fun i => (0, 0, 0, 0, f i))))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ K] in
/-- In marked coordinates with the direct-sum metric, the adapted basis vectors are orthonormal. -/
theorem orthonormal_cartanFrame {ι : Type*} [Fintype ι] (e : CartanCoordinates K ≃ₗ[ℝ] V)
    (hpair : ∀ x y : CartanCoordinates K,
      ⟪e x, e y⟫ = x.a * y.a + x.minusPair y + x.halfPair y)
    (f : OrthonormalBasis ι ℝ K) : Orthonormal ℝ (fun j => e (cartanFrame f j)) := by
  classical
  rw [orthonormal_iff_ite]
  have hf := orthonormal_iff_ite.mp f.orthonormal
  simp [Sum.forall, Fin.forall_fin_two, cartanFrame, hpair, hf, CartanCoordinates.a,
    CartanCoordinates.b, CartanCoordinates.first, CartanCoordinates.second,
    CartanCoordinates.third, CartanCoordinates.minusPair, CartanCoordinates.halfPair]

/-- The orthonormal basis of `V` given by the adapted basis of marked coordinates. -/
def cartanFrameBasis {ι : Type*} [Fintype ι] (e : CartanCoordinates K ≃ₗ[ℝ] V)
    (hpair : ∀ x y : CartanCoordinates K,
      ⟪e x, e y⟫ = x.a * y.a + x.minusPair y + x.halfPair y)
    (f : OrthonormalBasis ι ℝ K) : OrthonormalBasis (Fin 2 ⊕ ι ⊕ ι ⊕ ι) ℝ V :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_cartanFrame e hpair f) (by
    rw [← e.finrank_eq]
    simp [Module.finrank_prod, Module.finrank_eq_card_basis f.toBasis]
    ring)).toOrthonormalBasis (by
      simpa using orthonormal_cartanFrame e hpair f)

omit [FiniteDimensional ℝ V] in
@[simp] theorem cartanFrameBasis_apply {ι : Type*} [Fintype ι] (e : CartanCoordinates K ≃ₗ[ℝ] V)
    (hpair : ∀ x y : CartanCoordinates K,
      ⟪e x, e y⟫ = x.a * y.a + x.minusPair y + x.halfPair y)
    (f : OrthonormalBasis ι ℝ K) (j : Fin 2 ⊕ ι ⊕ ι ⊕ ι) :
    cartanFrameBasis e hpair f j = e (cartanFrame f j) := by
  simp [cartanFrameBasis]

omit [FiniteDimensional ℝ K] in
/-- **Harmonicity of Cartan's normal form.** A cubic whose diagonal in orthonormal marked
coordinates `(α, β, u, p, q) ∈ ℝ × ℝ × K³` is
`α³ − 3α(β² + ‖u‖²) + (3/2)α(‖p‖² + ‖q‖²) + (3√3/2)β(‖q‖² − ‖p‖²) + 3√3⟪φ(u,p), q⟫`
has zero trace vector: its Laplacian vanishes. (Cartan 1939, Part I §I.) -/
theorem traceFree_of_cartanNormalForm (h : SymmetricCubic V)
    (e : CartanCoordinates K ≃ₗ[ℝ] V) (φ : K →ₗ[ℝ] K →ₗ[ℝ] K)
    (he : ∀ (α β : ℝ) (u p q : K), ‖e (α, β, u, p, q)‖ ^ 2 =
      α ^ 2 + β ^ 2 + ‖u‖ ^ 2 + ‖p‖ ^ 2 + ‖q‖ ^ 2)
    (hpoly : ∀ (α β : ℝ) (u p q : K), let x := e (α, β, u, p, q)
      h.apply x x x = α ^ 3 - 3 * α * (β ^ 2 + ‖u‖ ^ 2) +
        (3 / 2 : ℝ) * α * (‖p‖ ^ 2 + ‖q‖ ^ 2) +
        (3 * Real.sqrt 3 / 2) * β * (‖q‖ ^ 2 - ‖p‖ ^ 2) +
        3 * Real.sqrt 3 * ⟪φ u p, q⟫) :
    h.TraceFree := by
  -- The slot space embeds in `V` as the first slot, so it is finite-dimensional.
  have : FiniteDimensional ℝ K := FiniteDimensional.of_injective
    (e.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ _ ∘ₗ LinearMap.inr ℝ ℝ _ ∘ₗ LinearMap.inl ℝ K (K × K))
    (e.injective.comp (LinearMap.inr_injective.comp
      (LinearMap.inr_injective.comp LinearMap.inl_injective)))
  have hC := cartanCoordinateConditions_of_normalForm h e φ he hpoly
  have htri := cartanCoordinateTriple_of_normalForm h e φ hpoly
  let f := stdOrthonormalBasis ℝ K
  let b := cartanFrameBasis e hC.pairing f
  intro x
  obtain ⟨t, rfl⟩ := e.surjective x
  -- The trace is the sum of the diagonal coefficients `C(x, b_j, b_j)` in the adapted basis.
  rw [SymmetricCubic.trace_eq_sum_inner b]
  have hterm (j : Fin 2 ⊕ Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ K) ⊕
      Fin (Module.finrank ℝ K)) :
      ⟪b j, h.L (e t) (b j)⟫ = cartanCoordinateTriple φ t (cartanFrame f j) (cartanFrame f j) := by
    rw [real_inner_comm, cartanFrameBasis_apply, ← htri]
    rfl
  simp only [hterm, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [cartanFrame, cartanCoordinateTriple, CartanCoordinates.a,
    CartanCoordinates.b, CartanCoordinates.first, CartanCoordinates.second,
    CartanCoordinates.third, CartanCoordinates.minusPair, CartanCoordinates.halfPair,
    CartanCoordinates.halfDifference]
  ring

end NormalForm

/-! ### The four models -/

/-- The real model space has dimension five. -/
theorem finrank_realTracelessSymmetric3 : Module.finrank ℝ RealTracelessSymmetric3 = 5 := by
  rw [← realCartanEquiv.finrank_eq]
  simp [Module.finrank_prod]

/-- The complex model space has dimension eight. -/
theorem finrank_tracelessHermitian3 : Module.finrank ℝ TracelessHermitian3 = 8 := by
  rw [← complexCartanEquiv.finrank_eq]
  norm_num [Module.finrank_prod, Complex.finrank_real_complex]

/-- The quaternionic model space has dimension fourteen. -/
theorem finrank_tracelessHilbert : Module.finrank ℝ QuaternionicMUB.TracelessHilbert = 14 :=
  QuaternionicMUB.finrank_TracelessHilbert

/-- The octonionic (Albert) model space has dimension twenty-six. -/
theorem finrank_nativeTraceless : Module.finrank ℝ NativeTraceless = 26 :=
  nativeTraceless_finrank

/-- Cartan's normal form of the real model, with the slot product `φ(u, p) = p u`. -/
theorem realCartan_normalForm (α β u p q : ℝ) :
    let x := realCartanEquiv (α, β, u, p, q)
    realCartanCubic.apply x x x = α ^ 3 - 3 * α * (β ^ 2 + ‖u‖ ^ 2) +
      (3 / 2 : ℝ) * α * (‖p‖ ^ 2 + ‖q‖ ^ 2) +
      (3 * Real.sqrt 3 / 2) * β * (‖q‖ ^ 2 - ‖p‖ ^ 2) +
      3 * Real.sqrt 3 * ⟪conjugateSlotProduct ℝ u p, q⟫ := by
  simpa only [conjugateSlotProduct_apply, star_trivial] using realCartanCubic_normalForm α β u p q

/-- A cubic of square law `‖g(x,x)‖² = ‖x‖⁴/6`, rescaled by `√6`, satisfies `‖C(x,x)‖ = ‖x‖²`. -/
theorem norm_squareMap_sqrt_six_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : SymmetricCubic V) (x : V) (hg : ‖g.squareMap x‖ ^ 2 = 1 / 6 * ‖x‖ ^ 4) :
    ‖(Real.sqrt 6 • g).squareMap x‖ = ‖x‖ ^ 2 := by
  rw [SymmetricCubic.squareMap_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 6),
    ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by norm_num), hg]
  ring

/-- Real Cartan cubic, paper Lemma 3.2: `‖C(x,x)‖ = ‖x‖²`. Checked in the
orthonormal basis of Cartan's marked coordinates. -/
theorem realCartan_norm_squareMap (x : RealTracelessSymmetric3) :
    ‖realCartanCubic.squareMap x‖ = ‖x‖ ^ 2 := by
  have hC := cartanCoordinateConditions_of_normalForm realCartanCubic realCartanEquiv
    (conjugateSlotProduct ℝ) realCartanField_norm_sq realCartan_normalForm
  have htri := cartanCoordinateTriple_of_normalForm realCartanCubic realCartanEquiv
    (conjugateSlotProduct ℝ) realCartan_normalForm
  let f := OrthonormalBasis.singleton (Fin 1) ℝ
  let b := cartanFrameBasis (K := ℝ) (V := RealTracelessSymmetric3) realCartanEquiv hC.pairing f
  obtain ⟨t, rfl⟩ := realCartanEquiv.surjective x
  have hterm (j : Fin 2 ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) :
      ⟪b j, realCartanCubic.squareMap (realCartanEquiv t)⟫ =
        cartanCoordinateTriple (conjugateSlotProduct ℝ) t t (cartanFrame f j) := by
    rw [real_inner_comm, cartanFrameBasis_apply, ← htri]
    rfl
  refine (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).1 ?_
  refine Eq.trans (b.sum_sq_inner_right (realCartanCubic.squareMap (realCartanEquiv t))).symm ?_
  simp only [hterm, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases t with ⟨α, β, u, p, q⟩
  rw [realCartanField_norm_sq]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [f, cartanFrame, cartanCoordinateTriple, conjugateSlotProduct_apply, CartanCoordinates.a,
    CartanCoordinates.b, CartanCoordinates.first, CartanCoordinates.second,
    CartanCoordinates.third, CartanCoordinates.minusPair, CartanCoordinates.halfPair,
    CartanCoordinates.halfDifference, sq_abs]
  ring_nf
  rw [h3]
  ring

/-- Complex Cartan cubic, paper Lemma 3.2: `‖C(x,x)‖ = ‖x‖²`. -/
theorem complexCartan_norm_squareMap (x : TracelessHermitian3) :
    ‖complexCartanCubic.squareMap x‖ = ‖x‖ ^ 2 := by
  refine norm_squareMap_sqrt_six_smul matrixEqualCubic x ?_
  rw [matrixEqualCubic_squareMap, TracelessHermitian3.square_norm_sq]
  ring

/-- Quaternionic Cartan cubic, paper Lemma 3.2: `‖C(x,x)‖ = ‖x‖²`. -/
theorem quaternionCartan_norm_squareMap (x : QuaternionicMUB.TracelessHilbert) :
    ‖quaternionCartanCubic.squareMap x‖ = ‖x‖ ^ 2 :=
  norm_squareMap_sqrt_six_smul _ x (QuaternionicMUB.quaternionTraceCubic_round.square_norm x)

/-- Octonionic Cartan cubic, paper Lemma 3.2: `‖C(x,x)‖ = ‖x‖²`. -/
theorem nativeCartan_norm_squareMap (x : NativeTraceless) :
    ‖nativeCartanCubic.squareMap x‖ = ‖x‖ ^ 2 := by
  refine norm_squareMap_sqrt_six_smul nativeEqualCubic x ?_
  rw [nativeEqualCubic_squareLaw x]
  ring

/-- Real Cartan cubic, paper Lemma 3.2: the trace vector vanishes. -/
theorem realCartan_traceFree : realCartanCubic.TraceFree :=
  traceFree_of_cartanNormalForm realCartanCubic realCartanEquiv (conjugateSlotProduct ℝ)
    realCartanField_norm_sq realCartan_normalForm

/-- Complex Cartan cubic, paper Lemma 3.2: the trace vector vanishes. -/
theorem complexCartan_traceFree : complexCartanCubic.TraceFree :=
  traceFree_of_cartanNormalForm complexCartanCubic complexCartanEquiv (conjugateSlotProduct ℂ)
    complexCartanField_norm_sq complexCartanCubic_normalForm

/-- Quaternionic Cartan cubic, paper Lemma 3.2: the trace vector vanishes. -/
theorem quaternionCartan_traceFree : quaternionCartanCubic.TraceFree :=
  traceFree_of_cartanNormalForm quaternionCartanCubic quaternionCartanEquiv
    (conjugateSlotProduct (Quaternion ℝ)) quaternionCartanField_norm_sq quaternionCartanCubic_normalForm

open scoped ThirteenPlanes.MarkedPlane.NativeOctonionEuclidean in
/-- Octonionic Cartan cubic, paper Lemma 3.2: the trace vector vanishes. -/
theorem nativeCartan_traceFree : nativeCartanCubic.TraceFree :=
  traceFree_of_cartanNormalForm nativeCartanCubic nativeCartanEquiv nativeConjugateSlotProduct
    nativeCartanField_norm_sq nativeCartanCubic_normalForm

/-- Real Cartan cubic, paper Lemma 3.2: `‖C‖² = n(n+2)/2` with `n = 5`. -/
theorem realCartan_norm_sq : ‖realCartanCubic‖ ^ 2 = 35 / 2 := by
  have : Nontrivial RealTracelessSymmetric3 :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_realTracelessSymmetric3]; norm_num)
  rw [norm_sq_of_traceFree_of_norm_squareMap _ realCartan_traceFree realCartan_norm_squareMap,
    finrank_realTracelessSymmetric3]
  norm_num

/-- Complex Cartan cubic, paper Lemma 3.2: `‖C‖² = n(n+2)/2` with `n = 8`. -/
theorem complexCartan_norm_sq : ‖complexCartanCubic‖ ^ 2 = 40 := by
  have : Nontrivial TracelessHermitian3 :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_tracelessHermitian3]; norm_num)
  rw [norm_sq_of_traceFree_of_norm_squareMap _ complexCartan_traceFree
    complexCartan_norm_squareMap, finrank_tracelessHermitian3]
  norm_num

/-- Quaternionic Cartan cubic, paper Lemma 3.2: `‖C‖² = n(n+2)/2` with `n = 14`. -/
theorem quaternionCartan_norm_sq : ‖quaternionCartanCubic‖ ^ 2 = 112 := by
  have : Nontrivial QuaternionicMUB.TracelessHilbert :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_tracelessHilbert]; norm_num)
  rw [norm_sq_of_traceFree_of_norm_squareMap _ quaternionCartan_traceFree
    quaternionCartan_norm_squareMap, finrank_tracelessHilbert]
  norm_num

/-- Octonionic Cartan cubic, paper Lemma 3.2: `‖C‖² = n(n+2)/2` with `n = 26`. -/
theorem nativeCartan_norm_sq : ‖nativeCartanCubic‖ ^ 2 = 364 := by
  have : Nontrivial NativeTraceless :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_nativeTraceless]; norm_num)
  rw [norm_sq_of_traceFree_of_norm_squareMap _ nativeCartan_traceFree
    nativeCartan_norm_squareMap, finrank_nativeTraceless]
  norm_num

/-! ### Pullbacks of the models -/

section Pullbacks

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Paper Lemma 3.2 for `C = C₅ ∘ I`, `I` a linear isometry onto the real model:
`‖C(x,x)‖ = ‖x‖²`, `h(C) = 0`, `‖C‖² = n(n+2)/2` and `n = 5`. -/
theorem realCartan_pullback (I : V ≃ₗᵢ[ℝ] RealTracelessSymmetric3) :
    (∀ x : V, ‖(realCartanCubic.pullback I.toLinearMap).squareMap x‖ = ‖x‖ ^ 2) ∧
      (realCartanCubic.pullback I.toLinearMap).TraceFree ∧
      ‖realCartanCubic.pullback I.toLinearMap‖ ^ 2 = 35 / 2 ∧
      Module.finrank ℝ V = 5 :=
  ⟨(norm_squareMap_pullback_iff realCartanCubic I).2 realCartan_norm_squareMap,
    (traceFree_pullback_iff realCartanCubic I).2 realCartan_traceFree,
    by rw [cartan_norm_pullback, realCartan_norm_sq],
    by rw [I.toLinearEquiv.finrank_eq, finrank_realTracelessSymmetric3]⟩

/-- Paper Lemma 3.2 for `C = C₈ ∘ I`, `I` a linear isometry onto the complex model:
`‖C(x,x)‖ = ‖x‖²`, `h(C) = 0`, `‖C‖² = n(n+2)/2` and `n = 8`. -/
theorem complexCartan_pullback (I : V ≃ₗᵢ[ℝ] TracelessHermitian3) :
    (∀ x : V, ‖(complexCartanCubic.pullback I.toLinearMap).squareMap x‖ = ‖x‖ ^ 2) ∧
      (complexCartanCubic.pullback I.toLinearMap).TraceFree ∧
      ‖complexCartanCubic.pullback I.toLinearMap‖ ^ 2 = 40 ∧
      Module.finrank ℝ V = 8 :=
  ⟨(norm_squareMap_pullback_iff complexCartanCubic I).2 complexCartan_norm_squareMap,
    (traceFree_pullback_iff complexCartanCubic I).2 complexCartan_traceFree,
    by rw [cartan_norm_pullback, complexCartan_norm_sq],
    by rw [I.toLinearEquiv.finrank_eq, finrank_tracelessHermitian3]⟩

/-- Paper Lemma 3.2 for `C = C₁₄ ∘ I`, `I` a linear isometry onto the quaternionic
model: `‖C(x,x)‖ = ‖x‖²`, `h(C) = 0`, `‖C‖² = n(n+2)/2` and `n = 14`. -/
theorem quaternionCartan_pullback (I : V ≃ₗᵢ[ℝ] QuaternionicMUB.TracelessHilbert) :
    (∀ x : V, ‖(quaternionCartanCubic.pullback I.toLinearMap).squareMap x‖ = ‖x‖ ^ 2) ∧
      (quaternionCartanCubic.pullback I.toLinearMap).TraceFree ∧
      ‖quaternionCartanCubic.pullback I.toLinearMap‖ ^ 2 = 112 ∧
      Module.finrank ℝ V = 14 :=
  ⟨(norm_squareMap_pullback_iff quaternionCartanCubic I).2 quaternionCartan_norm_squareMap,
    (traceFree_pullback_iff quaternionCartanCubic I).2 quaternionCartan_traceFree,
    by rw [cartan_norm_pullback, quaternionCartan_norm_sq],
    by rw [I.toLinearEquiv.finrank_eq, finrank_tracelessHilbert]⟩

/-- Paper Lemma 3.2 for `C = C₂₆ ∘ I`, `I` a linear isometry onto the octonionic
model: `‖C(x,x)‖ = ‖x‖²`, `h(C) = 0`, `‖C‖² = n(n+2)/2` and `n = 26`. -/
theorem nativeCartan_pullback (I : V ≃ₗᵢ[ℝ] NativeTraceless) :
    (∀ x : V, ‖(nativeCartanCubic.pullback I.toLinearMap).squareMap x‖ = ‖x‖ ^ 2) ∧
      (nativeCartanCubic.pullback I.toLinearMap).TraceFree ∧
      ‖nativeCartanCubic.pullback I.toLinearMap‖ ^ 2 = 364 ∧
      Module.finrank ℝ V = 26 :=
  ⟨(norm_squareMap_pullback_iff nativeCartanCubic I).2 nativeCartan_norm_squareMap,
    (traceFree_pullback_iff nativeCartanCubic I).2 nativeCartan_traceFree,
    by rw [cartan_norm_pullback, nativeCartan_norm_sq],
    by rw [I.toLinearEquiv.finrank_eq, finrank_nativeTraceless]⟩

/-! ### The classification -/

/-- **Cartan's classification of harmonic eikonal cubics** (paper Theorem 2.3; Cartan
1939, Part I §I (17) and Part II §§VIII–IX; Tkachev 2010, Theorem 1.1). On a real inner product
space of dimension `n ≥ 3`, a cubic `T` with zero trace vector and `‖T(x,x)‖² = ‖x‖⁴` for all `x`
is the pullback of the Cartan cubic of dimension `n` by a linear isometry equivalence, and
`n ∈ {5, 8, 14, 26}`. -/
theorem eikonal_traceFree_classification (hn : 3 ≤ Module.finrank ℝ V) (T : SymmetricCubic V)
    (hT : T.TraceFree) (hsq : ∀ x : V, ‖T.squareMap x‖ ^ 2 = ‖x‖ ^ 4) :
    (Module.finrank ℝ V = 5 ∧
        ∃ I : V ≃ₗᵢ[ℝ] RealTracelessSymmetric3, T = realCartanCubic.pullback I.toLinearMap) ∨
      (Module.finrank ℝ V = 8 ∧
        ∃ I : V ≃ₗᵢ[ℝ] TracelessHermitian3, T = complexCartanCubic.pullback I.toLinearMap) ∨
      (Module.finrank ℝ V = 14 ∧ ∃ I : V ≃ₗᵢ[ℝ] QuaternionicMUB.TracelessHilbert,
        T = quaternionCartanCubic.pullback I.toLinearMap) ∨
      (Module.finrank ℝ V = 26 ∧
        ∃ I : V ≃ₗᵢ[ℝ] NativeTraceless, T = nativeCartanCubic.pullback I.toLinearMap) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have round : IsRound T 1 := ⟨one_pos, fun x => by rw [hsq, one_mul]⟩
  -- A maximum of the cubic on the unit sphere is a unit idempotent; mark the cubic there.
  obtain ⟨a, ha⟩ := exists_unitIdempotent T round
  obtain ⟨hne, hdim, -, hcases⟩ := harmonicRoundCubic_identification round hT ha hn
  have : Nontrivial ↥(minusSpace T a) := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨b, hb⟩ := exists_norm_eq (minusSpace T a) zero_le_one
  rcases hcases b hb with ⟨hk, I, -, -, hI⟩ | ⟨hk, I, -, -, hI⟩ | ⟨hk, I, -, -, hI⟩ |
      ⟨hk, I, -, -, hI⟩
  · exact Or.inl ⟨by omega, I, hI⟩
  · exact Or.inr (Or.inl ⟨by omega, I, hI⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, I, hI⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, I, hI⟩))

end Pullbacks

end

end CubicRigidity
