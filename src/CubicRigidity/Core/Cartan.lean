module

public import ThirteenPlanes.Peirce.SlotRealModel
public import ThirteenPlanes.Peirce.SlotQuaternionModel
public import ThirteenPlanes.Peirce.SlotNativeModel
public import ThirteenPlanes.Quaternionic.Capacity

/-!
# The Cartan orbit and the Cartan cone

Élie Cartan's isoparametric cubics (Cartan 1939, Part I, §I) are the cubics
`f(X) = √6 · Re tr X³` on the traceless Hermitian `3 × 3` matrices over `𝔽 = ℝ, ℂ, ℍ, 𝕆`
(the octonionic case with the Jordan product), with the trace metric `⟪X, Y⟫ = Re tr(XY)`. Their
dimensions are `n = 5, 8, 14, 26`. In this normalization `‖C(x,x)‖ = ‖x‖²` and `‖C‖²_F = N`.

The four model cubics are those of the package cartan-cubic-planes:
`realCartanCubic`, `complexCartanCubic`, `quaternionCartanCubic` and `nativeCartanCubic`, each
equal to `√6` times the trace cube on its model space with the trace metric
(`realCartanCubic_diagonal`, `complexCartanCubic_diagonal`, `quaternionCartanCubic_diagonal`,
`nativeCartanCubic_apply`). They carry the paper's normalization already: the rescaling factor
is `1`.

* `allowed n`: `n ∈ {5, 8, 14, 26}`;
* `orbit V` (paper `𝒪_n`, Definition 2.2): the pullbacks of the four model cubics by linear
  isometry equivalences from `V`;
* `cone V` (paper `𝒞_n`): `{0} ∪ ℝ · orbit V`.

Main results: `orbit V` is nonempty iff `allowed (finrank ℝ V)`; `orbit` and `cone` are
invariant under linear isometry equivalences; `0 ∈ cone V`; the cone is closed under scaling.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.Peirce

/-- The four Cartan dimensions `n ∈ {5, 8, 14, 26}`. -/
def allowed (n : ℕ) : Prop := n = 5 ∨ n = 8 ∨ n = 14 ∨ n = 26

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The unit-scale Cartan orbit `𝒪_n` (paper, Definition 2.2): the cubics on `V` obtained
from one of Cartan's four model cubics `√6 · Re tr X³` (over `ℝ, ℂ, ℍ, 𝕆`) by a linear isometry
equivalence of `V` onto the model space with its trace metric. Empty unless
`finrank ℝ V ∈ {5, 8, 14, 26}`. -/
def orbit : Set (SymmetricCubic V) :=
  {C | (∃ I : V ≃ₗᵢ[ℝ] RealTracelessSymmetric3, C = realCartanCubic.pullback I.toLinearMap) ∨
    (∃ I : V ≃ₗᵢ[ℝ] TracelessHermitian3, C = complexCartanCubic.pullback I.toLinearMap) ∨
    (∃ I : V ≃ₗᵢ[ℝ] QuaternionicMUB.TracelessHilbert,
      C = quaternionCartanCubic.pullback I.toLinearMap) ∨
    (∃ I : V ≃ₗᵢ[ℝ] NativeTraceless, C = nativeCartanCubic.pullback I.toLinearMap)}

/-- The Cartan cone `𝒞_n = {0} ∪ {c • C | c ∈ ℝ, C ∈ 𝒪_n}` (paper, Definition 2.2). It
contains its vertex even when the orbit is empty. -/
def cone : Set (SymmetricCubic V) :=
  {T | T = 0 ∨ ∃ (c : ℝ) (C : SymmetricCubic V), C ∈ orbit V ∧ T = c • C}

variable {V}

/-! ### Dimensions of the model spaces -/

theorem finrank_realModel : Module.finrank ℝ RealTracelessSymmetric3 = 5 := by
  rw [← realCartanEquiv.finrank_eq]
  norm_num [Module.finrank_prod]

theorem finrank_complexModel : Module.finrank ℝ TracelessHermitian3 = 8 := by
  rw [← complexCartanEquiv.finrank_eq]
  norm_num [Module.finrank_prod, Complex.finrank_real_complex]

theorem finrank_quaternionModel : Module.finrank ℝ QuaternionicMUB.TracelessHilbert = 14 :=
  QuaternionicMUB.finrank_TracelessHilbert

theorem finrank_nativeModel : Module.finrank ℝ NativeTraceless = 26 :=
  nativeTraceless_finrank

/-! ### Nonemptiness of the orbit -/

/-- A linear isometry equivalence between two finite-dimensional real inner product spaces of the
same dimension (built from orthonormal bases). -/
def isometryOfFinrankEq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (h : Module.finrank ℝ V = Module.finrank ℝ W) : V ≃ₗᵢ[ℝ] W :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr.trans (stdOrthonormalBasis ℝ W).repr.symm

/-- Every element of the orbit lives in a Cartan dimension. -/
theorem allowed_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    allowed (Module.finrank ℝ V) := by
  rcases hC with ⟨I, -⟩ | ⟨I, -⟩ | ⟨I, -⟩ | ⟨I, -⟩
  · exact Or.inl (I.toLinearEquiv.finrank_eq.trans finrank_realModel)
  · exact Or.inr (Or.inl (I.toLinearEquiv.finrank_eq.trans finrank_complexModel))
  · exact Or.inr (Or.inr (Or.inl (I.toLinearEquiv.finrank_eq.trans finrank_quaternionModel)))
  · exact Or.inr (Or.inr (Or.inr (I.toLinearEquiv.finrank_eq.trans finrank_nativeModel)))

/-- The orbit is nonempty exactly in the four Cartan dimensions. -/
theorem orbit_nonempty_iff : (orbit V).Nonempty ↔ allowed (Module.finrank ℝ V) := by
  refine ⟨fun ⟨C, hC⟩ => allowed_of_mem_orbit hC, fun h => ?_⟩
  rcases h with h | h | h | h
  · exact ⟨_, Or.inl ⟨isometryOfFinrankEq (W := RealTracelessSymmetric3) (h.trans finrank_realModel.symm), rfl⟩⟩
  · exact ⟨_, Or.inr (Or.inl ⟨isometryOfFinrankEq (W := TracelessHermitian3) (h.trans finrank_complexModel.symm), rfl⟩)⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl
      ⟨isometryOfFinrankEq (W := QuaternionicMUB.TracelessHilbert) (h.trans finrank_quaternionModel.symm), rfl⟩))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr
      ⟨isometryOfFinrankEq (W := NativeTraceless) (h.trans finrank_nativeModel.symm), rfl⟩))⟩

/-! ### Invariance under isometries -/

section Isometry

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Pulling back twice is pulling back along the composite. -/
theorem pullback_pullback {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (M : SymmetricCubic Q) (I : V ≃ₗᵢ[ℝ] Q) (J : W ≃ₗᵢ[ℝ] V) :
    (M.pullback I.toLinearMap).pullback J.toLinearMap = M.pullback (J.trans I).toLinearMap := by
  apply SymmetricCubic.ext
  intro x y z
  simp only [pullback_apply]
  rfl

omit [FiniteDimensional ℝ V] in
theorem pullback_smul_cubic (c : ℝ) (T : SymmetricCubic V) (J : W ≃ₗᵢ[ℝ] V) :
    (c • T).pullback J.toLinearMap = c • T.pullback J.toLinearMap := by
  apply SymmetricCubic.ext
  intro x y z
  simp only [pullback_apply, apply_smul]

omit [FiniteDimensional ℝ V] in
theorem pullback_zero (J : W ≃ₗᵢ[ℝ] V) : (0 : SymmetricCubic V).pullback J.toLinearMap = 0 := by
  apply SymmetricCubic.ext
  intro x y z
  simp only [pullback_apply, apply_zero]

/-- The orbit is carried to the orbit by pullback along a linear isometry equivalence. -/
theorem pullback_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) (J : W ≃ₗᵢ[ℝ] V) :
    C.pullback J.toLinearMap ∈ orbit W := by
  rcases hC with ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩
  · exact Or.inl ⟨J.trans I, pullback_pullback _ _ _⟩
  · exact Or.inr (Or.inl ⟨J.trans I, pullback_pullback _ _ _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨J.trans I, pullback_pullback _ _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨J.trans I, pullback_pullback _ _ _⟩))

/-- Membership in the orbit is invariant under pullback along a linear isometry equivalence. -/
theorem pullback_mem_orbit_iff (C : SymmetricCubic V) (J : W ≃ₗᵢ[ℝ] V) :
    C.pullback J.toLinearMap ∈ orbit W ↔ C ∈ orbit V := by
  refine ⟨fun h => ?_, fun h => pullback_mem_orbit h J⟩
  have h' := pullback_mem_orbit h J.symm
  have hid : (C.pullback J.toLinearMap).pullback J.symm.toLinearMap = C := by
    apply SymmetricCubic.ext
    intro x y z
    simp
  rwa [hid] at h'

/-- The cone is carried to the cone by pullback along a linear isometry equivalence. -/
theorem pullback_mem_cone {T : SymmetricCubic V} (hT : T ∈ cone V) (J : W ≃ₗᵢ[ℝ] V) :
    T.pullback J.toLinearMap ∈ cone W := by
  rcases hT with rfl | ⟨c, C, hC, rfl⟩
  · exact Or.inl (pullback_zero J)
  · exact Or.inr ⟨c, C.pullback J.toLinearMap, pullback_mem_orbit hC J, pullback_smul_cubic c C J⟩

end Isometry

/-! ### The cone -/

theorem zero_mem_cone : (0 : SymmetricCubic V) ∈ cone V := Or.inl rfl

theorem orbit_subset_cone : orbit V ⊆ cone V :=
  fun C hC => Or.inr ⟨1, C, hC, (one_smul ℝ C).symm⟩

theorem smul_mem_cone_of_mem_orbit (c : ℝ) {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    c • C ∈ cone V := Or.inr ⟨c, C, hC, rfl⟩

/-- The cone is closed under scaling. -/
theorem smul_mem_cone (c : ℝ) {T : SymmetricCubic V} (hT : T ∈ cone V) : c • T ∈ cone V := by
  rcases hT with rfl | ⟨d, C, hC, rfl⟩
  · rw [smul_zero]; exact zero_mem_cone
  · rw [smul_smul]; exact smul_mem_cone_of_mem_orbit _ hC

end

end CubicRigidity
