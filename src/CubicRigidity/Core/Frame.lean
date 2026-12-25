module

public import ThirteenPlanes.CubicMetric
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The frame at a unit vector

Data for the rigidity section (paper, §5, Lemma 5.1, (5.3), (5.4)). For a cubic `T`
on a finite-dimensional real inner product space `E` and a vector `e` (a unit maximizer of the
cubic form in the applications), `A = T(e, ·)` is the slice at `e`. A `Frame T e` is a splitting, not a basis: an
orthogonal decomposition `e⊥ = U ⊕ V` into subspaces invariant under `A` (in the applications,
`U` is the spectral space of `A|e⊥` near `1/2` and `V` the one near `−1`).

* `slice T e = A = T(e, ·)` on `E`, and its restrictions `F.AU`, `F.AV` to `U`, `V`;
* `F.projU`, `F.projV`: the orthogonal projections of `E` onto `U`, `V`;
* `BlockBound T S₁ S₂ S₃ c`: the block `T_{S₁S₂S₃}` has `‖T_{S₁S₂S₃}‖_× ≤ c`, in the homogeneous
  form `|T(x,y,z)| ≤ c ‖x‖‖y‖‖z‖` for `x ∈ S₁, y ∈ S₂, z ∈ S₃` (paper, equation (5.3));
* `F.pencil : V →ₗ End U`, the pencil `P` with `⟪P(v)u, w⟫ = 2T(u,w,v)/√3` (paper,
  equation (5.4)), each `P(v)` symmetric.

Main results: orthogonality of `e`, `U`, `V`; the decomposition
`x = ⟪e,x⟫ e + projU x + projV x` for unit `e`; `dim U + dim V + 1 = dim E` for `e ≠ 0`; the
defining identity and symmetry of the pencil.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The slice `A = T(e, ·)` of a cubic at a vector `e`, a symmetric operator on `E`. -/
def slice (T : SymmetricCubic E) (e : E) : E →ₗ[ℝ] E := T.L e

theorem slice_apply (T : SymmetricCubic E) (e x : E) : slice T e x = T.L e x := rfl

theorem slice_isSymmetric (T : SymmetricCubic E) (e : E) : (slice T e).IsSymmetric :=
  T.L_isSymmetric e

/-- A frame at `e` for the cubic `T` (paper, §5 after Lemma 5.1): an orthogonal
decomposition `e⊥ = U ⊕ V` of the orthogonal complement of `e` into two subspaces, each invariant
under the slice `A = T(e, ·)`. In the applications `U` and `V` are the spectral spaces of `A|e⊥`
near `1/2` and near `−1`, of dimensions `p` and `q`. -/
structure Frame (T : SymmetricCubic E) (e : E) where
  /-- The subspace `U` (eigenvalues of `A` near `1/2`). -/
  U : Submodule ℝ E
  /-- The subspace `V` (eigenvalues of `A` near `−1`). -/
  V : Submodule ℝ E
  U_le : U ≤ (ℝ ∙ e)ᗮ
  V_le : V ≤ (ℝ ∙ e)ᗮ
  isOrtho : U ⟂ V
  sup_eq : U ⊔ V = (ℝ ∙ e)ᗮ
  mapsTo_U : ∀ u ∈ U, T.L e u ∈ U
  mapsTo_V : ∀ v ∈ V, T.L e v ∈ V

/-- The homogeneous block bound `‖T_{S₁S₂S₃}‖_× ≤ c`: `|T(x,y,z)| ≤ c ‖x‖‖y‖‖z‖` for
`x ∈ S₁`, `y ∈ S₂`, `z ∈ S₃` (paper, §5, (5.3)). -/
def BlockBound (T : SymmetricCubic E) (S₁ S₂ S₃ : Submodule ℝ E) (c : ℝ) : Prop :=
  ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃, |T.apply x y z| ≤ c * (‖x‖ * ‖y‖ * ‖z‖)

namespace Frame

variable {T : SymmetricCubic E} {e : E} (F : Frame T e)

/-- The restriction `A|_U` of the slice to `U`. -/
def AU : Module.End ℝ F.U := (slice T e).restrict F.mapsTo_U

/-- The restriction `A|_V` of the slice to `V`. -/
def AV : Module.End ℝ F.V := (slice T e).restrict F.mapsTo_V

theorem AU_apply (u : F.U) : (F.AU u : E) = T.L e u := rfl

theorem AV_apply (v : F.V) : (F.AV v : E) = T.L e v := rfl

/-! ### Orthogonality -/

theorem inner_e_of_mem_U {u : E} (hu : u ∈ F.U) : ⟪e, u⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (F.U_le hu)

theorem inner_e_of_mem_V {v : E} (hv : v ∈ F.V) : ⟪e, v⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (F.V_le hv)

theorem inner_of_mem_U_of_mem_V {u v : E} (hu : u ∈ F.U) (hv : v ∈ F.V) : ⟪u, v⟫ = 0 :=
  Submodule.isOrtho_iff_inner_eq.mp F.isOrtho u hu v hv

theorem e_mem_orthogonal_U : e ∈ F.Uᗮ := by
  rw [Submodule.mem_orthogonal']
  intro u hu
  exact F.inner_e_of_mem_U hu

theorem e_mem_orthogonal_V : e ∈ F.Vᗮ := by
  rw [Submodule.mem_orthogonal']
  intro v hv
  exact F.inner_e_of_mem_V hv

theorem V_le_orthogonal_U : F.V ≤ F.Uᗮ := Submodule.isOrtho_iff_le.mp F.isOrtho.symm

theorem U_le_orthogonal_V : F.U ≤ F.Vᗮ := Submodule.isOrtho_iff_le.mp F.isOrtho

variable [FiniteDimensional ℝ E]

/-- The orthogonal projection of `E` onto `U`, as an operator on `E`. -/
def projU : E →L[ℝ] E := F.U.starProjection

/-- The orthogonal projection of `E` onto `V`, as an operator on `E`. -/
def projV : E →L[ℝ] E := F.V.starProjection

theorem projU_mem (x : E) : F.projU x ∈ F.U := F.U.starProjection_apply_mem x

theorem projV_mem (x : E) : F.projV x ∈ F.V := F.V.starProjection_apply_mem x

theorem projU_e : F.projU e = 0 := F.U.starProjection_apply_eq_zero_iff.mpr F.e_mem_orthogonal_U

theorem projV_e : F.projV e = 0 := F.V.starProjection_apply_eq_zero_iff.mpr F.e_mem_orthogonal_V

theorem projU_of_mem_U {u : E} (hu : u ∈ F.U) : F.projU u = u :=
  Submodule.starProjection_eq_self_iff.mpr hu

theorem projV_of_mem_V {v : E} (hv : v ∈ F.V) : F.projV v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

theorem projU_of_mem_V {v : E} (hv : v ∈ F.V) : F.projU v = 0 :=
  F.U.starProjection_apply_eq_zero_iff.mpr (F.V_le_orthogonal_U hv)

theorem projV_of_mem_U {u : E} (hu : u ∈ F.U) : F.projV u = 0 :=
  F.V.starProjection_apply_eq_zero_iff.mpr (F.U_le_orthogonal_V hu)

/-- The decomposition `x = ⟪e,x⟫ e + projU x + projV x` of a vector along `ℝe ⊕ U ⊕ V`, for a
unit vector `e`. -/
theorem decomposition (he : ‖e‖ = 1) (x : E) : x = ⟪e, x⟫ • e + F.projU x + F.projV x := by
  set y := x - ⟪e, x⟫ • e with hy
  have hyperp : y ∈ (ℝ ∙ e)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hy, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  rw [← F.sup_eq, Submodule.mem_sup] at hyperp
  obtain ⟨u, hu, v, hv, huv⟩ := hyperp
  have hx : x = ⟪e, x⟫ • e + (u + v) := by rw [huv, hy]; abel
  have hU : F.projU x = u := by
    rw [hx, map_add, map_smul, F.projU_e, smul_zero, zero_add, map_add, F.projU_of_mem_U hu,
      F.projU_of_mem_V hv, add_zero]
  have hV : F.projV x = v := by
    rw [hx, map_add, map_smul, F.projV_e, smul_zero, zero_add, map_add, F.projV_of_mem_U hu,
      F.projV_of_mem_V hv, zero_add]
  rw [hU, hV, add_assoc, ← hx]

/-- Dimension count: `dim U + dim V + 1 = dim E` for `e ≠ 0` (so `p + q = n − 1`). -/
theorem finrank_add_finrank_add_one (he : e ≠ 0) :
    Module.finrank ℝ F.U + Module.finrank ℝ F.V + 1 = Module.finrank ℝ E := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq F.U F.V
  rw [F.isOrtho.disjoint.eq_bot, finrank_bot, add_zero, F.sup_eq] at hsup
  have hperp := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  rw [finrank_span_singleton he] at hperp
  omega

/-! ### The pencil of (5.4) -/

/-- The pencil `P : V → End U` of the mixed block `T_{UUV}` (paper, equation (5.4)):
`P(v)u = (2/√3) · proj_U T(v, u)`, so that `⟪P(v)u, w⟫ = 2T(u,w,v)/√3` for `u, w ∈ U`. -/
def pencil : F.V →ₗ[ℝ] Module.End ℝ F.U :=
  (2 / Real.sqrt 3 : ℝ) •
    ((LinearMap.llcomp ℝ F.U E F.U F.U.orthogonalProjectionOnto.toLinearMap) ∘ₗ
      (LinearMap.lcomp ℝ E F.U.subtype) ∘ₗ T.L ∘ₗ F.V.subtype)

theorem pencil_apply (v : F.V) (u : F.U) :
    F.pencil v u = (2 / Real.sqrt 3 : ℝ) • F.U.orthogonalProjectionOnto (T.L v u) := rfl

/-- The defining identity of the pencil: `⟪P(v)u, w⟫ = 2T(u,w,v)/√3` (paper, equation (5.4)). -/
theorem inner_pencil (v : F.V) (u w : F.U) :
    ⟪F.pencil v u, w⟫ = 2 * T.apply u w v / Real.sqrt 3 := by
  rw [pencil_apply, inner_smul_left, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have h : ⟪T.L (v : E) (u : E), (w : E)⟫ = T.apply u w v := by
    change T.apply v u w = T.apply u w v
    rw [T.apply_swap₁₂, T.apply_swap₂₃]
  rw [h]
  simp only [RCLike.conj_to_real]
  ring

/-- Each value `P(v)` of the pencil is a symmetric operator on `U`. -/
theorem pencil_isSymmetric (v : F.V) : (F.pencil v).IsSymmetric := by
  intro u w
  rw [F.inner_pencil, real_inner_comm, F.inner_pencil, T.apply_swap₁₂]

end Frame

end

end CubicRigidity
