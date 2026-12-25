module

public import CubicRigidity.Contracts.Rigidity
public import CubicRigidity.Tools.Banach
public import CubicRigidity.Tools.Blekherman
public import CubicRigidity.Floor.Mean
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Splitting at a maximum (Lemma 5.1, Lemma 5.2)

Under the standing hypotheses of §5 (`n ≥ 4`, `‖T‖² = N`, `δ(T) ≤ δ ≤ 1/14`), at every unit
maximizer `e` of `f_T` the slice `A = T(e,·)` preserves `e⊥` and splits it into an orthogonal
pair `U ⊕ V` of invariant subspaces on which `A` is within `1.26δ` of `1/2` and of `−1`; and the
trace vector satisfies `‖h(T)‖ ≤ √(n(n+2)δ) < n/3`, so that `U ≠ 0`.

## Main results

* `CubicRigidity.splitRule`: the statement `SplitRule` (Lemma 5.1 and Lemma 5.2).
* `CubicRigidity.Standing.tangent`: (5.1) in homogeneous form.
* `CubicRigidity.exists_frame_of_eigen`: the frame as the sign spaces of `A + 1/4` on `e⊥`.
* `CubicRigidity.eigen_cluster`: the scalar step from `|2λ² + aλ − 1| ≤ 3δ` to the clusters.

## Method

`T(e,e) = a e` comes from Banach's equality argument (`squareMap_eq_of_isMaxOn`) instead of a
Lagrange multiplier. The operator bound `‖2A² + aA − 1‖ ≤ 3δ` on `e⊥` follows from its quadratic
form by the spectral theorem. The trace bound is Lemma 3.1 (`Floor.Mean`). If `U = 0`, then
`tr A ≤ a − 0.91(n − 1)`, contradicting `|⟪h, e⟫| ≤ ‖h‖ < n/3`.

## References

* V. G. Tkachev (2010), on the cubic eikonal equation, Proposition 2.1 and §3, (3.1)–(3.8): the
  exact splitting at an idempotent, perturbed here (as cited in the paper, §5.1).
* S. Banach, *Über homogene Polynome in (L²)*, Studia Math. 7 (1938), §3, Hilfssatz 2.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

/-! ### Scalar estimates -/

/-- The value at a maximizer: from `a ≥ 0` and `|a² − 1| ≤ δ ≤ 1/14` one gets `a > 0` and
`|a − 1| ≤ 0.51 δ` (since `a + 1 ≥ 1 + √(13/14) > 1/0.51`). -/
theorem pos_and_abs_sub_one_le_of_abs_sq_sub_one_le {a δ : ℝ} (hδ : δ ≤ 1 / 14) (ha : 0 ≤ a)
    (h : |a ^ 2 - 1| ≤ δ) : 0 < a ∧ |a - 1| ≤ 51 / 100 * δ := by
  rw [abs_le] at h
  have ha1 : 961 / 1000 ≤ a := by nlinarith
  refine ⟨by linarith, ?_⟩
  rw [abs_le]
  constructor <;> nlinarith

/-- **Eigenvalue clusters** (paper, proof of Lemma 5.1). If `λ² ≤ 1 + δ`, `|a − 1| ≤ 0.51δ`,
`0 ≤ δ ≤ 1/14` and `|2λ² + aλ − 1| ≤ 3δ`, then `λ ≠ −1/4`, `(λ + 1/4)² ≥ 2/5`, and `λ` lies
within `1.26δ` of `1/2` if `λ > −1/4`, of `−1` if `λ < −1/4`. -/
theorem eigen_cluster {a δ l : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 14) (ha : |a - 1| ≤ 51 / 100 * δ)
    (hl : l ^ 2 ≤ 1 + δ) (h : |2 * l ^ 2 + a * l - 1| ≤ 3 * δ) :
    (-1 / 4 < l → |l - 1 / 2| ≤ 126 / 100 * δ) ∧ (l < -1 / 4 → |l + 1| ≤ 126 / 100 * δ) ∧
      2 / 5 ≤ (l + 1 / 4) ^ 2 := by
  rw [abs_le] at ha h
  have hl1 : |l| ≤ 104 / 100 := by
    rw [← abs_of_pos (show (0:ℝ) < 104 / 100 by norm_num)]
    exact sq_le_sq.mp (by nlinarith)
  rw [abs_le] at hl1
  -- `2λ² + aλ − 1 = 2(λ − 1/2)(λ + 1) + (a − 1)λ`
  have hprod : |2 * (l - 1 / 2) * (l + 1)| ≤ 3 * δ + 51 / 100 * δ * (104 / 100) := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_le] at hprod
  have hA : -1 / 4 < l → |l - 1 / 2| ≤ 126 / 100 * δ := by
    intro hl'
    rw [abs_le]; constructor <;> nlinarith
  have hB : l < -1 / 4 → |l + 1| ≤ 126 / 100 * δ := by
    intro hl'
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨hA, hB, ?_⟩
  rcases lt_trichotomy l (-1 / 4) with h1 | h1 | h1
  · have := hB h1; rw [abs_le] at this; nlinarith
  · subst h1; nlinarith
  · have := hA h1; rw [abs_le] at this; nlinarith

/-! ### Eigenvalue bounds on an invariant subspace -/

section Eigen

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- A symmetric operator `D` leaving `S` invariant: if every eigenvalue `l` of `D` with an
eigenvector in `S` has `l² ≤ K`, then `‖D x‖² ≤ K ‖x‖²` on `S` (spectral theorem on `S`). -/
theorem norm_sq_apply_le_of_eigen_mem {D : Module.End ℝ X} (hD : D.IsSymmetric)
    {S : Submodule ℝ X} (hS : ∀ x ∈ S, D x ∈ S) {K : ℝ}
    (h : ∀ w ∈ S, ∀ l : ℝ, w ≠ 0 → D w = l • w → l ^ 2 ≤ K) {x : X} (hx : x ∈ S) :
    ‖D x‖ ^ 2 ≤ K * ‖x‖ ^ 2 := by
  have hDS : (D.restrict hS).IsSymmetric := hD.restrict_invariant hS
  have key := norm_sq_apply_le_of_eigen hDS (K := K) (fun w l hw hwl => by
    refine h w w.2 l (by simpa using hw) ?_
    have := congrArg Subtype.val hwl
    simpa [LinearMap.restrict_apply] using this) ⟨x, hx⟩
  simpa [LinearMap.restrict_apply] using key

/-- A symmetric operator whose eigenvalues all satisfy `c ≤ l²` has `c ‖u‖² ≤ ‖L u‖²`. -/
theorem le_norm_sq_apply_of_eigen {L : Module.End ℝ X} (hL : L.IsSymmetric) {c : ℝ}
    (h : ∀ (w : X) (l : ℝ), w ≠ 0 → L w = l • w → c ≤ l ^ 2) (u : X) :
    c * ‖u‖ ^ 2 ≤ ‖L u‖ ^ 2 := by
  obtain ⟨b, μ, hLd, hbi⟩ := exists_diagOp_of_isSymmetric hL
  have hev : ∀ i, c ≤ μ i ^ 2 := fun i => h (b i) _ (b.orthonormal.ne_zero i) (hbi i)
  rw [hLd, norm_sq_diagOp, norm_sq_eq_sum_inner_sq b u, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hev i) (sq_nonneg _)

/-- A symmetric operator with numerical radius at most `K` has operator norm at most `K`:
`|⟪D w, w⟫| ≤ K‖w‖²` for all `w` gives `‖D u‖ ≤ K‖u‖`. -/
theorem norm_apply_le_of_abs_inner_le {D : Module.End ℝ X} (hD : D.IsSymmetric) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ w, |⟪D w, w⟫| ≤ K * ‖w‖ ^ 2) (u : X) : ‖D u‖ ≤ K * ‖u‖ := by
  have hsq := norm_sq_apply_le_of_eigen hD (K := K ^ 2) (fun w l hw hwl => by
    have h1 := h w
    rw [hwl, real_inner_smul_left, real_inner_self_eq_norm_sq, abs_mul] at h1
    have hw2 : 0 < ‖w‖ ^ 2 := by positivity
    have h1' : |l| * ‖w‖ ^ 2 ≤ K * ‖w‖ ^ 2 := by rwa [abs_of_pos hw2] at h1
    have hl : |l| ≤ K := le_of_mul_le_mul_right h1' hw2
    calc l ^ 2 = |l| ^ 2 := (sq_abs l).symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hl 2) u
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow]; exact hsq

end Eigen

/-! ### The standing hypotheses -/

section Standing

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : SymmetricCubic E} {δ : ℝ}

/-- Under the standing hypotheses the space is nonzero. -/
theorem Standing.finrank_pos (hS : Standing T δ) : 0 < finrank ℝ E := by
  have := hS.1; omega

/-- Under the standing hypotheses `T ≠ 0` (since `‖T‖² = N > 0`). -/
theorem Standing.ne_zero (hS : Standing T δ) : T ≠ 0 := by
  intro h
  have h2 := hS.2.1
  rw [h, norm_zero] at h2
  have := N_pos hS.finrank_pos
  rw [← h2] at this; norm_num at this

/-- Under the standing hypotheses `r_T = ‖T‖²/N = 1`. -/
theorem Standing.reference_eq_one (hS : Standing T δ) : reference T = 1 := by
  rw [reference, hS.2.1]
  exact div_self (N_pos hS.finrank_pos).ne'

/-- Under the standing hypotheses `δ ≥ δ(T) ≥ 0`. -/
theorem Standing.delta_nonneg (hS : Standing T δ) : 0 ≤ δ :=
  (deviation_nonneg T).trans hS.2.2.1

/-- Under the standing hypotheses `|‖T(x,x)‖² − ‖x‖⁴| ≤ δ ‖x‖⁴` for every `x`. -/
theorem Standing.abs_sq_sub_le (hS : Standing T δ) (x : E) :
    |‖T.squareMap x‖ ^ 2 - ‖x‖ ^ 4| ≤ δ * ‖x‖ ^ 4 := by
  have h := abs_norm_squareMap_sq_sub_le hS.ne_zero x
  rw [hS.reference_eq_one, one_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right hS.2.2.1 (by positivity))

/-- Under the standing hypotheses `‖T(x,y)‖ ≤ √(1+δ) ‖x‖‖y‖` (polarization). -/
theorem Standing.norm_L_le (hS : Standing T δ) (x y : E) :
    ‖T.L x y‖ ≤ Real.sqrt (1 + δ) * ‖x‖ * ‖y‖ := by
  refine norm_L_le_of_norm_squareMap_le T (fun u => ?_) x y
  have h := hS.abs_sq_sub_le u
  rw [abs_le] at h
  have h1 : ‖T.squareMap u‖ ^ 2 ≤ (Real.sqrt (1 + δ) * ‖u‖ ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [hS.delta_nonneg])]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

end Standing

/-! ### The frame from the spectral clusters -/

section FrameConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A positive real whose sign is `1` is positive. -/
theorem pos_of_sign_eq_one {r : ℝ} (h : Real.sign r = 1) : 0 < r := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · rw [Real.sign_of_neg hr] at h; norm_num at h
  · rw [hr, Real.sign_zero] at h; norm_num at h
  · exact hr

/-- A real whose sign is `−1` is negative. -/
theorem neg_of_sign_eq_neg_one {r : ℝ} (h : Real.sign r = -1) : r < 0 := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · exact hr
  · rw [hr, Real.sign_zero] at h; norm_num at h
  · rw [Real.sign_of_pos hr] at h; norm_num at h

/-- If `s • w = w` with `w ≠ 0` then `s = 1`. -/
theorem eq_one_of_smul_eq_self {X : Type*} [AddCommGroup X] [Module ℝ X] {s : ℝ} {w : X}
    (hw : w ≠ 0) (h : s • w = w) : s = 1 := by
  have : (s - 1) • w = 0 := by rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.mp this with h' | h'
  · linarith
  · exact absurd h' hw

/-- **The spectral frame.** Let the slice `A = T(e,·)` preserve `e⊥`, and suppose every
eigenvalue `λ` of `A` on `e⊥` has `(λ + 1/4)² ≥ 2/5` and lies within `c ≥ 0` of `1/2` when
`λ > −1/4` and of `−1` when `λ < −1/4`. Then the spectral spaces `U` (eigenvalues above
`−1/4`) and `V` (below) form a frame on which `‖(A − ½)u‖ ≤ c‖u‖` and `‖(A + 1)v‖ ≤ c‖v‖`.
The spaces are the sign spaces of `A + 1/4` on `e⊥`. -/
theorem exists_frame_of_eigen (T : SymmetricCubic E) (e : E)
    (hmaps : ∀ y ∈ (ℝ ∙ e)ᗮ, T.L e y ∈ (ℝ ∙ e)ᗮ) {c : ℝ} (hc : 0 ≤ c)
    (hev : ∀ w ∈ (ℝ ∙ e)ᗮ, w ≠ 0 → ∀ l : ℝ, T.L e w = l • w →
      (-1 / 4 < l → |l - 1 / 2| ≤ c) ∧ (l < -1 / 4 → |l + 1| ≤ c) ∧
        2 / 5 ≤ (l + 1 / 4) ^ 2) :
    ∃ F : Frame T e, (∀ u : F.U, ‖(F.AU - (1 / 2 : ℝ) • 1) u‖ ≤ c * ‖u‖) ∧
      (∀ v : F.V, ‖(F.AV + 1) v‖ ≤ c * ‖v‖) := by
  set W := (ℝ ∙ e)ᗮ with hW
  -- the slice on `e⊥` and its shift `A + 1/4`
  let AW : Module.End ℝ W := (T.L e).restrict hmaps
  have hAW : AW.IsSymmetric := (T.L_isSymmetric e).restrict_invariant hmaps
  have hAWapply : ∀ w : W, (AW w : E) = T.L e w := fun w => rfl
  have hevW : ∀ w : W, w ≠ 0 → ∀ l : ℝ, AW w = l • w →
      (-1 / 4 < l → |l - 1 / 2| ≤ c) ∧ (l < -1 / 4 → |l + 1| ≤ c) ∧
        2 / 5 ≤ (l + 1 / 4) ^ 2 := by
    intro w hw l hl
    refine hev w w.2 (by simpa using hw) l ?_
    have := congrArg Subtype.val hl
    simpa [hAWapply] using this
  let LW : Module.End ℝ W := AW + (1 / 4 : ℝ) • 1
  have hLW : LW.IsSymmetric := by
    intro x y
    simp only [LW, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hAW x y]
  have hLWeig : ∀ (w : W) (l : ℝ), LW w = l • w → AW w = (l - 1 / 4) • w := by
    intro w l h
    have : AW w + (1 / 4 : ℝ) • w = l • w := by simpa [LW] using h
    rw [sub_smul, ← this]; abel
  have hlow : ∀ u : W, 2 / 5 * ‖u‖ ^ 2 ≤ ‖LW u‖ ^ 2 :=
    le_norm_sq_apply_of_eigen hLW fun w l hw h => by
      have := (hevW w hw (l - 1 / 4) (hLWeig w l h)).2.2
      simpa using this
  set J := signOp LW with hJdef
  have hJJ : J * J = 1 := signOp_mul_self hLW (by norm_num) hlow
  have hJs : J.IsSymmetric := signOp_isSymmetric hLW
  have hcomm : AW * LW = LW * AW := by
    simp only [LW, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hAJ : AW * J = J * AW := commute_signOp_of_commute hLW hcomm
  have hOrtho := posSpace_isOrtho_negSpace hJs
  rw [Submodule.isOrtho_iff_inner_eq] at hOrtho
  let F : Frame T e :=
    { U := (posSpace J).map W.subtype
      V := (negSpace J).map W.subtype
      U_le := Submodule.map_subtype_le _ _
      V_le := Submodule.map_subtype_le _ _
      isOrtho := by
        rw [Submodule.isOrtho_iff_inner_eq]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        simpa using hOrtho x hx y hy
      sup_eq := by
        rw [← Submodule.map_sup, (isCompl_posSpace_negSpace hJJ).sup_eq_top,
          Submodule.map_subtype_top]
      mapsTo_U := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨AW x, map_mem_posSpace_of_commute hAJ hx, rfl⟩
      mapsTo_V := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨AW x, map_mem_negSpace_of_commute hAJ hx, rfl⟩ }
  refine ⟨F, ?_, ?_⟩
  · -- the cluster near `1/2`
    intro u
    obtain ⟨x, hx, hxu⟩ := u.2
    let D : Module.End ℝ W := AW - (1 / 2 : ℝ) • 1
    have hD : D.IsSymmetric := by
      intro y z
      simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hAW y z]
    have hDS : ∀ y ∈ posSpace J, D y ∈ posSpace J := fun y hy =>
      Submodule.sub_mem _ (map_mem_posSpace_of_commute hAJ hy) (Submodule.smul_mem _ _ hy)
    have hbound := norm_sq_apply_le_of_eigen_mem hD hDS (K := c ^ 2) (fun w hw l hw0 hwl => by
      have hA : AW w = (l + 1 / 2) • w := by
        have : AW w - (1 / 2 : ℝ) • w = l • w := by simpa [D] using hwl
        rw [add_smul, ← this]; abel
      have hL : LW w = (l + 3 / 4) • w := by
        simp only [LW, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hA]
        rw [← add_smul]; congr 1; ring
      have hJw := signOp_apply_of_eigen hLW hL
      rw [(mem_posSpace).mp hw] at hJw
      have hs := pos_of_sign_eq_one (eq_one_of_smul_eq_self hw0 hJw.symm)
      have := (hevW w hw0 _ hA).1 (by linarith)
      have h' : |l| ≤ c := by simpa using this
      calc l ^ 2 = |l| ^ 2 := (sq_abs l).symm
        _ ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h' 2) hx
    have hnorm : ‖(F.AU - (1 / 2 : ℝ) • 1) u‖ = ‖D x‖ := by
      rw [← Submodule.norm_coe, ← Submodule.norm_coe (D x)]
      congr 1
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        Submodule.coe_sub, Submodule.coe_smul, Frame.AU_apply, D]
      rw [← hxu]; rfl
    have hux : ‖u‖ = ‖x‖ := by
      rw [← Submodule.norm_coe u, ← Submodule.norm_coe x, ← hxu]; rfl
    rw [hnorm, hux]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow]; exact hbound
  · -- the cluster near `−1`
    intro v
    obtain ⟨x, hx, hxv⟩ := v.2
    let D : Module.End ℝ W := AW + 1
    have hD : D.IsSymmetric := by
      intro y z
      simp only [D, LinearMap.add_apply, one_apply_eq_self, inner_add_left, inner_add_right,
        hAW y z]
    have hDS : ∀ y ∈ negSpace J, D y ∈ negSpace J := fun y hy =>
      Submodule.add_mem _ (map_mem_negSpace_of_commute hAJ hy) hy
    have hbound := norm_sq_apply_le_of_eigen_mem hD hDS (K := c ^ 2) (fun w hw l hw0 hwl => by
      have hA : AW w = (l - 1) • w := by
        have : AW w + w = l • w := by simpa [D] using hwl
        rw [sub_smul, one_smul, ← this]; abel
      have hL : LW w = (l - 3 / 4) • w := by
        simp only [LW, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hA]
        rw [← add_smul]; congr 1; ring
      have hJw := signOp_apply_of_eigen hLW hL
      rw [(mem_negSpace).mp hw] at hJw
      have hs : Real.sign (l - 3 / 4) = -1 := by
        have h2 : (-Real.sign (l - 3 / 4)) • w = w := by
          rw [neg_smul, ← hJw, neg_neg]
        linarith [eq_one_of_smul_eq_self hw0 h2]
      have := (hevW w hw0 _ hA).2.1 (by linarith [neg_of_sign_eq_neg_one hs])
      have h' : |l| ≤ c := by simpa using this
      calc l ^ 2 = |l| ^ 2 := (sq_abs l).symm
        _ ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h' 2) hx
    have hnorm : ‖(F.AV + 1) v‖ = ‖D x‖ := by
      rw [← Submodule.norm_coe, ← Submodule.norm_coe (D x)]
      congr 1
      simp only [LinearMap.add_apply, one_apply_eq_self, Submodule.coe_add, Frame.AV_apply, D]
      rw [← hxv]; rfl
    have hvx : ‖v‖ = ‖x‖ := by
      rw [← Submodule.norm_coe v, ← Submodule.norm_coe x, ← hxv]; rfl
    rw [hnorm, hvx]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow]; exact hbound

end FrameConstruction

/-! ### Expansions at a vector -/

section Expansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `⟪e, T(e,y)⟫ = ⟪T(e,e), y⟫` (full symmetry of `T`). -/
theorem inner_L_self_left (T : SymmetricCubic E) (e y : E) :
    ⟪e, T.L e y⟫ = ⟪T.squareMap e, y⟫ := by
  rw [real_inner_comm]
  exact T.apply_swap₂₃ e y e

/-- `T(x+y, x+y) = T(x,x) + 2T(x,y) + T(y,y)`. -/
theorem squareMap_add_vector (T : SymmetricCubic E) (x y : E) :
    T.squareMap (x + y) = T.squareMap x + (2 : ℝ) • T.L x y + T.squareMap y := by
  simp only [squareMap, map_add, LinearMap.add_apply, T.L_comm y x, two_smul]; abel

/-- `T(x−y, x−y) = T(x,x) − 2T(x,y) + T(y,y)`. -/
theorem squareMap_sub_vector (T : SymmetricCubic E) (x y : E) :
    T.squareMap (x - y) = T.squareMap x + (-2 : ℝ) • T.L x y + T.squareMap y := by
  simp only [squareMap, map_sub, LinearMap.sub_apply, T.L_comm y x, neg_smul, two_smul]; abel

end Expansion

/-! ### At a unit maximizer -/

section Maximizer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : SymmetricCubic E} {δ : ℝ} {e : E}

/-- At a unit maximizer `T(e,e) = a e` with `a = f_T(e)` (Banach's equality argument, replacing
the Lagrange multiplier). -/
theorem UnitMax.squareMap_eq (he : UnitMax T e) : T.squareMap e = cubicForm T e • e :=
  squareMap_eq_of_isMaxOn T he.1 fun x hx => he.2 x hx

omit [FiniteDimensional ℝ E] in
/-- At a unit maximizer `f_T(e) ≥ 0`, since `f_T` is odd. -/
theorem UnitMax.cubicForm_nonneg (he : UnitMax T e) : 0 ≤ cubicForm T e := by
  have h := he.2 (-e) (by rw [norm_neg, he.1])
  have hneg : cubicForm T (-e) = -cubicForm T e := by
    have := apply_smul_diag T (-1) e
    simp only [neg_one_smul] at this
    simp only [cubicForm, this]; ring
  linarith

/-- Under the standing hypotheses, `|a² − 1| ≤ δ` at a unit maximizer. -/
theorem Standing.abs_cubicForm_sq_sub_one_le (hS : Standing T δ) (he : UnitMax T e) :
    |cubicForm T e ^ 2 - 1| ≤ δ := by
  have h := hS.abs_sq_sub_le e
  rw [he.squareMap_eq, norm_smul, he.1, Real.norm_eq_abs, mul_one, sq_abs] at h
  simpa using h

/-- **Tangent identities on unit vectors** (paper, proof of Lemma 5.1). For unit `y ⊥ e`,
with `a = f_T(e)` and `A = T(e,·)`: `|2‖Ay‖² + a⟪Ay,y⟫ − 1| ≤ 3δ` and `|T(Ay,y,y)| ≤ δ`. They
come from the half-sum and half-difference of `‖T(e±y, e±y)‖²`. -/
theorem Standing.tangent_unit (hS : Standing T δ) (he : UnitMax T e) {y : E}
    (hy : ⟪e, y⟫ = 0) (hy1 : ‖y‖ = 1) :
    |2 * ‖T.L e y‖ ^ 2 + cubicForm T e * ⟪T.L e y, y⟫ - 1| ≤ 3 * δ ∧
      |T.apply (T.L e y) y y| ≤ δ := by
  set a := cubicForm T e with ha
  set w := T.L e y with hw
  set s := T.squareMap y with hs
  have hsq : T.squareMap e = a • e := he.squareMap_eq
  have hew : ⟪e, w⟫ = 0 := by
    rw [hw, inner_L_self_left, hsq, real_inner_smul_left, hy, mul_zero]
  have hes : ⟪e, s⟫ = ⟪w, y⟫ := by
    rw [real_inner_comm]
    show T.apply y y e = T.apply e y y
    rw [T.apply_swap₂₃, T.apply_swap₁₂]
  have hsw : ⟪s, w⟫ = T.apply w y y := by
    show T.apply y y w = T.apply w y y
    rw [T.apply_swap₂₃, T.apply_swap₁₂]
  have hN : ∀ σ : ℝ, ‖(a • e + s) + σ • w‖ ^ 2 =
      a ^ 2 + 2 * a * ⟪w, y⟫ + ‖s‖ ^ 2 + 2 * σ * T.apply w y y + σ ^ 2 * ‖w‖ ^ 2 := by
    intro σ
    rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      hew, hes, hsw, he.1, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have h1 : T.squareMap (e + y) = (a • e + s) + (2 : ℝ) • w := by
    rw [squareMap_add_vector, hsq]; abel
  have h2 : T.squareMap (e - y) = (a • e + s) + (-2 : ℝ) • w := by
    rw [squareMap_sub_vector, hsq]; abel
  have n1 : ‖e + y‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, he.1, hy, hy1]; norm_num
  have n2 : ‖e - y‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, he.1, hy, hy1]; norm_num
  have b1 := hS.abs_sq_sub_le (e + y)
  have b2 := hS.abs_sq_sub_le (e - y)
  have b3 := hS.abs_sq_sub_le y
  have b4 := hS.abs_cubicForm_sq_sub_one_le he
  rw [h1, hN, show ‖e + y‖ ^ 4 = (‖e + y‖ ^ 2) ^ 2 by ring, n1] at b1
  rw [h2, hN, show ‖e - y‖ ^ 4 = (‖e - y‖ ^ 2) ^ 2 by ring, n2] at b2
  rw [hy1] at b3
  rw [← ha] at b4
  rw [abs_le] at b1 b2 b3 b4 ⊢
  rw [abs_le]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- **Tangent identities, homogeneous form** (paper, equation (5.1)). For `y ⊥ e`:
`|2‖Ay‖² + a⟪Ay,y⟫ − ‖y‖²| ≤ 3δ‖y‖²` and `|T(Ay,y,y)| ≤ δ‖y‖³`. -/
theorem Standing.tangent (hS : Standing T δ) (he : UnitMax T e) {y : E} (hy : ⟪e, y⟫ = 0) :
    |2 * ‖T.L e y‖ ^ 2 + cubicForm T e * ⟪T.L e y, y⟫ - ‖y‖ ^ 2| ≤ 3 * δ * ‖y‖ ^ 2 ∧
      |T.apply (T.L e y) y y| ≤ δ * ‖y‖ ^ 3 := by
  by_cases hy0 : y = 0
  · subst hy0; simp [SymmetricCubic.apply]
  obtain ⟨u, hu1, hyu⟩ := exists_unit_eq_norm_smul hy0
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set r := ‖y‖ with hrdef
  clear_value r
  subst hyu
  have hu : ⟪e, u⟫ = 0 := by
    rw [real_inner_smul_right] at hy
    rcases mul_eq_zero.mp hy with h | h
    · linarith
    · exact h
  obtain ⟨h1, h2⟩ := hS.tangent_unit he hu hu1
  simp only [map_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs,
    abs_of_pos hr, apply_smul₁, apply_smul₂, apply_smul₃]
  constructor
  · have : 2 * (r * ‖T.L e u‖) ^ 2 + cubicForm T e * (r * (r * ⟪T.L e u, u⟫)) - r ^ 2 =
        r ^ 2 * (2 * ‖T.L e u‖ ^ 2 + cubicForm T e * ⟪T.L e u, u⟫ - 1) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc r ^ 2 * _ ≤ r ^ 2 * (3 * δ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 * δ * r ^ 2 := by ring
  · have : r * (r * (r * T.apply (T.L e u) u u)) = r ^ 3 * T.apply (T.L e u) u u := by ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc r ^ 3 * _ ≤ r ^ 3 * δ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ * r ^ 3 := by ring

end Maximizer

/-! ### Trace bounds (Lemma 5.2) -/

section Trace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : SymmetricCubic E} {δ : ℝ}

/-- **Lemma 5.2, first inequality.** Under the standing hypotheses
`‖h(T)‖² ≤ n(n+2)δ`: by Lemma 3.1 the sphere mean of `‖T(x,x)‖²` is `1 + ‖h‖²/(n(n+2))`, and it
is at most `1 + δ`. -/
theorem Standing.norm_trVector_sq_le (hS : Standing T δ) :
    ‖T.trVector‖ ^ 2 ≤ finrank ℝ E * (finrank ℝ E + 2) * δ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hS.finrank_pos
  have hmean := sphereAverage_norm_squareMap_sq_eq_trVector T
  have hle : sphereAverage (fun x => ‖T.squareMap x‖ ^ 2) ≤ 1 + δ := by
    have h0 := sphereAverage_nonneg (E := E)
      (f := fun x => (1 + δ) - ‖T.squareMap x‖ ^ 2) (fun x hx => by
        have := hS.abs_sq_sub_le x
        rw [hx, abs_le] at this; norm_num at this; linarith)
    rw [sphereAverage_sub continuous_const (continuous_norm_squareMap_sq T),
      sphereAverage_const] at h0
    linarith
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hS.finrank_pos
  have hD : (0 : ℝ) < finrank ℝ E * (finrank ℝ E + 2) := by positivity
  rw [hmean, div_le_iff₀ hD, hS.2.1, N] at hle
  nlinarith

/-- **Lemma 5.2.** `‖h(T)‖ ≤ √(n(n+2)δ)`. -/
theorem Standing.norm_trVector_le (hS : Standing T δ) :
    ‖T.trVector‖ ≤ Real.sqrt (finrank ℝ E * (finrank ℝ E + 2) * δ) := by
  have := Real.abs_le_sqrt hS.norm_trVector_sq_le
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- **Lemma 5.2.** `√(n(n+2)δ) < n/3` for `n ≥ 4`, `δ ≤ 1/14`. -/
theorem Standing.sqrt_lt (hS : Standing T δ) :
    Real.sqrt (finrank ℝ E * (finrank ℝ E + 2) * δ) < finrank ℝ E / 3 := by
  have hn : (4 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hS.1
  rw [Real.sqrt_lt' (by linarith)]
  have hδ := hS.2.2.2
  have h0 : 0 ≤ (finrank ℝ E : ℝ) * (finrank ℝ E + 2) := by positivity
  calc (finrank ℝ E : ℝ) * (finrank ℝ E + 2) * δ ≤ finrank ℝ E * (finrank ℝ E + 2) * (1 / 14) :=
        mul_le_mul_of_nonneg_left hδ h0
    _ < (finrank ℝ E / 3) ^ 2 := by nlinarith

/-- `⟪h(T), e⟫ = tr T(e,·)`, computed in any orthonormal basis. -/
theorem inner_trVector_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : SymmetricCubic E) (e : E) :
    ⟪T.trVector, e⟫ = ∑ i, ⟪b i, T.L e (b i)⟫ := by
  rw [SymmetricCubic.trVector, inner_riesz, LinearMap.comp_apply,
    LinearMap.trace_eq_sum_inner _ b]

end Trace

/-! ### The splitting statement -/

/-- **Lemma 5.1 and Lemma 5.2** (`SplitRule`). Under the standing hypotheses (`n ≥ 4`,
`‖T‖² = N`, `δ(T) ≤ δ ≤ 1/14`) a unit maximizer of `f_T` exists, and at every unit maximizer
`e` there is a frame `e⊥ = U ⊕ V` with `T(e,e) = a e`, `a > 0`, `|a−1| ≤ 0.51δ`, the tangent
bounds (5.1), the eigenvalues of `A = T(e,·)` within `1.26δ` of `1/2` on `U` and of `−1`
on `V`, `‖h(T)‖ ≤ √(n(n+2)δ) < n/3` and `dim U > 0`.

Route: `T(e,e) = a e` by Banach's equality argument (no Lagrange multipliers); the frame is the
pair of sign spaces of `A + 1/4` on `e⊥`; `‖h‖` from Lemma 3.1; `dim U > 0` because otherwise
`tr A ≤ a − 0.91(n−1)` would force `|⟪h, e⟫| > n/3`. Exact splitting for solutions of the
cubic eikonal equation: Tkachev (2010), Proposition 2.1 and §3. -/
theorem splitRule : SplitRule := by
  intro E _ _ _ T δ hS
  refine ⟨exists_unitMax T hS.finrank_pos, fun e he => ?_⟩
  set a := cubicForm T e with ha_def
  have hsq : T.squareMap e = a • e := he.squareMap_eq
  have hδ0 := hS.delta_nonneg
  have hδ : δ ≤ 1 / 14 := hS.2.2.2
  obtain ⟨hapos, ha1⟩ := pos_and_abs_sub_one_le_of_abs_sq_sub_one_le hδ he.cubicForm_nonneg
    (hS.abs_cubicForm_sq_sub_one_le he)
  have hperp : ∀ y : E, ⟪e, y⟫ = 0 → ⟪e, T.L e y⟫ = 0 := by
    intro y hy
    rw [inner_L_self_left, hsq, real_inner_smul_left, hy, mul_zero]
  have hmaps : ∀ y ∈ (ℝ ∙ e)ᗮ, T.L e y ∈ (ℝ ∙ e)ᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢
    exact hperp y hy
  -- the operator `2A² + aA − 1` on `e⊥`
  set W := (ℝ ∙ e)ᗮ with hW
  let AW : Module.End ℝ W := (T.L e).restrict hmaps
  have hAW : AW.IsSymmetric := (T.L_isSymmetric e).restrict_invariant hmaps
  let MW : Module.End ℝ W := (2 : ℝ) • (AW * AW) + a • AW - 1
  have hMW : MW.IsSymmetric := by
    intro x y
    simp only [MW, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, one_apply_eq_self, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [hAW (AW x) y, hAW x (AW y), hAW x y]
  have hMWdiag : ∀ w : W, |⟪MW w, w⟫| ≤ 3 * δ * ‖w‖ ^ 2 := by
    intro w
    have hw : ⟪e, (w : E)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    have h := (hS.tangent he hw).1
    have hexp : ⟪MW w, w⟫ = 2 * ‖T.L e w‖ ^ 2 + a * ⟪T.L e w, (w : E)⟫ - ‖(w : E)‖ ^ 2 := by
      simp only [MW, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        mul_apply_eq_comp, one_apply_eq_self, inner_sub_left, inner_add_left,
        real_inner_smul_left]
      rw [hAW (AW w) w, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      rfl
    rw [hexp]; simpa using h
  have hMWnorm : ∀ w : W, ‖MW w‖ ≤ 3 * δ * ‖w‖ :=
    norm_apply_le_of_abs_inner_le hMW (by positivity) hMWdiag
  -- the eigenvalue clusters
  have hev : ∀ w ∈ W, w ≠ 0 → ∀ l : ℝ, T.L e w = l • w →
      (-1 / 4 < l → |l - 1 / 2| ≤ 126 / 100 * δ) ∧ (l < -1 / 4 → |l + 1| ≤ 126 / 100 * δ) ∧
        2 / 5 ≤ (l + 1 / 4) ^ 2 := by
    intro w hwW hw0 l hl
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hw2 : 0 < ‖w‖ ^ 2 := by positivity
    have hy : ⟪e, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hwW
    -- `λ² ≤ 1 + δ`
    have hl2 : l ^ 2 ≤ 1 + δ := by
      have h := hS.norm_L_le e w
      rw [hl, norm_smul, he.1, mul_one, Real.norm_eq_abs] at h
      have h' : |l| ≤ Real.sqrt (1 + δ) := le_of_mul_le_mul_right h hwpos
      calc l ^ 2 = |l| ^ 2 := (sq_abs l).symm
        _ ≤ Real.sqrt (1 + δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h' 2
        _ = 1 + δ := Real.sq_sqrt (by linarith)
    -- `|2λ² + aλ − 1| ≤ 3δ`
    have hq : |2 * l ^ 2 + a * l - 1| ≤ 3 * δ := by
      have h := (hS.tangent he hy).1
      rw [hl, norm_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        mul_pow, sq_abs] at h
      have : 2 * (l ^ 2 * ‖w‖ ^ 2) + a * (l * ‖w‖ ^ 2) - ‖w‖ ^ 2 =
          (2 * l ^ 2 + a * l - 1) * ‖w‖ ^ 2 := by ring
      rw [this, abs_mul, abs_of_pos hw2] at h
      exact le_of_mul_le_mul_right h hw2
    exact eigen_cluster hδ0 hδ ha1 hl2 hq
  obtain ⟨F, hU, hV⟩ := exists_frame_of_eigen T e hmaps (by positivity) hev
  -- the trace bounds
  have htr := hS.norm_trVector_le
  have htr' := htr.trans_lt hS.sqrt_lt
  refine ⟨F, hsq, hapos, ha1, hperp, ?_, fun y hy => (hS.tangent he hy).2, hU, hV, htr, htr', ?_⟩
  · -- (5.1), operator form
    intro y hy
    have hyW : y ∈ W := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy
    have h := hMWnorm ⟨y, hyW⟩
    have hcoe : ((MW ⟨y, hyW⟩ : W) : E) = (2 : ℝ) • T.L e (T.L e y) + a • T.L e y - y := rfl
    rw [← Submodule.norm_coe, hcoe, ← Submodule.norm_coe] at h
    exact h
  · -- `p = dim U > 0`
    by_contra hp
    have hU0 : F.U = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hVW : ∀ y : E, ⟪e, y⟫ = 0 → y ∈ F.V := by
      intro y hy
      have hyW : y ∈ F.U ⊔ F.V := by
        rw [F.sup_eq]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy
      rwa [hU0, bot_sup_eq] at hyW
    -- on `e⊥ = V`, `⟪Ay, y⟫ ≤ −0.91 ‖y‖²`
    have hVq : ∀ y : E, ⟪e, y⟫ = 0 → ⟪T.L e y, y⟫ ≤ -(91 / 100) * ‖y‖ ^ 2 := by
      intro y hy
      have h := hV ⟨y, hVW y hy⟩
      have hcoe : (((F.AV + 1) ⟨y, hVW y hy⟩ : F.V) : E) = T.L e y + y := rfl
      rw [← Submodule.norm_coe, hcoe, ← Submodule.norm_coe] at h
      have hcs : ⟪T.L e y + y, y⟫ ≤ ‖T.L e y + y‖ * ‖y‖ := real_inner_le_norm _ _
      rw [inner_add_left, real_inner_self_eq_norm_sq] at hcs
      have : ‖T.L e y + y‖ * ‖y‖ ≤ 126 / 100 * δ * ‖y‖ * ‖y‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
      nlinarith [sq_nonneg ‖y‖]
    -- hence `⟪Ax, x⟫ ≤ (a + 0.91)⟪e,x⟫² − 0.91‖x‖²` for every `x`
    have hq : ∀ x : E, ⟪T.L e x, x⟫ ≤ (a + 91 / 100) * ⟪e, x⟫ ^ 2 - 91 / 100 * ‖x‖ ^ 2 := by
      intro x
      set t := ⟪e, x⟫ with ht
      set y := x - t • e with hydef
      have hy : ⟪e, y⟫ = 0 := by
        rw [hydef, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he.1]
        ring
      have hx : x = t • e + y := by rw [hydef]; abel
      have hLy : ⟪T.L e y, e⟫ = 0 := by rw [real_inner_comm]; exact hperp y hy
      have hnx : ‖x‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
        rw [hx, norm_add_sq_real, real_inner_smul_left, hy, norm_smul, he.1,
          Real.norm_eq_abs, mul_one, sq_abs]
        ring
      have hexp : ⟪T.L e x, x⟫ = t ^ 2 * a + ⟪T.L e y, y⟫ := by
        have hLe : T.L e e = a • e := hsq
        conv_lhs => rw [hx]
        rw [map_add, map_smul, hLe]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he.1, hy, hLy]
        ring
      rw [hexp, hnx]
      have := hVq y hy
      nlinarith
    -- the trace of `A`
    let b := stdOrthonormalBasis ℝ E
    have htrace : ⟪T.trVector, e⟫ ≤ (a + 91 / 100) - 91 / 100 * finrank ℝ E := by
      rw [inner_trVector_eq_sum b]
      have hsum : ∑ i, ⟪b i, e⟫ ^ 2 = 1 := by
        rw [← norm_sq_eq_sum_inner_sq b e, he.1, one_pow]
      calc ∑ i, ⟪b i, T.L e (b i)⟫
          ≤ ∑ i, ((a + 91 / 100) * ⟪e, b i⟫ ^ 2 - 91 / 100 * ‖b i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => by rw [real_inner_comm]; exact hq (b i)
        _ = (a + 91 / 100) - 91 / 100 * finrank ℝ E := by
            have hb : ∀ i, ‖b i‖ = 1 := b.orthonormal.1
            have hsum' : ∑ i, ⟪e, b i⟫ ^ 2 = 1 := by
              rw [← hsum]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum']
            simp only [hb, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    have hcs : |⟪T.trVector, e⟫| ≤ ‖T.trVector‖ := by
      have := abs_real_inner_le_norm T.trVector e
      rwa [he.1, mul_one] at this
    have hn : (4 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hS.1
    rw [abs_le] at ha1 hcs
    linarith

end

end CubicRigidity
