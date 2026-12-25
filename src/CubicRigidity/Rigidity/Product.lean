module

public import CubicRigidity.Contracts.Rigidity
public import CubicRigidity.Rigidity.PencilDim

/-!
# The product of Lemma 5.5

For a pencil `P : V → End U` of symmetric operators with
`(1 − η) ‖v‖²‖u‖² ≤ ‖P(v)u‖² ≤ (1 + η) ‖v‖²‖u‖²`, `0 ≤ η ≤ 5/14`, and with the sum-of-squares
bound `Σᵢ ⟪P(vᵢ)u, u⟫² > 2/3` of (5.5), fix a unit `v₀ ∈ V`, let `J = sign P(v₀)` with sign
spaces `U₊`, `U₋`, and let `Z = v₀⊥`. Writing `P(z) = D_z + H_z` with `D_z` commuting and `H_z`
anticommuting with `J`, the off-diagonal part `H_z` satisfies
`((1 − 2η)/(1 − η)) ‖z‖²‖x‖² ≤ ‖H_z x‖² ≤ (1 + η) ‖z‖²‖x‖²`, and on `x ∈ U₊` it is the
lower-left block `π₋ P(z) x`. Hence:

* `H_z : U₊ → U₋` and `H_z : U₋ → U₊` are injective for `z ≠ 0`, so `dim U₊ = dim U₋`;
* `z ↦ H_z x` is injective on `Z` for `x ≠ 0`, so `dim Z ≤ dim U₋`;
* it is also onto `U₋` (the surjectivity argument of the paper's proof of Lemma 5.5), so
  `dim Z = dim U₋`.

The ranks then give `p = 2m`, `q = m + 1`, `n = 3m + 2`, and the dimension step
(`PencilDimRule`, applied to the original pencil with `B = 1.205`) gives `m ∈ {1, 2, 4, 8}`.

The two off-diagonal injections give equality of the sign-space dimensions.
For the last step the paper applies Theorem 4.2 to the product. Lean applies the dimension
bound to the original pencil, as explained in the formalization appendix.

## Main results

* `pencil_ranks`: the three equal ranks for an abstract nearly isometric pencil;
* `productRule_of`: `PencilDimRule → ProductRule`;
* `productRule : ProductRule`.

## References

* Bott and Milnor (1958), Corollary 1, or Adams (1962), Theorem 1.1, used in the printed proof
  through Theorem 4.2 for `m ∈ {1,2,4,8}`; here replaced by the
  elementary dimension step `pencilDimRule`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace CubicRigidity

noncomputable section

/-- `⟪a, b⟫² ≤ ‖a‖²‖b‖²` (Cauchy–Schwarz, squared form). -/
theorem real_inner_sq_le_norm_sq_mul_norm_sq {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (a b : W) : ⟪a, b⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  have h := abs_real_inner_le_norm a b
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- A linear map with a positive lower bound `c ‖a‖² ≤ ‖g a‖²` whose range lies in `S` has
`dim A ≤ dim S`. -/
theorem finrank_le_of_sq_lower_bound {A W : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (g : A →ₗ[ℝ] W) (S : Submodule ℝ W) {c : ℝ} (hc : 0 < c)
    (hg : ∀ a, c * ‖a‖ ^ 2 ≤ ‖g a‖ ^ 2) (hS : ∀ a, g a ∈ S) :
    finrank ℝ A ≤ finrank ℝ S := by
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker] at ha
    have h := hg a
    rw [ha, norm_zero] at h
    have : ‖a‖ ^ 2 ≤ 0 := by nlinarith
    have : ‖a‖ = 0 := by nlinarith [norm_nonneg a]
    exact norm_eq_zero.mp this
  rw [← LinearMap.finrank_range_of_inj hinj]
  apply Submodule.finrank_mono
  rintro _ ⟨a, rfl⟩
  exact hS a

/-- A nonzero subspace contains a vector of squared norm `1/2`. -/
theorem exists_mem_norm_sq_eq_half {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S : Submodule ℝ W) {x₀ : W} (hx₀ : x₀ ∈ S) (hne : x₀ ≠ 0) :
    ∃ x ∈ S, ‖x‖ ^ 2 = 1 / 2 := by
  have hn : 0 < ‖x₀‖ := norm_pos_iff.mpr hne
  refine ⟨(Real.sqrt (1 / 2) / ‖x₀‖) • x₀, S.smul_mem _ hx₀, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne',
    Real.sq_sqrt (by norm_num)]

section Pencil

variable {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : V →ₗ[ℝ] Module.End ℝ U} {η : ℝ} {v₀ : V}

/-- The residual (off-diagonal) pencil on `v₀⊥` has squared lower constant `(1 − 2η)/(1 − η)`
and upper constant `1 + η` (the one-step interval estimate with `α = 1 − η`, `β = 1 + η`). -/
theorem residualPencil_intervalBounds_eta (hP : ∀ v, (P v).IsSymmetric) (hη1 : η < 1)
    (hI : IntervalBounds P (1 - η) (1 + η)) (hv₀ : ‖v₀‖ = 1) :
    IntervalBounds (residualPencil P v₀) ((1 - 2 * η) / (1 - η)) (1 + η) := by
  have h := residualPencil_intervalBounds hP (by linarith) hI hv₀
  have heq : (1 - η) - ((1 + η) - (1 - η)) ^ 2 / (4 * (1 - η)) = (1 - 2 * η) / (1 - η) := by
    have : (1 - η) ≠ 0 := by linarith
    field_simp
    ring
  rwa [heq] at h

/-- On the positive sign space of `J = sign P(v₀)` the lower-left block of `P(z)` is the
residual pencil: `π₋ P(z) x = H_z x` for `x ∈ U₊`, `z ⊥ v₀`. -/
theorem starProjection_negSpace_pencil (hP : ∀ v, (P v).IsSymmetric) (hη1 : η < 1)
    (hI : IntervalBounds P (1 - η) (1 + η)) (hv₀ : ‖v₀‖ = 1) (z : (ℝ ∙ v₀)ᗮ) {x : U}
    (hx : x ∈ posSpace (signOp (P v₀))) :
    (negSpace (signOp (P v₀))).starProjection (P z x) = residualPencil P v₀ z x := by
  set J := signOp (P v₀)
  have hJ : J * J = 1 := signOp_pencil_mul_self hP (by linarith) hI hv₀
  have hJs : J.IsSymmetric := signOp_isSymmetric (hP v₀)
  have hsplit : P z x = diagPart J (P z) x + offDiagPart J (P z) x := by
    rw [← LinearMap.add_apply, diagPart_add_offDiagPart]
  have hD : diagPart J (P z) x ∈ posSpace J :=
    map_mem_posSpace_of_commute (diagPart_commute hJ).symm hx
  have hH : offDiagPart J (P z) x ∈ negSpace J := by
    have h := offDiagPart_anticommute (M := P z) hJ
    exact map_mem_negSpace_of_anticommute (by rw [h, neg_neg]) hx
  have hDperp : diagPart J (P z) x ∈ (negSpace J)ᗮ :=
    Submodule.isOrtho_iff_le.mp (posSpace_isOrtho_negSpace hJs) hD
  rw [hsplit, map_add, (negSpace J).starProjection_apply_eq_zero_iff.mpr hDperp, zero_add,
    Submodule.starProjection_eq_self_iff.mpr hH]
  rfl

/-- The off-diagonal part maps `U₋` into `U₊`. -/
theorem residualPencil_mem_posSpace (hP : ∀ v, (P v).IsSymmetric) (hη1 : η < 1)
    (hI : IntervalBounds P (1 - η) (1 + η)) (hv₀ : ‖v₀‖ = 1) (z : (ℝ ∙ v₀)ᗮ) {y : U}
    (hy : y ∈ negSpace (signOp (P v₀))) :
    residualPencil P v₀ z y ∈ posSpace (signOp (P v₀)) := by
  have h := residualPencil_anticommute hP (by linarith) hI hv₀ z
  exact map_mem_posSpace_of_anticommute (by rw [h, neg_neg]) hy

/-- The off-diagonal part maps `U₊` into `U₋`. -/
theorem residualPencil_mem_negSpace (hP : ∀ v, (P v).IsSymmetric) (hη1 : η < 1)
    (hI : IntervalBounds P (1 - η) (1 + η)) (hv₀ : ‖v₀‖ = 1) (z : (ℝ ∙ v₀)ᗮ) {x : U}
    (hx : x ∈ posSpace (signOp (P v₀))) :
    residualPencil P v₀ z x ∈ negSpace (signOp (P v₀)) := by
  have h := residualPencil_anticommute hP (by linarith) hI hv₀ z
  exact map_mem_negSpace_of_anticommute (by rw [h, neg_neg]) hx

/-- The diagonal part maps `U₊` into `U₊`. -/
theorem diagPart_pencil_mem_posSpace (hP : ∀ v, (P v).IsSymmetric) (hη1 : η < 1)
    (hI : IntervalBounds P (1 - η) (1 + η)) (hv₀ : ‖v₀‖ = 1) (M : Module.End ℝ U) {x : U}
    (hx : x ∈ posSpace (signOp (P v₀))) :
    diagPart (signOp (P v₀)) M x ∈ posSpace (signOp (P v₀)) :=
  map_mem_posSpace_of_commute
    (diagPart_commute (signOp_pencil_mul_self hP (by linarith) hI hv₀)).symm hx

/-- The diagonal part maps `U₋` into `U₋`. -/
theorem diagPart_pencil_mem_negSpace (hP : ∀ v, (P v).IsSymmetric) (hη1 : η < 1)
    (hI : IntervalBounds P (1 - η) (1 + η)) (hv₀ : ‖v₀‖ = 1) (M : Module.End ℝ U) {y : U}
    (hy : y ∈ negSpace (signOp (P v₀))) :
    diagPart (signOp (P v₀)) M y ∈ negSpace (signOp (P v₀)) :=
  map_mem_negSpace_of_commute
    (diagPart_commute (signOp_pencil_mul_self hP (by linarith) hI hv₀)).symm hy

/-- **Equal sign ranks** (Lemma 5.5, first step, by two off-diagonal injections). If `v₀⊥`
is nonzero, `dim U₊ = dim U₋` for the sign spaces of `P(v₀)`. -/
theorem finrank_posSpace_eq_finrank_negSpace [FiniteDimensional ℝ V]
    (hP : ∀ v, (P v).IsSymmetric) (hη : η < 1 / 2)
    (hI : IntervalBounds P (1 - η) (1 + η)) (hv₀ : ‖v₀‖ = 1)
    (hZ : 0 < finrank ℝ (ℝ ∙ v₀)ᗮ) :
    finrank ℝ (posSpace (signOp (P v₀))) = finrank ℝ (negSpace (signOp (P v₀))) := by
  have hη1 : η < 1 := by linarith
  have : Nontrivial (ℝ ∙ v₀)ᗮ := Module.finrank_pos_iff.mp hZ
  obtain ⟨z, hz⟩ := exists_ne (0 : (ℝ ∙ v₀)ᗮ)
  have hR := residualPencil_intervalBounds_eta hP hη1 hI hv₀
  have hc : 0 < (1 - 2 * η) / (1 - η) * ‖z‖ ^ 2 :=
    mul_pos (div_pos (by linarith) (by linarith)) (by positivity)
  apply le_antisymm
  · -- `H_z` maps `U₊` injectively into `U₋`
    exact finrank_le_of_sq_lower_bound
      ((residualPencil P v₀ z) ∘ₗ (posSpace (signOp (P v₀))).subtype) _ hc
      (fun a => (hR z a).1) (fun a => residualPencil_mem_negSpace hP hη1 hI hv₀ z a.2)
  · -- `H_z` maps `U₋` injectively into `U₊`
    exact finrank_le_of_sq_lower_bound
      ((residualPencil P v₀ z) ∘ₗ (negSpace (signOp (P v₀))).subtype) _ hc
      (fun a => (hR z a).1) (fun a => residualPencil_mem_posSpace hP hη1 hI hv₀ z a.2)

/-- **The coefficient space injects into `U₋`** (Lemma 5.5, injectivity of `z ↦ L_z x`). If
`U₊ ≠ 0`, then `dim v₀⊥ ≤ dim U₋`. -/
theorem finrank_orthogonal_le_finrank_negSpace [FiniteDimensional ℝ V]
    (hP : ∀ v, (P v).IsSymmetric) (hη : η < 1 / 2)
    (hI : IntervalBounds P (1 - η) (1 + η)) (hv₀ : ‖v₀‖ = 1)
    (hpos : 0 < finrank ℝ (posSpace (signOp (P v₀)))) :
    finrank ℝ (ℝ ∙ v₀)ᗮ ≤ finrank ℝ (negSpace (signOp (P v₀))) := by
  have hη1 : η < 1 := by linarith
  have : Nontrivial (posSpace (signOp (P v₀))) := Module.finrank_pos_iff.mp hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : posSpace (signOp (P v₀)))
  have hR := residualPencil_intervalBounds_eta hP hη1 hI hv₀
  have hxn : (x : U) ≠ 0 := fun h => hx (Subtype.ext h)
  have hc : 0 < (1 - 2 * η) / (1 - η) * ‖(x : U)‖ ^ 2 :=
    mul_pos (div_pos (by linarith) (by linarith)) (by positivity)
  exact finrank_le_of_sq_lower_bound
    ((LinearMap.applyₗ (x : U)) ∘ₗ residualPencil P v₀) _ hc
    (fun z => by
      have h := (hR z x).1
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.applyₗ_apply_apply]
      linarith)
    (fun z => residualPencil_mem_negSpace hP hη1 hI hv₀ z x.2)


/-- **The coefficient space fills `U₋`** (Lemma 5.5, the surjectivity step of the printed
proof). If `dim v₀⊥ < dim U₋`, pick `x ∈ U₊` and `y ∈ U₋` of squared norm `1/2`, with `y`
orthogonal to every `H_z x`, and put `u = x + y`. Then `|⟪P(z)u, u⟫|² ≤ (η²/(1 − η)) ‖z‖²` on
`v₀⊥` (the cross terms vanish and only the diagonal blocks remain), while
`⟪P(v₀)u, u⟫² ≤ η/2` (the two Rayleigh quotients have opposite signs and squares within
`(1 ± η)/4`). The sum of squares in (5.5) is the squared norm of `v ↦ ⟪P(v)u, u⟫`, hence at
most `η/2 + η²/(1 − η) < 2/3` for `η ≤ 5/14`, a contradiction. -/
theorem finrank_negSpace_le_finrank_orthogonal [FiniteDimensional ℝ V]
    (hP : ∀ v, (P v).IsSymmetric) (hη0 : 0 ≤ η) (hη : η ≤ 5 / 14)
    (hI : IntervalBounds P (1 - η) (1 + η))
    (hsum : ∀ (ι : Type) [Fintype ι] (b : OrthonormalBasis ι ℝ V) (u : U), ‖u‖ = 1 →
      2 / 3 < ∑ i, ⟪P (b i) u, u⟫ ^ 2)
    (hv₀ : ‖v₀‖ = 1) (hpos : 0 < finrank ℝ (posSpace (signOp (P v₀)))) :
    finrank ℝ (negSpace (signOp (P v₀))) ≤ finrank ℝ (ℝ ∙ v₀)ᗮ := by
  have hη1 : η < 1 := by linarith
  by_contra hlt
  rw [not_le] at hlt
  set J := signOp (P v₀) with hJdef
  have hJ : J * J = 1 := signOp_pencil_mul_self hP (by linarith) hI hv₀
  have hJs : J.IsSymmetric := signOp_isSymmetric (hP v₀)
  have hOrth : ∀ a ∈ posSpace J, ∀ c ∈ negSpace J, ⟪a, c⟫ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp (posSpace_isOrtho_negSpace hJs)
  -- a vector `x ∈ U₊` with `‖x‖² = 1/2`
  have : Nontrivial (posSpace J) := Module.finrank_pos_iff.mp hpos
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : posSpace J)
  obtain ⟨x, hxJ, hxn⟩ := exists_mem_norm_sq_eq_half (posSpace J) x₀.2
    (fun h => hx₀ (Subtype.ext h))
  -- the image `S` of `z ↦ H_z x` is a proper subspace of `U₋`; pick `y ∈ U₋ ∩ S⊥`
  set g : (ℝ ∙ v₀)ᗮ →ₗ[ℝ] U := (LinearMap.applyₗ x) ∘ₗ residualPencil P v₀ with hg
  set S := LinearMap.range g
  have hS : finrank ℝ S ≤ finrank ℝ (ℝ ∙ v₀)ᗮ := LinearMap.finrank_range_le g
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (negSpace J) Sᗮ
  have h2 := Submodule.finrank_le (negSpace J ⊔ Sᗮ)
  have h3 := Submodule.finrank_add_finrank_orthogonal S
  have hinf : 0 < finrank ℝ (negSpace J ⊓ Sᗮ : Submodule ℝ U) := by omega
  have : Nontrivial (negSpace J ⊓ Sᗮ : Submodule ℝ U) := Module.finrank_pos_iff.mp hinf
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : (negSpace J ⊓ Sᗮ : Submodule ℝ U))
  obtain ⟨y, hyS, hyn⟩ := exists_mem_norm_sq_eq_half (negSpace J ⊓ Sᗮ) y₀.2
    (fun h => hy₀ (Subtype.ext h))
  have hyJ : y ∈ negSpace J := hyS.1
  have hyperp : ∀ z : (ℝ ∙ v₀)ᗮ, ⟪residualPencil P v₀ z x, y⟫ = 0 := fun z =>
    Submodule.inner_right_of_mem_orthogonal (K := S) ⟨z, rfl⟩ hyS.2
  -- the unit vector `u = x + y`
  set u := x + y with hu
  have hxy : ⟪x, y⟫ = 0 := hOrth x hxJ y hyJ
  have hu1 : ‖u‖ = 1 := by
    have h : ‖u‖ ^ 2 = 1 := by rw [hu, norm_add_sq_real, hxy, hxn, hyn]; norm_num
    have := norm_nonneg u
    nlinarith
  -- the functional `f(v) = ⟪P(v)u, u⟫`
  obtain ⟨f, hfv⟩ : ∃ f : V →ₗ[ℝ] ℝ, ∀ v, f v = ⟪P v u, u⟫ :=
    ⟨(innerₛₗ ℝ u) ∘ₗ (LinearMap.applyₗ u) ∘ₗ P, fun v => by simp [real_inner_comm]⟩
  set b2 := ((1 + η) - (1 - η)) ^ 2 / (4 * (1 - η)) with hb2
  have hb2n : 0 ≤ b2 := div_nonneg (sq_nonneg _) (by linarith)
  -- on `v₀⊥` only the diagonal blocks contribute
  have hfZ : ∀ z : (ℝ ∙ v₀)ᗮ, f z ^ 2 ≤ b2 * ‖z‖ ^ 2 := by
    intro z
    set D := diagPart J (P z)
    set H := offDiagPart J (P z)
    have hHres : ∀ w, H w = residualPencil P v₀ z w := fun _ => rfl
    have hPz : ∀ w, P z w = D w + H w := fun w => by
      rw [← LinearMap.add_apply, diagPart_add_offDiagPart]
    have hDx : D x ∈ posSpace J := diagPart_pencil_mem_posSpace hP hη1 hI hv₀ _ hxJ
    have hDy : D y ∈ negSpace J := diagPart_pencil_mem_negSpace hP hη1 hI hv₀ _ hyJ
    have hHx : H x ∈ negSpace J := residualPencil_mem_negSpace hP hη1 hI hv₀ z hxJ
    have hHy : H y ∈ posSpace J := residualPencil_mem_posSpace hP hη1 hI hv₀ z hyJ
    have z1 : ⟪D x, y⟫ = 0 := hOrth _ hDx _ hyJ
    have z2 : ⟪H x, x⟫ = 0 := by rw [real_inner_comm]; exact hOrth _ hxJ _ hHx
    have z3 : ⟪H x, y⟫ = 0 := by rw [hHres]; exact hyperp z
    have z4 : ⟪D y, x⟫ = 0 := by rw [real_inner_comm]; exact hOrth _ hxJ _ hDy
    have z5 : ⟪H y, x⟫ = 0 := by
      rw [hHres, residualPencil_isSymmetric hP z y x, real_inner_comm, hyperp z]
    have z6 : ⟪H y, y⟫ = 0 := hOrth _ hHy _ hyJ
    have hval : f z = ⟪D x, x⟫ + ⟪D y, y⟫ := by
      rw [hfv, hu, map_add, hPz, hPz]
      simp only [inner_add_left, inner_add_right, z1, z2, z3, z4, z5, z6]
      ring
    have hDxb := diagPart_pencil_norm_sq_le hP (by linarith) hI hv₀ z x
    have hDyb := diagPart_pencil_norm_sq_le hP (by linarith) hI hv₀ z y
    have c1 := real_inner_sq_le_norm_sq_mul_norm_sq (D x) x
    have c2 := real_inner_sq_le_norm_sq_mul_norm_sq (D y) y
    rw [hxn] at hDxb c1
    rw [hyn] at hDyb c2
    rw [hval]
    nlinarith [sq_nonneg (⟪D x, x⟫ - ⟪D y, y⟫)]
  -- at `v₀` the two Rayleigh quotients nearly cancel
  have hf0 : f v₀ ^ 2 ≤ η / 2 := by
    set B := P v₀
    have hcomm : B * J = J * B := (signOp_mul_comm (hP v₀)).symm
    have hBx : B x ∈ posSpace J := map_mem_posSpace_of_commute hcomm hxJ
    have hBy : B y ∈ negSpace J := map_mem_negSpace_of_commute hcomm hyJ
    have hlow : ∀ w, (1 - η) * ‖w‖ ^ 2 ≤ ‖B w‖ ^ 2 := fun w => by
      simpa [hv₀] using (hI v₀ w).1
    have hup : ∀ w, ‖B w‖ ^ 2 ≤ (1 + η) * ‖w‖ ^ 2 := fun w => by
      simpa [hv₀] using (hI v₀ w).2
    have hJBx : J (B x) = B x := (mem_posSpace).mp hBx
    have hJBy : J (B y) = -B y := (mem_negSpace).mp hBy
    have ha1 := sqrt_mul_norm_sq_le_inner_signOp (hP v₀) hlow x
    have ha1' := mul_norm_pow_four_le_inner_signOp_sq (hP v₀) (by linarith) hlow x
    have ha2 := sqrt_mul_norm_sq_le_inner_signOp (hP v₀) hlow y
    have ha2' := mul_norm_pow_four_le_inner_signOp_sq (hP v₀) (by linarith) hlow y
    rw [← hJdef, hJBx] at ha1 ha1'
    rw [← hJdef, hJBy, inner_neg_left] at ha2 ha2'
    have c1 := real_inner_sq_le_norm_sq_mul_norm_sq (B x) x
    have c2 := real_inner_sq_le_norm_sq_mul_norm_sq (B y) y
    have u1 := hup x
    have u2 := hup y
    have hx4 : ‖x‖ ^ 4 = 1 / 4 := by rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, hxn]; norm_num
    have hy4 : ‖y‖ ^ 4 = 1 / 4 := by rw [show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring, hyn]; norm_num
    rw [hx4] at ha1'
    rw [hy4] at ha2'
    rw [hxn] at ha1 c1 u1
    rw [hyn] at ha2 c2 u2
    have hval : f v₀ = ⟪B x, x⟫ - (-⟪B y, y⟫) := by
      have o1 : ⟪B x, y⟫ = 0 := hOrth _ hBx _ hyJ
      have o2 : ⟪B y, x⟫ = 0 := by rw [real_inner_comm]; exact hOrth _ hxJ _ hBy
      rw [hfv, hu, map_add]
      simp only [inner_add_left, inner_add_right]
      change ⟪B x, x⟫ + ⟪B y, x⟫ + (⟪B x, y⟫ + ⟪B y, y⟫) = _
      rw [o1, o2]
      ring
    set a₁ := ⟪B x, x⟫
    set a₂ := -⟪B y, y⟫
    have hs : 0 ≤ Real.sqrt (1 - η) := Real.sqrt_nonneg _
    have ha1n : 0 ≤ a₁ := le_trans (by positivity) ha1
    have ha2n : 0 ≤ a₂ := le_trans (by positivity) ha2
    have ha2sq : (-⟪B y, y⟫) ^ 2 = ⟪B y, y⟫ ^ 2 := neg_sq _
    have hA1 : a₁ ^ 2 ≤ (1 + η) / 4 := by nlinarith
    have hA2 : a₂ ^ 2 ≤ (1 + η) / 4 := by nlinarith
    rw [hval]
    have e : (a₁ - a₂) ^ 2 = a₁ ^ 2 - 2 * (a₁ * a₂) + a₂ ^ 2 := by ring
    rw [e]
    rcases le_total a₁ a₂ with h | h
    · have k := mul_nonneg (sub_nonneg.2 h) ha1n
      have k' : (a₂ - a₁) * a₁ = a₁ * a₂ - a₁ ^ 2 := by ring
      linarith
    · have k := mul_nonneg (sub_nonneg.2 h) ha2n
      have k' : (a₁ - a₂) * a₂ = a₁ * a₂ - a₂ ^ 2 := by ring
      linarith
  -- the sum of squares is the squared norm of `f`
  set bV := stdOrthonormalBasis ℝ V
  have hS2 := hsum _ bV u hu1
  set w : V := ∑ i, f (bV i) • bV i with hw
  have hwv : ∀ v, ⟪w, v⟫ = f v := by
    intro v
    have hr : f v = ∑ i, ⟪bV i, v⟫ * f (bV i) := by
      conv_lhs => rw [← bV.sum_repr' v]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [hr, hw, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, mul_comm]
  have hwn : ‖w‖ ^ 2 = ∑ i, ⟪P (bV i) u, u⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hwv, hw, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hfv, sq]
  set c := ⟪v₀, w⟫
  set wZ := w - c • v₀ with hwZ
  have hwZ0 : ⟪v₀, wZ⟫ = 0 := by
    rw [hwZ, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv₀]; ring
  have hwZmem : wZ ∈ (ℝ ∙ v₀)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hwZ0
  have hc : c = f v₀ := by rw [← hwv v₀]; exact real_inner_comm _ _
  have hwZn : ‖wZ‖ ^ 2 = ‖w‖ ^ 2 - c ^ 2 := by
    rw [hwZ, norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, hv₀,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hfwZ : f wZ = ‖w‖ ^ 2 - c ^ 2 := by
    rw [← hwv, hwZ, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm]
    ring
  have hZb := hfZ ⟨wZ, hwZmem⟩
  have hnorm : ‖(⟨wZ, hwZmem⟩ : (ℝ ∙ v₀)ᗮ)‖ = ‖wZ‖ := rfl
  simp only [hnorm] at hZb
  rw [hfwZ, ← hwZn] at hZb
  have hs : ‖wZ‖ ^ 2 ≤ b2 := by
    have hs0 : 0 ≤ ‖wZ‖ ^ 2 := by positivity
    rcases hs0.eq_or_lt with h0 | hlt0
    · rw [← h0]; exact hb2n
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact hZb) hlt0
  have hb2le : b2 ≤ 5 / 9 * η := by
    rw [hb2, div_le_iff₀ (by linarith)]
    nlinarith
  rw [hc] at hwZn
  have hsum' : ∑ i, ⟪P (bV i) u, u⟫ ^ 2 ≤ η / 2 + 5 / 9 * η := by linarith
  linarith

/-- **The three equal ranks** (Lemma 5.5, rank part). For a nearly isometric symmetric pencil
with constant `η ≤ 5/14` and the sum-of-squares bound of (5.5), `dim V ≥ 2` and `U ≠ 0`, at
every unit `v₀` the sign spaces `U₊`, `U₋` of `P(v₀)` and `v₀⊥` have one common dimension `m`,
with `dim U = 2m` and `dim V = m + 1`. -/
theorem pencil_ranks [FiniteDimensional ℝ V] (hP : ∀ v, (P v).IsSymmetric) (hη0 : 0 ≤ η)
    (hη : η ≤ 5 / 14) (hI : IntervalBounds P (1 - η) (1 + η))
    (hsum : ∀ (ι : Type) [Fintype ι] (b : OrthonormalBasis ι ℝ V) (u : U), ‖u‖ = 1 →
      2 / 3 < ∑ i, ⟪P (b i) u, u⟫ ^ 2)
    (hv₀ : ‖v₀‖ = 1) (hV : 2 ≤ finrank ℝ V) (hU : 0 < finrank ℝ U) :
    finrank ℝ U = 2 * finrank ℝ (posSpace (signOp (P v₀))) ∧
      finrank ℝ (negSpace (signOp (P v₀))) = finrank ℝ (posSpace (signOp (P v₀))) ∧
      finrank ℝ (ℝ ∙ v₀)ᗮ = finrank ℝ (posSpace (signOp (P v₀))) ∧
      finrank ℝ V = finrank ℝ (posSpace (signOp (P v₀))) + 1 := by
  have hv₀ne : v₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hv₀; exact zero_ne_one hv₀
  have hZV : finrank ℝ (ℝ ∙ v₀) + finrank ℝ (ℝ ∙ v₀)ᗮ = finrank ℝ V :=
    Submodule.finrank_add_finrank_orthogonal _
  rw [finrank_span_singleton hv₀ne] at hZV
  have hJ := signOp_pencil_mul_self hP (by linarith) hI hv₀
  have hpn := Submodule.finrank_add_eq_of_isCompl (isCompl_posSpace_negSpace hJ)
  have heq := finrank_posSpace_eq_finrank_negSpace hP (by linarith) hI hv₀ (by omega)
  have hpos : 0 < finrank ℝ (posSpace (signOp (P v₀))) := by omega
  have h1 := finrank_orthogonal_le_finrank_negSpace hP (by linarith) hI hv₀ hpos
  have h2 := finrank_negSpace_le_finrank_orthogonal hP hη0 hη hI hsum hv₀ hpos
  refine ⟨by omega, by omega, by omega, by omega⟩

end Pencil

/-! ### Lemma 5.5 -/

/-- **Lemma 5.5 from the dimension step.** For every unit maximizer `e` and every frame
carrying the split, block, pencil and sharp pencil specifications, the product of Lemma 5.5
exists, as specified by `ProductSpec`:
`p = 2m`, `q = m + 1`, `n = 3m + 2`, the three carriers `U₊`, `U₋`, `v₀⊥`
of each unit `v₀` have dimension `m`, the projected product `(z, x) ↦ π₋ P(z) x` satisfies
(5.7) with `η = 5δ`, and `m ∈ {1, 2, 4, 8}` by the dimension step applied to the pencil
with `B = 1.205` (in the paper, Bott and Milnor 1958, Corollary 1, or Adams 1962,
Theorem 1.1, through Theorem 4.2). -/
theorem productRule_of (hdim : PencilDimRule) : ProductRule := by
  intro E _ _ _ T δ e F hSt hmax hsplit _ hpen hsharp
  obtain ⟨-, -, hdev, hδ⟩ := hSt
  have hδ0 : 0 ≤ δ := le_trans (deviation_nonneg T) hdev
  obtain ⟨hV2, hpenb, hsum⟩ := hpen
  have hU0 : 0 < finrank ℝ F.U := hsplit.2.2.2.2.2.2.2.2.2.2
  set η := 5 * δ with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hη : η ≤ 5 / 14 := by rw [hηdef]; linarith
  have hη1 : η < 1 := by linarith
  have hI : IntervalBounds F.pencil (1 - η) (1 + η) := by
    intro v u
    have h := abs_le.mp (hpenb v u)
    constructor <;> nlinarith [h.1, h.2]
  have hP := F.pencil_isSymmetric
  -- a unit vector of `V`, fixing `m`
  set bV := stdOrthonormalBasis ℝ F.V
  have hv₁ : ‖bV ⟨0, by omega⟩‖ = 1 := bV.orthonormal.1 _
  obtain ⟨hp, -, -, hq⟩ := pencil_ranks hP hη0 hη hI hsum hv₁ hV2 hU0
  set m := finrank ℝ (posSpace (signOp (F.pencil (bV ⟨0, by omega⟩))))
  have hm : 0 < m := by omega
  have hn := F.finrank_add_finrank_add_one (fun h => by
    have h1 := hmax.1; rw [h, norm_zero] at h1; exact zero_ne_one h1)
  have hlist := hdim F.U F.V m (1205 / 1000) F.pencil hm (by norm_num) hp hq hP hsharp.2.2
  refine ⟨m, hm, hp, hq, by omega, hlist, ?_, ?_⟩
  · unfold allowed; rcases hlist with h | h | h | h <;> omega
  intro v₀ hv₀
  obtain ⟨hp', hn', hz', -⟩ := pencil_ranks hP hη0 hη hI hsum hv₀ hV2 hU0
  have hR := residualPencil_intervalBounds_eta hP hη1 hI hv₀
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro z hz x hx
  set zz : (ℝ ∙ v₀)ᗮ := ⟨z, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz⟩
  have hproj := starProjection_negSpace_pencil hP hη1 hI hv₀ zz hx
  have hzz : ‖zz‖ = ‖z‖ := rfl
  have hb := hR zz x
  rw [hzz] at hb
  change (negSpace (signOp (F.pencil v₀))).starProjection (F.pencil (zz : F.V) x) = _ at hproj
  rw [hproj]
  have hlow : 1 - η / (1 - η) = (1 - 2 * η) / (1 - η) := by
    have : (1 - η) ≠ 0 := by linarith
    field_simp
    ring
  have hratio : η ≤ η / (1 - η) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  set s := ‖z‖ ^ 2 * ‖x‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hb1 : (1 - 2 * η) / (1 - η) * s ≤ ‖residualPencil F.pencil v₀ zz x‖ ^ 2 := by
    rw [hs, ← mul_assoc]; exact hb.1
  have hb2 : ‖residualPencil F.pencil v₀ zz x‖ ^ 2 ≤ (1 + η) * s := by
    rw [hs, ← mul_assoc]; exact hb.2
  rw [hlow]
  refine ⟨⟨by rw [mul_assoc]; exact hb1, by rw [mul_assoc]; exact hb2⟩, ?_⟩
  rw [mul_assoc, abs_le]
  have hk : η * s ≤ η / (1 - η) * s := mul_le_mul_of_nonneg_right hratio hs0
  have hl : (1 - 2 * η) / (1 - η) * s = s - η / (1 - η) * s := by rw [← hlow]; ring
  constructor <;> linarith

/-- **Lemma 5.5**, with the dimension step proved. -/
theorem productRule : ProductRule := productRule_of pencilDimRule

end

end CubicRigidity
