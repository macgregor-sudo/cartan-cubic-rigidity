module

public import CubicRigidity.Tools.SignStep

/-!
# The dimension bound for a nearly isometric symmetric pencil

Let `U`, `V` be finite-dimensional real inner product spaces with `finrank U = 2 m` and
`finrank V = m + 1`, `0 < m`, `0 < B`, and let `P : V →ₗ[ℝ] Module.End ℝ U` have symmetric values with
`0.69 B ‖v‖² ‖u‖² ≤ ‖P v u‖² ≤ B ‖v‖² ‖u‖²`. Then `m ∈ {1, 2, 4, 8}`
(`CubicRigidity.pencil_dim`).

For an exact pencil (`P v ^ 2 = ‖v‖²`) this is a consequence of the classification of real
Clifford modules, or of Adams's theorem on vector fields on spheres (Adams 1962, Theorem 1.1).
Here only linear algebra is used:

* Treat one coefficient direction at a time with the sign step of
  `CubicRigidity.Tools.SignStep` (`CubicRigidity.exists_repair`). Up to five steps give successive
  lower ratios `.69 → .65 → .60 → .53 → .42 → .21`. They produce pairwise anticommuting
  symmetric involutions and a residual pencil, on the directions not yet treated, anticommuting
  with them. Its slices at
  nonzero parameters remain nonsingular.
* For `m ≥ 3`, `I = J₂ J₃` and `K = J₂ J₄` are anticommuting skew complex structures on the
  `+1` space of `J₁`, which has dimension `m`; quaternionic four-frames `x, I x, K x, I K x`
  with invariant orthogonal complement give `m = 4` or `m ≥ 8`
  (`CubicRigidity.finrank_eq_zero_or_four_or_eight_le`).
* For `m ≥ 5`, `Ω = J₁ J₂ J₃ J₄` is an involution commuting with `J₅` and with every residual
  slice. The residual slices exchange the two sign spaces of `J₅` inside the `+1` space of `Ω`
  and are injective, so evaluation at one nonzero vector gives `2 (m - 4) ≤ m`, i.e. `m ≤ 8`
  (`CubicRigidity.two_mul_finrank_le_of_exchange`).

No general Clifford classification or divisibility theorem is needed.
-/

@[expose] public section

namespace CubicRigidity

open Module RealInnerProductSpace

/-! ### Products of anticommuting elements of a ring -/

section RingLemmas

variable {R : Type*} [Ring R] {K A B : R}

/-- Reversing an anticommutation relation. -/
theorem anticomm_symm (h : K * A = -(A * K)) : A * K = -(K * A) := by
  rw [h, neg_neg]

/-- An element anticommuting with `A` and `B` commutes with `A B`. -/
theorem comm_mul_of_anticomm (hA : K * A = -(A * K)) (hB : K * B = -(B * K)) :
    K * (A * B) = A * B * K := by
  rw [← mul_assoc, hA, neg_mul, mul_assoc, hB, mul_neg, neg_neg, mul_assoc]

/-- An element commuting with `A` and `B` commutes with `A B`. -/
theorem comm_mul_of_comm (hA : K * A = A * K) (hB : K * B = B * K) :
    K * (A * B) = A * B * K := by
  rw [← mul_assoc, hA, mul_assoc, hB, mul_assoc]

/-- An element commuting with `A` and anticommuting with `B` anticommutes with `A B`. -/
theorem anticomm_mul_of_comm_anticomm (hA : K * A = A * K) (hB : K * B = -(B * K)) :
    K * (A * B) = -(A * B * K) := by
  rw [← mul_assoc, hA, mul_assoc, hB, mul_neg, mul_assoc]

/-- An element anticommuting with `A` and commuting with `B` anticommutes with `A B`. -/
theorem anticomm_mul_of_anticomm_comm (hA : K * A = -(A * K)) (hB : K * B = B * K) :
    K * (A * B) = -(A * B * K) := by
  rw [← mul_assoc, hA, neg_mul, mul_assoc, hB, mul_assoc]

/-- The product of two anticommuting involutions squares to `-1`. -/
theorem mul_mul_self_of_anticomm (hA : A * A = 1) (hB : B * B = 1) (h : B * A = -(A * B)) :
    A * B * (A * B) = -1 := by
  calc A * B * (A * B) = A * (B * A) * B := by simp only [mul_assoc]
    _ = -(A * A * (B * B)) := by rw [h]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [hA, hB, one_mul]

/-- The product of two commuting elements of square `-1` is an involution. -/
theorem mul_mul_self_of_comm (hA : A * A = -1) (hB : B * B = -1) (h : A * B = B * A) :
    A * B * (A * B) = 1 := by
  calc A * B * (A * B) = A * (B * A) * B := by simp only [mul_assoc]
    _ = A * A * (B * B) := by rw [← h]; simp only [mul_assoc]
    _ = 1 := by rw [hA, hB]; simp

/-- With `A` an involution and `A, B, C` pairwise anticommuting, `A C` and `A B`
anticommute. -/
theorem mul_anticomm_of_anticomm {C : R} (hA : A * A = 1) (hAB : B * A = -(A * B))
    (hAC : C * A = -(A * C)) (hBC : C * B = -(B * C)) :
    A * C * (A * B) = -(A * B * (A * C)) := by
  have h1 : A * C * (A * B) = -(C * B) := by
    calc A * C * (A * B) = A * (C * A) * B := by simp only [mul_assoc]
      _ = -(A * A * (C * B)) := by rw [hAC]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(C * B) := by rw [hA, one_mul]
  have h2 : A * B * (A * C) = -(B * C) := by
    calc A * B * (A * C) = A * (B * A) * C := by simp only [mul_assoc]
      _ = -(A * A * (B * C)) := by rw [hAB]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(B * C) := by rw [hA, one_mul]
  rw [h1, h2, hBC]

end RingLemmas

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-! ### Skew operators and quaternionic frames -/

section Frames

/-- A skew-adjoint operator: `⟪A x, y⟫ = -⟪x, A y⟫`. -/
def IsSkew (A : Module.End ℝ U) : Prop := ∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫

/-- A skew operator is orthogonal to the identity: `⟪A x, x⟫ = 0`. -/
theorem IsSkew.inner_self {A : Module.End ℝ U} (hA : IsSkew A) (x : U) : ⟪A x, x⟫ = 0 := by
  have h := hA x x
  have h2 := real_inner_comm x (A x)
  linarith

/-- The product of two anticommuting symmetric operators is skew. -/
theorem isSkew_mul_of_anticomm {A B : Module.End ℝ U} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (h : B * A = -(A * B)) : IsSkew (A * B) := by
  intro x y
  rw [mul_apply_eq_comp, hA, hB, ← mul_apply_eq_comp B A, h, LinearMap.neg_apply,
    inner_neg_right]

/-- The product of two anticommuting skew operators is skew. -/
theorem isSkew_mul_of_skew {A B : Module.End ℝ U} (hA : IsSkew A) (hB : IsSkew B)
    (h : B * A = -(A * B)) : IsSkew (A * B) := by
  intro x y
  rw [mul_apply_eq_comp, hA, hB, ← mul_apply_eq_comp B A, h, LinearMap.neg_apply,
    inner_neg_right, neg_neg]

/-- If a skew operator preserves `S`, it preserves `Sᗮ`. -/
theorem IsSkew.mem_orthogonal {A : Module.End ℝ U} (hA : IsSkew A) {S : Submodule ℝ U}
    (hS : ∀ y ∈ S, A y ∈ S) {w : U} (hw : w ∈ Sᗮ) : A w ∈ Sᗮ := by
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro u hu
  have := hA u w
  rw [hw _ (hS u hu)] at this
  linarith

variable {I K : Module.End ℝ U}

/-- An operator of square `-1` applied twice is `-1`. -/
theorem apply_apply_of_mul_self {A : Module.End ℝ U} (h : A * A = -1) (x : U) :
    A (A x) = -x := by
  rw [← mul_apply_eq_comp, h]; simp

/-- The quaternionic four-frame `x, I x, K x, I K x`. -/
def quatFrame (I K : Module.End ℝ U) (x : U) : Fin 4 → U := ![x, I x, K x, I (K x)]

/-- The span of the quaternionic four-frame at `x`. -/
def quatSpan (I K : Module.End ℝ U) (x : U) : Submodule ℝ U :=
  Submodule.span ℝ (Set.range (quatFrame I K x))

/-- Each frame vector lies in the quaternionic span. -/
theorem quatFrame_mem (x : U) (i : Fin 4) : quatFrame I K x i ∈ quatSpan I K x :=
  Submodule.subset_span ⟨i, rfl⟩

variable (hI : IsSkew I) (hK : IsSkew K) (hII : I * I = -1) (hKK : K * K = -1)
  (hKI : K * I = -(I * K))
include hI hK hII hKK hKI

/-- For anticommuting skew complex structures `I`, `K` and `x ≠ 0`, the vectors
`x, I x, K x, I K x` are linearly independent (they are pairwise orthogonal and nonzero). -/
theorem linearIndependent_quatFrame {x : U} (hx : x ≠ 0) :
    LinearIndependent ℝ (quatFrame I K x) := by
  have hinj : ∀ {A : Module.End ℝ U}, A * A = -1 → ∀ {y : U}, y ≠ 0 → A y ≠ 0 := by
    intro A hA y hy h0
    apply hy
    have := apply_apply_of_mul_self hA y
    rw [h0, map_zero] at this
    exact neg_eq_zero.mp this.symm
  have hIK : IsSkew (I * K) := isSkew_mul_of_skew hI hK hKI
  have o01 : ⟪x, I x⟫ = 0 := by rw [real_inner_comm]; exact hI.inner_self x
  have o02 : ⟪x, K x⟫ = 0 := by rw [real_inner_comm]; exact hK.inner_self x
  have o03 : ⟪x, I (K x)⟫ = 0 := by rw [real_inner_comm]; exact hIK.inner_self x
  have o12 : ⟪I x, K x⟫ = 0 := by rw [hI, o03, neg_zero]
  have o13 : ⟪I x, I (K x)⟫ = 0 := by
    rw [hI, apply_apply_of_mul_self hII, inner_neg_right, o02, neg_zero, neg_zero]
  have o23 : ⟪K x, I (K x)⟫ = 0 := by rw [real_inner_comm]; exact hI.inner_self (K x)
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) (fun i j hij => ?_)
  · fin_cases i
    · exact hx
    · exact hinj hII hx
    · exact hinj hKK hx
    · exact hinj hII (hinj hKK hx)
  · fin_cases i <;> fin_cases j <;> simp [quatFrame] at hij ⊢ <;>
      first
      | assumption
      | (rwa [real_inner_comm])

/-- The quaternionic span at `x ≠ 0` has dimension four. -/
theorem finrank_quatSpan {x : U} (hx : x ≠ 0) : finrank ℝ (quatSpan I K x) = 4 := by
  rw [quatSpan, finrank_span_eq_card (linearIndependent_quatFrame hI hK hII hKK hKI hx)]
  simp

omit hI hK in
/-- The quaternionic span at `x` is invariant under `I` and `K`. -/
theorem quatSpan_invariant (x : U) :
    ∀ y ∈ quatSpan I K x, I y ∈ quatSpan I K x ∧ K y ∈ quatSpan I K x := by
  have hKIx : ∀ y, K (I y) = -I (K y) := fun y => by
    rw [← mul_apply_eq_comp, hKI]; simp
  have gen : ∀ i, I (quatFrame I K x i) ∈ quatSpan I K x ∧
      K (quatFrame I K x i) ∈ quatSpan I K x := by
    intro i
    fin_cases i
    · exact ⟨quatFrame_mem x 1, quatFrame_mem x 2⟩
    · show I (I x) ∈ quatSpan I K x ∧ K (I x) ∈ quatSpan I K x
      refine ⟨?_, ?_⟩
      · rw [apply_apply_of_mul_self hII]; exact neg_mem (quatFrame_mem x 0)
      · rw [hKIx]; exact neg_mem (quatFrame_mem x 3)
    · show I (K x) ∈ quatSpan I K x ∧ K (K x) ∈ quatSpan I K x
      refine ⟨quatFrame_mem x 3, ?_⟩
      rw [apply_apply_of_mul_self hKK]; exact neg_mem (quatFrame_mem x 0)
    · show I (I (K x)) ∈ quatSpan I K x ∧ K (I (K x)) ∈ quatSpan I K x
      refine ⟨?_, ?_⟩
      · rw [apply_apply_of_mul_self hII]; exact neg_mem (quatFrame_mem x 2)
      · rw [hKIx, apply_apply_of_mul_self hKK, map_neg, neg_neg]; exact quatFrame_mem x 1
  have key : quatSpan I K x ≤ (quatSpan I K x).comap I ⊓ (quatSpan I K x).comap K := by
    conv_lhs => rw [quatSpan]
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_inf.mpr ⟨(gen i).1, (gen i).2⟩
  intro y hy
  exact ⟨(key hy).1, (key hy).2⟩

variable [FiniteDimensional ℝ U]

/-- A nonzero subspace invariant under anticommuting skew complex structures `I`, `K` has
dimension at least four. -/
theorem four_le_finrank {S : Submodule ℝ U} (hS : ∀ y ∈ S, I y ∈ S ∧ K y ∈ S)
    (h : 0 < finrank ℝ S) : 4 ≤ finrank ℝ S := by
  have hne : S ≠ ⊥ := by rintro rfl; simp at h
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hle : quatSpan I K x ≤ S := by
    rw [quatSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hxS
    · exact (hS x hxS).1
    · exact (hS x hxS).2
    · exact (hS _ (hS x hxS).2).1
  rw [← finrank_quatSpan hI hK hII hKK hKI hx0]
  exact Submodule.finrank_mono hle

/-- A subspace of dimension greater than four invariant under anticommuting skew complex
structures `I`, `K` has dimension at least eight: a second quaternionic frame fits in the
orthogonal complement of the first. -/
theorem eight_le_finrank {S : Submodule ℝ U} (hS : ∀ y ∈ S, I y ∈ S ∧ K y ∈ S)
    (h : 4 < finrank ℝ S) : 8 ≤ finrank ℝ S := by
  have hne : S ≠ ⊥ := by rintro rfl; simp at h
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set F := quatSpan I K x with hF
  have hFS : F ≤ S := by
    rw [hF, quatSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hxS
    · exact (hS x hxS).1
    · exact (hS x hxS).2
    · exact (hS _ (hS x hxS).2).1
  have hF4 : finrank ℝ F = 4 := finrank_quatSpan hI hK hII hKK hKI hx0
  have hFinv := quatSpan_invariant hII hKK hKI x
  set T := S ⊓ Fᗮ with hT
  have hTinv : ∀ y ∈ T, I y ∈ T ∧ K y ∈ T := by
    intro y hy
    exact ⟨⟨(hS y hy.1).1, hI.mem_orthogonal (fun z hz => (hFinv z hz).1) hy.2⟩,
      ⟨(hS y hy.1).2, hK.mem_orthogonal (fun z hz => (hFinv z hz).2) hy.2⟩⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S Fᗮ
  have hsup : finrank ℝ (S ⊔ Fᗮ : Submodule ℝ U) ≤ finrank ℝ U := Submodule.finrank_le _
  have horth := Submodule.finrank_add_finrank_orthogonal F
  have hTpos : 0 < finrank ℝ T := by rw [hT]; omega
  have hT4 := four_le_finrank hI hK hII hKK hKI hTinv hTpos
  have hbot : F ⊓ T = ⊥ := by
    rw [eq_bot_iff]
    calc F ⊓ T ≤ F ⊓ Fᗮ := inf_le_inf_left _ inf_le_right
      _ = ⊥ := Submodule.inf_orthogonal_eq_bot F
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq F T
  rw [hbot, finrank_bot] at h2
  have h3 : finrank ℝ (F ⊔ T : Submodule ℝ U) ≤ finrank ℝ S :=
    Submodule.finrank_mono (sup_le hFS inf_le_left)
  omega

/-- The quaternionic dimension count: a subspace invariant under anticommuting skew complex
structures has dimension `0`, `4`, or at least `8`. -/
theorem finrank_eq_zero_or_four_or_eight_le {S : Submodule ℝ U}
    (hS : ∀ y ∈ S, I y ∈ S ∧ K y ∈ S) :
    finrank ℝ S = 0 ∨ finrank ℝ S = 4 ∨ 8 ≤ finrank ℝ S := by
  rcases Nat.eq_zero_or_pos (finrank ℝ S) with h | h
  · exact Or.inl h
  · have h4 := four_le_finrank hI hK hII hKK hKI hS h
    rcases Nat.lt_or_ge 4 (finrank ℝ S) with h' | h'
    · exact Or.inr (Or.inr (eight_le_finrank hI hK hII hKK hKI hS h'))
    · exact Or.inr (Or.inl (by omega))

end Frames

/-! ### Dimensions of sign spaces -/

section SignSpaceDims

variable [FiniteDimensional ℝ U]

/-- An injective operator mapping `S` into `T` gives `finrank S ≤ finrank T`. -/
theorem finrank_le_of_mapsTo (A : Module.End ℝ U) {S T : Submodule ℝ U}
    (hmap : ∀ x ∈ S, A x ∈ T) (hinj : ∀ x, A x = 0 → x = 0) :
    finrank ℝ S ≤ finrank ℝ T := by
  let f : S →ₗ[ℝ] T := LinearMap.codRestrict T (A.domRestrict S) (fun x => hmap x x.2)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y hxy
  have h : A ((x : U) - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hxy
  exact Subtype.ext (sub_eq_zero.mp (hinj _ h))

omit [FiniteDimensional ℝ U] in
/-- An involution applied twice is the identity. -/
theorem apply_apply_of_mul_self_one {A : Module.End ℝ U} (h : A * A = 1) (x : U) :
    A (A x) = x := by
  rw [← mul_apply_eq_comp, h, one_apply_eq_self]

/-- If an involution `K` anticommutes with an involution `J` and `finrank U = 2 m`, both sign
spaces of `J` have dimension `m` (`K` exchanges them injectively). -/
theorem finrank_posSpace_of_anticomm {J K : Module.End ℝ U} (hJ : J * J = 1) (hK : K * K = 1)
    (hKJ : K * J = -(J * K)) {m : ℕ} (hU : finrank ℝ U = 2 * m) :
    finrank ℝ (posSpace J) = m := by
  have hinj : ∀ x, K x = 0 → x = 0 := fun x h0 => by
    rw [← apply_apply_of_mul_self_one hK x, h0, map_zero]
  have h1 := finrank_le_of_mapsTo K (fun x hx => map_mem_negSpace_of_anticommute hKJ hx) hinj
  have h2 := finrank_le_of_mapsTo K (fun x hx => map_mem_posSpace_of_anticommute hKJ hx) hinj
  have h3 := Submodule.finrank_add_eq_of_isCompl (isCompl_posSpace_negSpace hJ)
  omega

/-- For an involution `J` preserving `H`, the two sign spaces of `J` inside `H` have dimensions
adding up to `finrank H`. -/
theorem finrank_inf_posSpace_add_inf_negSpace {J : Module.End ℝ U} (hJ : J * J = 1)
    {H : Submodule ℝ U} (hH : ∀ x ∈ H, J x ∈ H) :
    finrank ℝ (H ⊓ posSpace J : Submodule ℝ U) + finrank ℝ (H ⊓ negSpace J : Submodule ℝ U) =
      finrank ℝ H := by
  have key := Submodule.finrank_sup_add_finrank_inf_eq (H ⊓ posSpace J) (H ⊓ negSpace J)
  have hbot : (H ⊓ posSpace J) ⊓ (H ⊓ negSpace J) = ⊥ := by
    rw [eq_bot_iff]
    calc (H ⊓ posSpace J) ⊓ (H ⊓ negSpace J) ≤ posSpace J ⊓ negSpace J :=
          inf_le_inf inf_le_right inf_le_right
      _ = ⊥ := (isCompl_posSpace_negSpace hJ).inf_eq_bot
  have hsup : (H ⊓ posSpace J) ⊔ (H ⊓ negSpace J) = H := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun h hh => ?_
    have hp : (1 / 2 : ℝ) • (h + J h) ∈ H ⊓ posSpace J := by
      refine Submodule.mem_inf.mpr ⟨H.smul_mem _ (H.add_mem hh (hH h hh)), ?_⟩
      rw [mem_posSpace, map_smul, map_add, apply_apply_of_mul_self_one hJ, add_comm]
    have hn : (1 / 2 : ℝ) • (h - J h) ∈ H ⊓ negSpace J := by
      refine Submodule.mem_inf.mpr ⟨H.smul_mem _ (H.sub_mem hh (hH h hh)), ?_⟩
      rw [mem_negSpace, map_smul, map_sub, apply_apply_of_mul_self_one hJ, ← smul_neg,
        neg_sub]
    have := Submodule.add_mem_sup hp hn
    convert this using 1
    module
  rw [hbot, hsup, finrank_bot, add_zero] at key
  exact key.symm

end SignSpaceDims

/-! ### The evaluation count -/

section Evaluation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A pencil with a positive lower bound has injective evaluation at a nonzero argument. -/
theorem apply_ne_zero_of_bounds {P : V →ₗ[ℝ] Module.End ℝ U} {a B : ℝ} (ha : 0 < a)
    (hB : 0 < B) (h : Bounds P a B) {z : V} (hz : z ≠ 0) {x : U} (hx : x ≠ 0) :
    P z x ≠ 0 := by
  have hv := (h z x).1
  have hpos : 0 < a * B * ‖z‖ ^ 2 * ‖x‖ ^ 2 := by positivity
  intro hzero
  rw [hzero, norm_zero] at hv
  linarith

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Evaluation `z ↦ P z x` into a subspace containing its values is injective for `x ≠ 0`, so
`finrank V ≤ finrank S`. -/
theorem finrank_le_of_evaluation (P : V →ₗ[ℝ] Module.End ℝ U) (S : Submodule ℝ U) (x : U)
    (hmap : ∀ z, P z x ∈ S) (hinj : ∀ z, z ≠ 0 → P z x ≠ 0) :
    finrank ℝ V ≤ finrank ℝ S := by
  let f : V →ₗ[ℝ] S := (P.flip x).codRestrict S hmap
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro z w he
  by_contra hne
  apply hinj (z - w) (sub_ne_zero.mpr hne)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact congrArg Subtype.val he

omit [FiniteDimensional ℝ V] in
/-- The residual count. If a pencil with positive lower bound maps `S` into `R` and `R` into `S`
(at every coefficient), `S` and `R` are not both zero, and the coefficient space is nonzero,
then `2 finrank V ≤ finrank S + finrank R`. -/
theorem two_mul_finrank_le_of_exchange (P : V →ₗ[ℝ] Module.End ℝ U) {a B : ℝ} (ha : 0 < a)
    (hB : 0 < B) (h : Bounds P a B) (S R : Submodule ℝ U)
    (hSR : ∀ x ∈ S, ∀ z, P z x ∈ R) (hRS : ∀ x ∈ R, ∀ z, P z x ∈ S)
    (hV : 0 < finrank ℝ V) (hSRpos : 0 < finrank ℝ S + finrank ℝ R) :
    2 * finrank ℝ V ≤ finrank ℝ S + finrank ℝ R := by
  have aux : ∀ (A D : Submodule ℝ U), 0 < finrank ℝ A →
      (∀ x ∈ A, ∀ z, P z x ∈ D) → finrank ℝ V ≤ finrank ℝ D := by
    intro A D hA hAD
    have : Nontrivial A := Module.finrank_pos_iff.mp hA
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    exact finrank_le_of_evaluation P D x (hAD x x.property)
      (fun _ hz => apply_ne_zero_of_bounds ha hB h hz (fun h0 => hx (Subtype.ext h0)))
  by_cases hs : 0 < finrank ℝ S
  · have hr := aux S R hs hSR
    have := aux R S (by omega) hRS
    omega
  · have hr := aux R S (by omega) hRS
    omega

end Evaluation

/-! ### One sign step -/

section Repair

variable [FiniteDimensional ℝ U]

/-- One step: the sign step of `CubicRigidity.Tools.SignStep` at a unit direction.
From a symmetric pencil with `Bounds P a B` on a nonzero space `V`, there are a symmetric
involution `J` (the sign of one slice) and a symmetric residual pencil `Q` on a hyperplane `W`
of `V` with `Bounds Q a' B` for any `a' ≤ a - (1 - a)² / (4 a)`, anticommuting with `J`. Every
operator anticommuting with all slices of `P` anticommutes with `J` and with all slices of
`Q`. -/
theorem exists_repair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (P : V →ₗ[ℝ] Module.End ℝ U) (hP : ∀ v, (P v).IsSymmetric)
    {a a' B : ℝ} (ha : 0 < a) (hB : 0 < B) (ha' : a' ≤ a - (1 - a) ^ 2 / (4 * a))
    (hb : Bounds P a B) (hV : 0 < finrank ℝ V) :
    ∃ (J : Module.End ℝ U) (W : Submodule ℝ V) (Q : W →ₗ[ℝ] Module.End ℝ U),
      finrank ℝ W + 1 = finrank ℝ V ∧ J.IsSymmetric ∧ J * J = 1 ∧
      (∀ z, (Q z).IsSymmetric) ∧ Bounds Q a' B ∧ (∀ z, J * Q z = -(Q z * J)) ∧
      ∀ K : Module.End ℝ U, (∀ v, K * P v = -(P v * K)) →
        K * J = -(J * K) ∧ ∀ z, K * Q z = -(Q z * K) := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hV
  set v₀ := ‖v‖⁻¹ • v with hv₀def
  have hv₀ : ‖v₀‖ = 1 := norm_smul_inv_norm hv
  have hv₀0 : v₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hv₀; exact zero_ne_one hv₀
  have hαpos : 0 < a * B := mul_pos ha hB
  refine ⟨signOp (P v₀), (ℝ ∙ v₀)ᗮ, residualPencil P v₀, ?_, signOp_isSymmetric (hP v₀),
    signOp_pencil_mul_self hP hαpos hb hv₀, residualPencil_isSymmetric hP, ?_,
    residualPencil_anticommute hP hαpos hb hv₀, fun K hK =>
      ⟨anticommute_signOp_of_anticommute (hP v₀) (hK v₀), residualPencil_anticommute_of hP hK⟩⟩
  · have : Fact (finrank ℝ V = (finrank ℝ V - 1) + 1) := ⟨by omega⟩
    rw [Submodule.finrank_orthogonal_span_singleton (n := finrank ℝ V - 1) hv₀0]
    omega
  · have hb' := residualPencil_bounds hP ha hB hb hv₀
    intro z x
    obtain ⟨h1, h2⟩ := hb' z x
    refine ⟨le_trans ?_ h1, h2⟩
    gcongr

end Repair

/-! ### The residual count inside the joint sign space -/

section Residual

variable [FiniteDimensional ℝ U]

/-- The final count. Let `Ω`, `J₁`, `J₅` be involutions on `U` with `finrank U = 2 m`,
`0 < m`, `J₁` anticommuting with `Ω`, and `J₅` commuting with `Ω`. Let `Q` be a pencil on a
nonzero space `W` with a positive lower bound whose values commute with `Ω` and anticommute
with `J₅`. Then `2 finrank W ≤ m`: the `+1` space of `Ω` has dimension `m`, and the residual
slices exchange the two sign spaces of `J₅` inside it injectively. -/
theorem two_mul_finrank_le_of_residual {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (Q : W →ₗ[ℝ] Module.End ℝ U) {a B : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hb : Bounds Q a B) {Ω J₁ J₅ : Module.End ℝ U}
    (hΩ : Ω * Ω = 1) (hJ₁ : J₁ * J₁ = 1) (h1Ω : J₁ * Ω = -(Ω * J₁)) (hJ₅ : J₅ * J₅ = 1)
    (h5Ω : J₅ * Ω = Ω * J₅) (hQΩ : ∀ z, Q z * Ω = Ω * Q z)
    (hJ₅Q : ∀ z, J₅ * Q z = -(Q z * J₅)) {m : ℕ} (hm : 0 < m) (hU : finrank ℝ U = 2 * m)
    (hW : 0 < finrank ℝ W) : 2 * finrank ℝ W ≤ m := by
  have hH : finrank ℝ (posSpace Ω) = m := finrank_posSpace_of_anticomm hΩ hJ₁ h1Ω hU
  have hsum := finrank_inf_posSpace_add_inf_negSpace hJ₅ (H := posSpace Ω)
    (fun x hx => map_mem_posSpace_of_commute h5Ω hx)
  rw [hH] at hsum
  have hcap := two_mul_finrank_le_of_exchange Q ha hB hb
    (posSpace Ω ⊓ posSpace J₅) (posSpace Ω ⊓ negSpace J₅)
    (fun x hx z => Submodule.mem_inf.mpr ⟨map_mem_posSpace_of_commute (hQΩ z) hx.1,
      map_mem_negSpace_of_anticommute (anticomm_symm (hJ₅Q z)) hx.2⟩)
    (fun x hx z => Submodule.mem_inf.mpr ⟨map_mem_posSpace_of_commute (hQΩ z) hx.1,
      map_mem_posSpace_of_anticommute (anticomm_symm (hJ₅Q z)) hx.2⟩)
    hW (by omega)
  omega

end Residual

/-! ### The dimension bound -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]

/-- **The dimension bound for a nearly isometric symmetric pencil.** Let `finrank U = 2 m`,
`finrank V = m + 1`, `0 < m`, and let `P : V →ₗ[ℝ] Module.End ℝ U` have symmetric values with
`0.69 B ‖v‖² ‖u‖² ≤ ‖P v u‖² ≤ B ‖v‖² ‖u‖²`, `0 < B`. Then `m ∈ {1, 2, 4, 8}`.

For exact pencils this is classical (Hurwitz 1923, Radon 1922). In Lemma 5.5
the paper uses Bott and Milnor 1958, Corollary 1, or Adams 1962, Theorem 1.1. The proof here treats up to five coefficient directions with
the sign step and counts dimensions of joint sign spaces. -/
theorem pencil_dim (m : ℕ) (B : ℝ) (P : V →ₗ[ℝ] Module.End ℝ U) (hm : 0 < m) (hB : 0 < B)
    (hU : finrank ℝ U = 2 * m) (hV : finrank ℝ V = m + 1) (hP : ∀ v, (P v).IsSymmetric)
    (hb : Bounds P (69 / 100) B) : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 := by
  by_cases hm3 : m < 3
  · omega
  -- Four sign steps: `J₁, …, J₄` and the residual pencil `Q₄`.
  obtain ⟨J₁, W₁, Q₁, hd₁, hJ₁s, hJ₁, hQ₁s, hb₁, hJ₁Q₁, ht₁⟩ :=
    exists_repair P hP (a' := 65 / 100) (by norm_num) hB (ladder_69_65 le_rfl) hb (by omega)
  obtain ⟨J₂, W₂, Q₂, hd₂, hJ₂s, hJ₂, hQ₂s, hb₂, hJ₂Q₂, ht₂⟩ :=
    exists_repair Q₁ hQ₁s (a' := 60 / 100) (by norm_num) hB (ladder_65_60 le_rfl) hb₁
      (by omega)
  obtain ⟨h12, hJ₁Q₂⟩ := ht₂ J₁ hJ₁Q₁
  obtain ⟨J₃, W₃, Q₃, hd₃, hJ₃s, hJ₃, hQ₃s, hb₃, hJ₃Q₃, ht₃⟩ :=
    exists_repair Q₂ hQ₂s (a' := 53 / 100) (by norm_num) hB (ladder_60_53 le_rfl) hb₂
      (by omega)
  obtain ⟨h13, hJ₁Q₃⟩ := ht₃ J₁ hJ₁Q₂
  obtain ⟨h23, hJ₂Q₃⟩ := ht₃ J₂ hJ₂Q₂
  obtain ⟨J₄, W₄, Q₄, hd₄, hJ₄s, hJ₄, hQ₄s, hb₄, hJ₄Q₄, ht₄⟩ :=
    exists_repair Q₃ hQ₃s (a' := 42 / 100) (by norm_num) hB (ladder_53_42 le_rfl) hb₃
      (by omega)
  obtain ⟨h14, hJ₁Q₄⟩ := ht₄ J₁ hJ₁Q₃
  obtain ⟨h24, hJ₂Q₄⟩ := ht₄ J₂ hJ₂Q₃
  obtain ⟨h34, hJ₃Q₄⟩ := ht₄ J₃ hJ₃Q₃
  -- The `+1` space of `J₁` has dimension `m`.
  have hS : finrank ℝ (posSpace J₁) = m :=
    finrank_posSpace_of_anticomm hJ₁ hJ₂ (anticomm_symm h12) hU
  -- Quaternionic structure `I = J₂ J₃`, `K = J₂ J₄` on it.
  have hII : J₂ * J₃ * (J₂ * J₃) = -1 := mul_mul_self_of_anticomm hJ₂ hJ₃ (anticomm_symm h23)
  have hKK : J₂ * J₄ * (J₂ * J₄) = -1 := mul_mul_self_of_anticomm hJ₂ hJ₄ (anticomm_symm h24)
  have hKI : J₂ * J₄ * (J₂ * J₃) = -(J₂ * J₃ * (J₂ * J₄)) :=
    mul_anticomm_of_anticomm hJ₂ (anticomm_symm h23) (anticomm_symm h24) (anticomm_symm h34)
  have hIs : IsSkew (J₂ * J₃) := isSkew_mul_of_anticomm hJ₂s hJ₃s (anticomm_symm h23)
  have hKs : IsSkew (J₂ * J₄) := isSkew_mul_of_anticomm hJ₂s hJ₄s (anticomm_symm h24)
  have hinv : ∀ y ∈ posSpace J₁, (J₂ * J₃) y ∈ posSpace J₁ ∧ (J₂ * J₄) y ∈ posSpace J₁ :=
    fun y hy =>
      ⟨map_mem_posSpace_of_commute (comm_mul_of_anticomm h12 h13).symm hy,
        map_mem_posSpace_of_commute (comm_mul_of_anticomm h12 h14).symm hy⟩
  have hframe := finrank_eq_zero_or_four_or_eight_le hIs hKs hII hKK hKI hinv
  rw [hS] at hframe
  by_cases hm5 : m < 5
  · omega
  -- A fifth sign step: `J₅` and the residual pencil `Q₅` on a space of dimension `m - 4`.
  obtain ⟨J₅, W₅, Q₅, hd₅, -, hJ₅, -, hb₅, hJ₅Q₅, ht₅⟩ :=
    exists_repair Q₄ hQ₄s (a' := 21 / 100) (by norm_num) hB (ladder_42_21 le_rfl) hb₄
      (by omega)
  obtain ⟨h15, hJ₁Q₅⟩ := ht₅ J₁ hJ₁Q₄
  obtain ⟨h25, hJ₂Q₅⟩ := ht₅ J₂ hJ₂Q₄
  obtain ⟨h35, hJ₃Q₅⟩ := ht₅ J₃ hJ₃Q₄
  obtain ⟨h45, hJ₄Q₅⟩ := ht₅ J₄ hJ₄Q₄
  -- `Ω = (J₁ J₂) (J₃ J₄)`.
  have hX : J₁ * J₂ * (J₁ * J₂) = -1 := mul_mul_self_of_anticomm hJ₁ hJ₂ (anticomm_symm h12)
  have hY : J₃ * J₄ * (J₃ * J₄) = -1 := mul_mul_self_of_anticomm hJ₃ hJ₄ (anticomm_symm h34)
  have hXY : J₁ * J₂ * (J₃ * J₄) = J₃ * J₄ * (J₁ * J₂) :=
    comm_mul_of_comm (comm_mul_of_anticomm (anticomm_symm h13) (anticomm_symm h23)).symm
      (comm_mul_of_anticomm (anticomm_symm h14) (anticomm_symm h24)).symm
  have hΩ : J₁ * J₂ * (J₃ * J₄) * (J₁ * J₂ * (J₃ * J₄)) = 1 := mul_mul_self_of_comm hX hY hXY
  have h1Ω : J₁ * (J₁ * J₂ * (J₃ * J₄)) = -(J₁ * J₂ * (J₃ * J₄) * J₁) :=
    anticomm_mul_of_anticomm_comm (anticomm_mul_of_comm_anticomm rfl h12)
      (comm_mul_of_anticomm h13 h14)
  -- Anything anticommuting with `J₁, …, J₄` commutes with `Ω`.
  have hcomm : ∀ L : Module.End ℝ U, L * J₁ = -(J₁ * L) → L * J₂ = -(J₂ * L) →
      L * J₃ = -(J₃ * L) → L * J₄ = -(J₄ * L) →
      L * (J₁ * J₂ * (J₃ * J₄)) = J₁ * J₂ * (J₃ * J₄) * L := fun L a1 a2 a3 a4 =>
    comm_mul_of_comm (comm_mul_of_anticomm a1 a2) (comm_mul_of_anticomm a3 a4)
  have hcap := two_mul_finrank_le_of_residual Q₅ (a := 21 / 100) (by norm_num) hB hb₅ hΩ hJ₁
    h1Ω hJ₅ (hcomm J₅ (anticomm_symm h15) (anticomm_symm h25) (anticomm_symm h35)
      (anticomm_symm h45))
    (fun z => hcomm (Q₅ z) (anticomm_symm (hJ₁Q₅ z)) (anticomm_symm (hJ₂Q₅ z))
      (anticomm_symm (hJ₃Q₅ z)) (anticomm_symm (hJ₄Q₅ z))) hJ₅Q₅ hm hU (by omega)
  omega

end CubicRigidity
