module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Counting placements in sums of squares of symmetric arrays

For a fully symmetric array on an index set split into blocks, the sum of the squares of all its
entries counts each block pattern once for every placement of the blocks among the indices. This
file records the three lower bounds used in the proof of Lemma 6.6 (§6.3): with the index set `{e} ⊔ W` (a distinguished index and the rest),

* `sum_sq_ge_of_symm_unit`: `G_eeee² + 6 Σ G_eeWW² + 4 Σ G_eWWW² + Σ G_WWWW² ≤ Σ G²`;

with `W = U ⊔ V`,

* `sum_sq_ge_of_symm_mixed`: `6 Σ G_UUVV² ≤ Σ_{WWWW} G²`;
* `sum_sq_ge_of_symm_three`: `Σ H_UUU² + 3 Σ H_UVV² + Σ H_VVV² ≤ Σ_{WWW} H²` for a symmetric
  three-index array `H`.

The squares in the paper's `ξ² + α² + β² + γ² ≤ u²` count these placements.
-/

@[expose] public section

open scoped BigOperators

namespace CubicRigidity

section Placements

variable {κ κ₁ κ₂ : Type*} [Fintype κ] [Fintype κ₁] [Fintype κ₂]

section Reorder

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Exchanging the two outer sums of a fourfold sum. -/
theorem sum_comm₁₂ (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm

/-- Exchanging the two middle sums of a fourfold sum. -/
theorem sum_comm₂₃ (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Exchanging the two inner sums of a fourfold sum. -/
theorem sum_comm₃₄ (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Reorder

/-- **Placements around one distinguished index.** For a fully symmetric four-index array on
`Unit ⊕ κ` (the distinguished index `o = inl ()`),
`g(o,o,o,o)² + 6 Σ g(o,o,w,w')² + 4 Σ g(o,w₁,w₂,w₃)² + Σ g(w₁,w₂,w₃,w₄)²` is at most the sum
of all squared entries (the omitted patterns with three `o`'s are nonnegative). -/
theorem sum_sq_ge_of_symm_unit (g : Unit ⊕ κ → Unit ⊕ κ → Unit ⊕ κ → Unit ⊕ κ → ℝ)
    (h12 : ∀ i j k l, g i j k l = g j i k l) (h23 : ∀ i j k l, g i j k l = g i k j l)
    (h34 : ∀ i j k l, g i j k l = g i j l k) :
    g (.inl ()) (.inl ()) (.inl ()) (.inl ()) ^ 2 +
        6 * ∑ w, ∑ w', g (.inl ()) (.inl ()) (.inr w) (.inr w') ^ 2 +
        4 * ∑ w₁, ∑ w₂, ∑ w₃, g (.inl ()) (.inr w₁) (.inr w₂) (.inr w₃) ^ 2 +
        ∑ w₁, ∑ w₂, ∑ w₃, ∑ w₄, g (.inr w₁) (.inr w₂) (.inr w₃) (.inr w₄) ^ 2 ≤
      ∑ i, ∑ j, ∑ k, ∑ l, g i j k l ^ 2 := by
  -- canonical forms of every pattern containing `(.inl ())`
  have t1 : ∀ w, g (.inl ()) (.inl ()) (.inr w) (.inl ()) = g (.inl ()) (.inl ()) (.inl ()) (.inr w) := fun w => h34 _ _ _ _
  have t2 : ∀ w, g (.inl ()) (.inr w) (.inl ()) (.inl ()) = g (.inl ()) (.inl ()) (.inl ()) (.inr w) := fun w => by
    rw [h23 (.inl ()) (.inr w) (.inl ()) (.inl ()), h34 (.inl ()) (.inl ()) (.inr w) (.inl ())]
  have t3 : ∀ w, g (.inr w) (.inl ()) (.inl ()) (.inl ()) = g (.inl ()) (.inl ()) (.inl ()) (.inr w) := fun w => by
    rw [h12 (.inr w) (.inl ()) (.inl ()) (.inl ()), t2]
  have d1 : ∀ w w', g (.inl ()) (.inr w) (.inl ()) (.inr w') = g (.inl ()) (.inl ()) (.inr w) (.inr w') := fun w w' =>
    h23 _ _ _ _
  have d2 : ∀ w w', g (.inl ()) (.inr w) (.inr w') (.inl ()) = g (.inl ()) (.inl ()) (.inr w) (.inr w') := fun w w' => by
    rw [h34 (.inl ()) (.inr w) (.inr w') (.inl ()), d1]
  have d3 : ∀ w w', g (.inr w) (.inl ()) (.inl ()) (.inr w') = g (.inl ()) (.inl ()) (.inr w) (.inr w') := fun w w' => by
    rw [h12 (.inr w) (.inl ()) (.inl ()) (.inr w'), d1]
  have d4 : ∀ w w', g (.inr w) (.inl ()) (.inr w') (.inl ()) = g (.inl ()) (.inl ()) (.inr w) (.inr w') := fun w w' => by
    rw [h12 (.inr w) (.inl ()) (.inr w') (.inl ()), d2]
  have d5 : ∀ w w', g (.inr w) (.inr w') (.inl ()) (.inl ()) = g (.inl ()) (.inl ()) (.inr w) (.inr w') := fun w w' => by
    rw [h23 (.inr w) (.inr w') (.inl ()) (.inl ()), d4]
  have s1 : ∀ a b c, g (.inr a) (.inl ()) (.inr b) (.inr c) = g (.inl ()) (.inr a) (.inr b) (.inr c) :=
    fun a b c => h12 _ _ _ _
  have s2 : ∀ a b c, g (.inr a) (.inr b) (.inl ()) (.inr c) = g (.inl ()) (.inr a) (.inr b) (.inr c) :=
    fun a b c => by rw [h23 (.inr a) (.inr b) (.inl ()) (.inr c), s1]
  have s3 : ∀ a b c, g (.inr a) (.inr b) (.inr c) (.inl ()) = g (.inl ()) (.inr a) (.inr b) (.inr c) :=
    fun a b c => by rw [h34 (.inr a) (.inr b) (.inr c) (.inl ()), s2]
  have h3 : 0 ≤ ∑ w, g (.inl ()) (.inl ()) (.inl ()) (.inr w) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_add_distrib, PUnit.default_eq_unit, t1, t2, t3, d1, d2, d3, d4, d5, s1, s2, s3]
  linarith

/-- **Mixed placements.** For a fully symmetric four-index array on `κ₁ ⊕ κ₂`,
`6 Σ g(a,b,i,j)² ≤ Σ g²` over `a, b ∈ κ₁`, `i, j ∈ κ₂`: the six placements of two indices from
each block. -/
theorem sum_sq_ge_of_symm_mixed (g : κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ → ℝ)
    (h12 : ∀ i j k l, g i j k l = g j i k l) (h23 : ∀ i j k l, g i j k l = g i k j l)
    (h34 : ∀ i j k l, g i j k l = g i j l k) :
    6 * ∑ a, ∑ b, ∑ i, ∑ j, g (.inl a) (.inl b) (.inr i) (.inr j) ^ 2 ≤
      ∑ w₁, ∑ w₂, ∑ w₃, ∑ w₄, g w₁ w₂ w₃ w₄ ^ 2 := by
  set S := ∑ a, ∑ b, ∑ i, ∑ j, g (.inl a) (.inl b) (.inr i) (.inr j) ^ 2 with hS
  -- each of the six placements, with its sums reordered, equals `S`
  have p2 : ∑ a, ∑ i, ∑ b, ∑ j, g (.inl a) (.inr i) (.inl b) (.inr j) ^ 2 = S := by
    simp only [fun a i b j => h23 (.inl a) (.inr i) (.inl b) (.inr j)]
    rw [sum_comm₂₃]
  have p3 : ∑ a, ∑ i, ∑ j, ∑ b, g (.inl a) (.inr i) (.inr j) (.inl b) ^ 2 = S := by
    simp only [fun a i j b => (h34 (.inl a) (.inr i) (.inr j) (.inl b)).trans
      (h23 (.inl a) (.inr i) (.inl b) (.inr j))]
    rw [sum_comm₃₄, sum_comm₂₃]
  have p4 : ∑ i, ∑ a, ∑ b, ∑ j, g (.inr i) (.inl a) (.inl b) (.inr j) ^ 2 = S := by
    simp only [fun i a b j => (h12 (.inr i) (.inl a) (.inl b) (.inr j)).trans
      (h23 (.inl a) (.inr i) (.inl b) (.inr j))]
    rw [sum_comm₁₂, sum_comm₂₃]
  have p5 : ∑ i, ∑ a, ∑ j, ∑ b, g (.inr i) (.inl a) (.inr j) (.inl b) ^ 2 = S := by
    simp only [fun i a j b => (h12 (.inr i) (.inl a) (.inr j) (.inl b)).trans
      ((h34 (.inl a) (.inr i) (.inr j) (.inl b)).trans
        (h23 (.inl a) (.inr i) (.inl b) (.inr j)))]
    rw [sum_comm₁₂, sum_comm₃₄, sum_comm₂₃]
  have p6 : ∑ i, ∑ j, ∑ a, ∑ b, g (.inr i) (.inr j) (.inl a) (.inl b) ^ 2 = S := by
    simp only [fun i j a b => (h23 (.inr i) (.inr j) (.inl a) (.inl b)).trans
      ((h12 (.inr i) (.inl a) (.inr j) (.inl b)).trans
      ((h34 (.inl a) (.inr i) (.inr j) (.inl b)).trans
        (h23 (.inl a) (.inr i) (.inl b) (.inr j))))]
    rw [sum_comm₂₃, sum_comm₁₂, sum_comm₃₄, sum_comm₂₃]
  -- keep only the six mixed patterns: weight one on them, zero elsewhere
  let c : κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ → ℝ := fun w₁ w₂ w₃ w₄ =>
    if w₁.isLeft.toNat + w₂.isLeft.toNat + w₃.isLeft.toNat + w₄.isLeft.toNat = 2 then 1 else 0
  have hle : ∑ w₁, ∑ w₂, ∑ w₃, ∑ w₄, c w₁ w₂ w₃ w₄ * g w₁ w₂ w₃ w₄ ^ 2 ≤
      ∑ w₁, ∑ w₂, ∑ w₃, ∑ w₄, g w₁ w₂ w₃ w₄ ^ 2 := by
    refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
    simp only [c]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]; exact sq_nonneg _
  refine le_trans (le_of_eq ?_) hle
  simp only [c, Fintype.sum_sum_type, Finset.sum_add_distrib, Sum.isLeft_inl, Sum.isLeft_inr,
    Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
    zero_mul, one_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [p2, p3, p4, p5, p6, hS]
  ring

/-- **Placements of a three-index array.** For a fully symmetric three-index array on
`κ₁ ⊕ κ₂`, `Σ h_UUU² + 3 Σ h_UVV² + Σ h_VVV² ≤ Σ h²` (the patterns with two indices from `κ₁`
are dropped). -/
theorem sum_sq_ge_of_symm_three (h : κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ → ℝ)
    (h12 : ∀ i j k, h i j k = h j i k) (h23 : ∀ i j k, h i j k = h i k j) :
    ∑ a, ∑ b, ∑ c, h (.inl a) (.inl b) (.inl c) ^ 2 +
        3 * ∑ a, ∑ i, ∑ j, h (.inl a) (.inr i) (.inr j) ^ 2 +
        ∑ i, ∑ j, ∑ k, h (.inr i) (.inr j) (.inr k) ^ 2 ≤
      ∑ w₁, ∑ w₂, ∑ w₃, h w₁ w₂ w₃ ^ 2 := by
  set S := ∑ a, ∑ i, ∑ j, h (.inl a) (.inr i) (.inr j) ^ 2 with hS
  have q2 : ∑ i, ∑ a, ∑ j, h (.inr i) (.inl a) (.inr j) ^ 2 = S := by
    simp only [fun i a j => h12 (.inr i) (.inl a) (.inr j)]
    exact Finset.sum_comm
  have q3 : ∑ i, ∑ j, ∑ a, h (.inr i) (.inr j) (.inl a) ^ 2 = S := by
    simp only [fun i j a => (h23 (.inr i) (.inr j) (.inl a)).trans
      (h12 (.inr i) (.inl a) (.inr j))]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    exact Finset.sum_comm
  let c : κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ → κ₁ ⊕ κ₂ → ℝ := fun w₁ w₂ w₃ =>
    if w₁.isLeft.toNat + w₂.isLeft.toNat + w₃.isLeft.toNat = 2 then 0 else 1
  have hle : ∑ w₁, ∑ w₂, ∑ w₃, c w₁ w₂ w₃ * h w₁ w₂ w₃ ^ 2 ≤ ∑ w₁, ∑ w₂, ∑ w₃, h w₁ w₂ w₃ ^ 2 := by
    refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => ?_
    simp only [c]
    split_ifs
    · rw [zero_mul]; exact sq_nonneg _
    · rw [one_mul]
  refine le_trans (le_of_eq ?_) hle
  simp only [c, Fintype.sum_sum_type, Finset.sum_add_distrib, Sum.isLeft_inl, Sum.isLeft_inr,
    Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
    zero_mul, one_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [q2, q3, hS]
  ring

/-- **Minkowski's inequality for finite sums of squares.**
`√(Σ (fᵢ + gᵢ)²) ≤ √(Σ fᵢ²) + √(Σ gᵢ²)`. -/
theorem sqrt_sum_sq_add_le (f g : κ → ℝ) :
    Real.sqrt (∑ i, (f i + g i) ^ 2) ≤ Real.sqrt (∑ i, f i ^ 2) + Real.sqrt (∑ i, g i ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ κ) (WithLp.toLp 2 g)
  simp only [EuclideanSpace.norm_eq, ← WithLp.toLp_add, PiLp.toLp_apply, Pi.add_apply,
    Real.norm_eq_abs, sq_abs] at h
  exact h

/-- **Cauchy–Schwarz for finite sums.** `(Σ fᵢ gᵢ)² ≤ (Σ fᵢ²)(Σ gᵢ²)`. -/
theorem sq_sum_mul_le (f g : κ → ℝ) :
    (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * ∑ i, g i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

section FourIndex

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Minkowski's inequality for fourfold sums of squares, difference form. -/
theorem sqrt_sum4_sub_le (f g : α → β → γ → δ → ℝ) :
    Real.sqrt (∑ a, ∑ b, ∑ c, ∑ d, (f a b c d - g a b c d) ^ 2) ≤
      Real.sqrt (∑ a, ∑ b, ∑ c, ∑ d, f a b c d ^ 2) +
        Real.sqrt (∑ a, ∑ b, ∑ c, ∑ d, g a b c d ^ 2) := by
  have h := sqrt_sum_sq_add_le (fun x : α × β × γ × δ => f x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => -g x.1 x.2.1 x.2.2.1 x.2.2.2)
  simp only [Fintype.sum_prod_type, neg_sq, ← sub_eq_add_neg] at h
  exact h

/-- Minkowski's inequality for fourfold sums of squares, sum form. -/
theorem sqrt_sum4_add_le (f g : α → β → γ → δ → ℝ) :
    Real.sqrt (∑ a, ∑ b, ∑ c, ∑ d, (f a b c d + g a b c d) ^ 2) ≤
      Real.sqrt (∑ a, ∑ b, ∑ c, ∑ d, f a b c d ^ 2) +
        Real.sqrt (∑ a, ∑ b, ∑ c, ∑ d, g a b c d ^ 2) := by
  have h := sqrt_sum4_sub_le f (fun a b c d => -g a b c d)
  simp only [sub_neg_eq_add, neg_sq] at h
  exact h

/-- Cauchy–Schwarz for a contraction: `Σ_{abcd} (Σ_k X_{abk} Y_{cdk})² ≤ |X|² |Y|²`. -/
theorem sum4_sq_contract_le {κ : Type*} [Fintype κ] (X : α → β → κ → ℝ) (Y : γ → δ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (∑ k, X a b k * Y c d k) ^ 2 ≤
      (∑ a, ∑ b, ∑ k, X a b k ^ 2) * ∑ c, ∑ d, ∑ k, Y c d k ^ 2 := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, (∑ k, X a b k * Y c d k) ^ 2
      ≤ ∑ a, ∑ b, ∑ c, ∑ d, (∑ k, X a b k ^ 2) * ∑ k, Y c d k ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          Finset.sum_le_sum fun d _ => sq_sum_mul_le _ _
    _ = _ := by
        symm
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

/-- Cauchy–Schwarz for a crossed contraction:
`Σ_{abcd} (Σ_k X_{ack} X'_{bdk})² ≤ |X|² |X'|²`. -/
theorem sum4_sq_contract_cross_le {κ : Type*} [Fintype κ] (X : α → γ → κ → ℝ)
    (X' : β → δ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (∑ k, X a c k * X' b d k) ^ 2 ≤
      (∑ a, ∑ c, ∑ k, X a c k ^ 2) * ∑ b, ∑ d, ∑ k, X' b d k ^ 2 := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, (∑ k, X a c k * X' b d k) ^ 2
      ≤ ∑ a, ∑ b, ∑ c, ∑ d, (∑ k, X a c k ^ 2) * ∑ k, X' b d k ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          Finset.sum_le_sum fun d _ => sq_sum_mul_le _ _
    _ = ∑ a, ∑ c, ∑ b, ∑ d, (∑ k, X a c k ^ 2) * ∑ k, X' b d k ^ 2 :=
        sum_comm₂₃ (fun a b c d => (∑ k, X a c k ^ 2) * ∑ k, X' b d k ^ 2)
    _ = _ := by
        symm
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

end FourIndex

end Placements

end CubicRigidity
