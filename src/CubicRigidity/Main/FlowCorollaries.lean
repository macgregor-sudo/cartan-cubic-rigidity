module

public import CubicRigidity.Main.TheoremB
public import CubicRigidity.Flow.Gap
public import CubicRigidity.Flow.Coarse
public import CubicRigidity.Flow.Rates
public import CubicRigidity.Flow.Existence
public import CubicRigidity.Floor.Ternary
public import CubicRigidity.Rigidity.ExactCubic

/-!
# Unconditional forms of the flow statements

Every input of the flow section is proved: Proposition 3.7 (`ternaryRule`), Lemma 5.7 with (5.10)
(`exactCubicRule`), Lemma 6.6 (`coarse_of`), the dimension clause of Proposition 6.4
(`allowed_of_X_le`) and the passage from these to the local gradient inequality
(`gradientRule_of_coarse`). This file restates the printed results of the flow section on an
arbitrary finite-dimensional real inner product space `V` of dimension `n ≥ 3`, with none of these
as hypotheses.

## Main results

* `gradientRule`: the local gradient inequality `GradientRule V` (Lemma 6.8 with
  Lemma 6.6 and Proposition 6.4).
* `gap_proposition` (Proposition 6.4): the identity (6.4), the dimension clause, and outside
  `{5, 8, 14, 26}` the excess gap `X > 1/196` for nonzero couplings and the potential gap
  `A − A* > g_n(1/196) > 1/(66(n+10)²)` for every coupling, including zero.
* `coarse` (Lemma 6.6) and `lojasiewicz` (Lemma 6.8).
* `basin` (Theorem 6.10), `basin_of_aFunction_sub_floorA_le` (the potential form of its
  hypothesis), and `existsUnique_basin` (existence and uniqueness of the flow together with the
  conclusions of Theorem 6.10).
* `rates` (Corollary 6.13).

## References

* S. Łojasiewicz (1963): the gradient-inequality route to convergence of a gradient flow.
* É. Cartan (1939) and V. G. Tkachev (2010, Theorem 1.1): the classification of isoparametric
  cubics behind the orbit `𝒪`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
open Module Metric Set Filter Topology MeasureTheory

namespace CubicRigidity

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The local gradient inequality -/

/-- **The local gradient inequality** (Lemma 6.8, with Lemma 6.6 and Proposition 6.4). In
dimension `n ≥ 3`, on the sphere `‖T‖² = N` and the sublevel `√X(T) ≤ 1/14`, the dimension is
one of `5, 8, 14, 26`, `dist(T, 𝒪) ≤ √X(T)/2` and `‖∇_S X(T)‖ ≥ 3√X(T)`. -/
theorem gradientRule (hn : 3 ≤ finrank ℝ V) : GradientRule V :=
  gradientRule_of_coarse hn (fun _ hκ hX => allowed_of_X_le ternaryRule hn hκ hX)
    (fun _ hT hu => coarse_of exactCubicRule hT hu)

/-! ### Proposition 6.4 -/

/-- **Proposition 6.4.** Let `n ≥ 3`, `ν = ‖κ‖²`, `ν* = N k²` and `α_n = 1/(8ν*)`.

* For `κ ≠ 0`, (6.4): `A(κ) − A* = α_n(ν − ν*)² + 3X(κ)ν²/(n²(n+2)²)`.
* If `X(κ) ≤ b₀² = 1/196` for some `κ ≠ 0`, then `n ∈ {5, 8, 14, 26}`.
* If `n ∉ {5, 8, 14, 26}`, then `X(κ) > 1/196` for every `κ ≠ 0`, and for every `κ`,
  including zero, `A(κ) − A* > g_n(1/196) > 1/(66(n+10)²)`, where `g_n(x)` is the minimum over
  the strength `ν` of the right side of (6.4) (`gapValue`). -/
theorem gap_proposition (hn : 3 ≤ finrank ℝ V) :
    (∀ κ : SymmetricCubic V, κ ≠ 0 →
      aFunction κ - floorA (finrank ℝ V) =
        1 / (8 * (N (finrank ℝ V) * kSq (finrank ℝ V))) *
            (‖κ‖ ^ 2 - N (finrank ℝ V) * kSq (finrank ℝ V)) ^ 2 +
          3 * X κ / ((finrank ℝ V : ℝ) ^ 2 * ((finrank ℝ V : ℝ) + 2) ^ 2) * (‖κ‖ ^ 2) ^ 2) ∧
    (∀ κ : SymmetricCubic V, κ ≠ 0 → X κ ≤ 1 / 196 → allowed (finrank ℝ V)) ∧
    (¬ allowed (finrank ℝ V) →
      (∀ κ : SymmetricCubic V, κ ≠ 0 → 1 / 196 < X κ) ∧
      ∀ κ : SymmetricCubic V,
        gapValue (finrank ℝ V) (1 / 196) < aFunction κ - floorA (finrank ℝ V) ∧
          1 / (66 * ((finrank ℝ V : ℝ) + 10) ^ 2) < gapValue (finrank ℝ V) (1 / 196)) :=
  ⟨fun _ hκ => aFunction_sub_floorA_eq hκ, fun _ hκ hX => allowed_of_X_le ternaryRule hn hκ hX,
    fun hna => ⟨fun _ hκ => one_div_196_lt_X ternaryRule hn hna hκ,
      fun κ => ⟨gapValue_lt_aFunction_sub_floorA ternaryRule hn hna κ,
        one_div_lt_gapValue (by omega)⟩⟩⟩

/-! ### Lemma 6.6 and Lemma 6.8 -/

/-- **Lemma 6.6.** On the sphere `‖T‖² = N`, if `u = √X(T) ≤ 1/14`, then
`infDist T (orbit V) ≤ 4u`. Under `n ≥ 3`, the sublevel forces a nonempty orbit.
For an empty orbit, `infDist` is zero. -/
theorem coarse {T : SymmetricCubic V} (hT : ‖T‖ ^ 2 = N (finrank ℝ V))
    (hu : Real.sqrt (X T) ≤ 1 / 14) : infDist T (orbit V) ≤ 4 * Real.sqrt (X T) :=
  coarse_of exactCubicRule hT hu

/-- **Lemma 6.8.** Let `n ≥ 3`. On the sphere `‖T‖² = N`, with `∇_S` the intrinsic
gradient, if `u = √X(T) ≤ 1/14`, then `z = dist(T, 𝒪) ≤ u/2` and `‖∇_S X(T)‖ ≥ 3u`. -/
theorem lojasiewicz (hn : 3 ≤ finrank ℝ V) {T : SymmetricCubic V}
    (hT : ‖T‖ ^ 2 = N (finrank ℝ V)) (hu : Real.sqrt (X T) ≤ 1 / 14) :
    infDist T (orbit V) ≤ Real.sqrt (X T) / 2 ∧ 3 * Real.sqrt (X T) ≤ ‖sphereGradX T‖ :=
  (gradientRule hn T hT hu).2

/-! ### Theorem 6.10 -/

/-- **Theorem 6.10.** Let `n ≥ 3` and let `u` solve the one-loop flow from `κ₀ ≠ 0` with
`X(κ₀) ≤ b₀² = 1/196`. Then `n ∈ {5, 8, 14, 26}`; the trajectory stays in the sublevel; in the
time `τ` (`flowTimeInv u` is the inverse of the time change `s ↦ τ`),
`X(τ) ≤ X(0)e^{−27τ/4}`, and the shape speed `‖κ̂'(v)‖ = ‖−(3/4)∇_S X(κ̂)‖` is integrable on
`(τ, ∞)` with `∫_τ^∞ ‖κ̂'‖ ≤ (2/3)√X(τ)`; the shape curve has length at most `(2/3)√X(κ₀)`; the
shape converges to a single point `C ∈ 𝒪`, `ρ² → k²`, and `κ → kC`. -/
theorem basin (hn : 3 ≤ finrank ℝ V) {κ₀ : SymmetricCubic V} {u : ℝ → SymmetricCubic V}
    (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) (hX : X κ₀ ≤ 1 / 196) :
    allowed (finrank ℝ V) ∧
      (∀ s, 0 ≤ s → X (u s) ≤ X κ₀) ∧
      (∀ y, 0 ≤ y → X (u (flowTimeInv u y)) ≤ X κ₀ * Real.exp (-(27 / 4 * y))) ∧
      (∀ y, 0 ≤ y →
        IntegrableOn (fun v => -(3 / 4 : ℝ) • sphereGradX (shape (u (flowTimeInv u v))))
          (Ioi y) ∧
        ∫ v in Ioi y, ‖-(3 / 4 : ℝ) • sphereGradX (shape (u (flowTimeInv u v)))‖ ≤
          2 / 3 * Real.sqrt (X (u (flowTimeInv u y)))) ∧
      eVariationOn (shape ∘ u) (Ici 0) ≤ ENNReal.ofReal (2 / 3 * Real.sqrt (X κ₀)) ∧
      ∃ C ∈ orbit V, Tendsto (shape ∘ u) atTop (𝓝 C) ∧
        Tendsto (fun s => strengthSq (u s)) atTop (𝓝 (kSq (finrank ℝ V))) ∧
        Tendsto u atTop (𝓝 (Real.sqrt (kSq (finrank ℝ V)) • C)) :=
  hu.basin (gradientRule hn) hκ₀ hX

/-- **Theorem 6.10 from the potential** (end of the proof of Proposition 6.4). For `κ₀ ≠ 0`, the
hypothesis `A(κ₀) − A* ≤ g_n(1/196)` already gives `X(κ₀) ≤ 1/196`, hence every conclusion of
Theorem 6.10. -/
theorem basin_of_aFunction_sub_floorA_le (hn : 3 ≤ finrank ℝ V) {κ₀ : SymmetricCubic V}
    {u : ℝ → SymmetricCubic V} (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u)
    (hA : aFunction κ₀ - floorA (finrank ℝ V) ≤ gapValue (finrank ℝ V) (1 / 196)) :
    X κ₀ ≤ 1 / 196 ∧ allowed (finrank ℝ V) ∧
      ∃ C ∈ orbit V, Tendsto (shape ∘ u) atTop (𝓝 C) ∧
        Tendsto (fun s => strengthSq (u s)) atTop (𝓝 (kSq (finrank ℝ V))) ∧
        Tendsto u atTop (𝓝 (Real.sqrt (kSq (finrank ℝ V)) • C)) := by
  have hX := X_le_of_aFunction_sub_floorA_le hκ₀ hA
  obtain ⟨ha, -, -, -, -, hC⟩ := basin hn hκ₀ hu hX
  exact ⟨hX, ha, hC⟩

/-- **The flow and Theorem 6.10 together.** Let `n ≥ 3` and `κ₀ ≠ 0` with `X(κ₀) ≤ 1/196`. The
one-loop flow from `κ₀` exists on `[0, ∞)`, is unique there, and satisfies every conclusion of
Theorem 6.10. -/
theorem existsUnique_basin (hn : 3 ≤ finrank ℝ V) {κ₀ : SymmetricCubic V} (hκ₀ : κ₀ ≠ 0)
    (hX : X κ₀ ≤ 1 / 196) :
    ∃ u : ℝ → SymmetricCubic V, Solves κ₀ u ∧ (∀ v, Solves κ₀ v → EqOn v u (Ici 0)) ∧
      allowed (finrank ℝ V) ∧
      (∀ s, 0 ≤ s → X (u s) ≤ X κ₀) ∧
      (∀ y, 0 ≤ y → X (u (flowTimeInv u y)) ≤ X κ₀ * Real.exp (-(27 / 4 * y))) ∧
      (∀ y, 0 ≤ y →
        IntegrableOn (fun v => -(3 / 4 : ℝ) • sphereGradX (shape (u (flowTimeInv u v))))
          (Ioi y) ∧
        ∫ v in Ioi y, ‖-(3 / 4 : ℝ) • sphereGradX (shape (u (flowTimeInv u v)))‖ ≤
          2 / 3 * Real.sqrt (X (u (flowTimeInv u y)))) ∧
      eVariationOn (shape ∘ u) (Ici 0) ≤ ENNReal.ofReal (2 / 3 * Real.sqrt (X κ₀)) ∧
      ∃ C ∈ orbit V, Tendsto (shape ∘ u) atTop (𝓝 C) ∧
        Tendsto (fun s => strengthSq (u s)) atTop (𝓝 (kSq (finrank ℝ V))) ∧
        Tendsto u atTop (𝓝 (Real.sqrt (kSq (finrank ℝ V)) • C)) := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_solves κ₀
  exact ⟨u, hu, huniq, basin hn hκ₀ hu hX⟩

/-! ### Corollary 6.13 -/

/-- **Corollary 6.13.** Let `n ≥ 3` and let `u` solve the one-loop flow from `κ₀ ≠ 0` with
`0 < X(κ₀) ≤ 1/196`. Then in infrared time `X(κ(s)) ∼ c e^{−2λs}`, that is
`X(κ(s)) e^{2λs} → c`, for some `c > 0` and `λ ∈ {1, (3n+14)/(n+10)}`. -/
theorem rates (hn : 3 ≤ finrank ℝ V) {κ₀ : SymmetricCubic V} {u : ℝ → SymmetricCubic V}
    (hκ₀ : κ₀ ≠ 0) (hu : Solves κ₀ u) (hX0 : 0 < X κ₀) (hX : X κ₀ ≤ 1 / 196) :
    ∃ c > 0, ∃ lam ∈ ({1, (3 * (finrank ℝ V : ℝ) + 14) / ((finrank ℝ V : ℝ) + 10)} : Set ℝ),
      Tendsto (fun s => X (u s) * Real.exp (2 * lam * s)) atTop (𝓝 c) :=
  hu.rates (gradientRule hn) hκ₀ hX0 hX

end CubicRigidity
