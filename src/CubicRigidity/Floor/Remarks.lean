module

public import CubicRigidity.Core.Deviation
public import CubicRigidity.Tools.Banach
public import ThirteenPlanes.SphereMoments.Energy

/-!
# Two remarks on the averaging bound

Paper, Remark 3.4.

* By Banach's symmetric norm theorem the peak of `‖T(x,x)‖²` on the unit sphere equals the peak
  of `f_T(x)² = T(x,x,x)²`: `max 8V_T = max f_T²`.
* For a harmonic cubic (zero trace vector), `𝔼 f_T² = 6‖T‖²/(n(n+2)(n+4))` over the unit sphere.

## Main results

* `CubicRigidity.peak_eq_iSup_cubicForm_sq`.
* `CubicRigidity.sphereAverage_cubicForm_sq_of_traceFree`.

## Method

The first is `iSup_norm_squareMap_eq_diagSup` with attainment of `diagSup` and Cauchy–Schwarz.
The second expands `f_T²` as a sextic in an orthonormal basis and applies the isotropic sixth
moment of the sphere: of the fifteen pairings, the nine that contract a cubic with itself give
traces, which vanish, and the six cross pairings give `‖T‖²` each.

## References

* S. Banach, Über homogene Polynome in (L²), Studia Math. 7 (1938), §3, Hilfssatz 2.
* V. G. Tkachev, degree-three spectral bound for harmonic cubics (2026), Theorem 4.1.
-/

open scoped RealInnerProductSpace BigOperators
open Metric

@[expose] public section

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Banach's theorem in the form of the remark -/

/-- **Remark 3.4, first claim.** The peak of `‖T(x,x)‖²` on the unit sphere equals the peak of
`f_T(x)²` (Banach 1938, §3, Hilfssatz 2): `max 8V_T = max f_T²`. -/
theorem peak_eq_iSup_cubicForm_sq (T : SymmetricCubic V) :
    peak T = ⨆ x : sphere (0 : V) 1, cubicForm T x ^ 2 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : IsEmpty (sphere (0 : V) 1) := ⟨fun ⟨x, hx⟩ => by
      rw [Subsingleton.elim x 0, mem_sphere_zero_iff_norm, norm_zero] at hx
      exact zero_ne_one hx⟩
    rw [peak, Real.iSup_of_isEmpty, Real.iSup_of_isEmpty]
  have hsup : ∀ x : V, ‖x‖ = 1 → cubicForm T x ^ 2 ≤ diagSup T ^ 2 := fun x hx => by
    have h := abs_apply_diag_le_diagSup T x
    rw [hx, one_pow, mul_one] at h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  obtain ⟨e, he, hee⟩ := exists_unit_apply_eq_diagSup T
  have hfe : cubicForm T e ^ 2 = diagSup T ^ 2 := by rw [cubicForm, hee]
  have hmax : (⨆ x : sphere (0 : V) 1, cubicForm T x ^ 2) = diagSup T ^ 2 :=
    le_antisymm (sphereSup_le (sq_nonneg _) hsup)
      (hfe ▸ le_sphereSup ((continuous_cubicForm T).pow 2) he)
  rw [hmax]
  refine le_antisymm (sphereSup_le (f := fun x => ‖T.squareMap x‖ ^ 2) (sq_nonneg _)
    fun x hx => ?_) ?_
  · have h := norm_squareMap_le_diagSup T x
    rw [hx, one_pow, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · -- `diagSup = f_T(e) = ⟪T(e,e), e⟫ ≤ ‖T(e,e)‖`.
    have h1 : diagSup T ≤ ‖T.squareMap e‖ := by
      rw [← hee]
      calc T.apply e e e = ⟪T.squareMap e, e⟫ := rfl
        _ ≤ ‖T.squareMap e‖ * ‖e‖ := real_inner_le_norm _ _
        _ = ‖T.squareMap e‖ := by rw [he, mul_one]
    calc diagSup T ^ 2 ≤ ‖T.squareMap e‖ ^ 2 := pow_le_pow_left₀ (diagSup_nonneg T) h1 2
      _ ≤ peak T := norm_squareMap_sq_le_peak_of_unit T he

/-! ### The sphere mean of `f_T²` for harmonic cubics -/

section Moment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)

/-- The cubic form in coordinates: `f_T(x) = Σ T_{abc} x_a x_b x_c`. -/
theorem cubicForm_eq_sum (T : SymmetricCubic V) (x : V) :
    cubicForm T x = ∑ a, ∑ b, ∑ c, T.coefficient e a b c * (⟪e a, x⟫ * ⟪e b, x⟫ * ⟪e c, x⟫) := by
  rw [cubicForm, T.apply_expand e x x]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h3 : T.apply (e a) (e b) x = ∑ c, T.coefficient e a b c * ⟪e c, x⟫ := by
    rw [apply, ← e.sum_inner_mul_inner]
    rfl
  rw [h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- `f_T²` as a sextic in coordinates. -/
theorem cubicForm_sq_eq_pi (T : SymmetricCubic V) (x : V) :
    cubicForm T x ^ 2 = ∑ i : Fin 6 → ι,
      T.coefficient e (i 0) (i 1) (i 2) * T.coefficient e (i 3) (i 4) (i 5) *
        ∏ k, ⟪e (i k), x⟫ := by
  rw [sq, sum_pi_fin_six, cubicForm_eq_sum e]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp [Fin.prod_univ_six]; ring

/-- The pairing sum of the sextic `f_T²` for a harmonic cubic: six cross pairings, each giving
`‖T‖²`. -/
theorem sum_mul_wickSum_six_of_traceFree (T : SymmetricCubic V) (hT : T.TraceFree) :
    ∑ i : Fin 6 → ι, T.coefficient e (i 0) (i 1) (i 2) * T.coefficient e (i 3) (i 4) (i 5) *
        wickSum 6 (fun k => e (i k)) =
      6 * ∑ a, ∑ b, ∑ c, T.coefficient e a b c * T.coefficient e a b c := by
  set c := T.coefficient e with hc
  have s12 : ∀ a b d, c a b d = c b a d := fun a b d => T.coefficient_swap₁₂ e a b d
  have s23 : ∀ a b d, c a b d = c a d b := fun a b d => T.coefficient_swap₂₃ e a b d
  -- The traces of `T` vanish in each pair of slots.
  have tr : ∀ m, ∑ t, c t t m = 0 := fun m => by
    rw [hc, ← T.trace_L_basis e m]; exact hT (e m)
  have tr13 : ∀ m, ∑ t, c t m t = 0 := fun m => by
    rw [← tr m]; exact Finset.sum_congr rfl fun t _ => by rw [s23]
  rw [sum_mul_wickSum_basis (p := 4), Fin.sum_univ_five]
  simp only [sum_mul_wickSum_basis_four]
  show (∑ w, ∑ s, ((∑ t, c t t s * c s w w) + (∑ t, c t t s * c w s w) + (∑ t, c t t s * c w w s))) +
      (∑ w, ∑ s, ((∑ t, c t s t * c s w w) + (∑ t, c t s t * c w s w) + (∑ t, c t s t * c w w s))) +
      (∑ w, ∑ s, ((∑ t, c t s s * c t w w) + (∑ t, c t s w * c t s w) + (∑ t, c t s w * c t w s))) +
      (∑ w, ∑ s, ((∑ t, c t s s * c w t w) + (∑ t, c t s w * c s t w) + (∑ t, c t s w * c w t s))) +
      (∑ w, ∑ s, ((∑ t, c t s s * c w w t) + (∑ t, c t s w * c s w t) + (∑ t, c t s w * c w s t))) =
      6 * ∑ a, ∑ b, ∑ d, c a b d * c a b d
  -- Rewrite everything to one triple sum and normalize each summand by the symmetry of `T`.
  have tr23 : ∀ m, ∑ s, c m s s = 0 := fun m => by
    rw [← tr m]; exact Finset.sum_congr rfl fun s _ => by rw [s12, s23, s12]
  simp only [← Finset.sum_add_distrib]
  have point : ∀ w s t : ι,
      c t t s * c s w w + c t t s * c w s w + c t t s * c w w s +
          (c t s t * c s w w + c t s t * c w s w + c t s t * c w w s) +
          (c t s s * c t w w + c t s w * c t s w + c t s w * c t w s) +
          (c t s s * c w t w + c t s w * c s t w + c t s w * c w t s) +
          (c t s s * c w w t + c t s w * c s w t + c t s w * c w s t) =
        c t t s * (c s w w + c w s w + c w w s) + c t s t * (c s w w + c w s w + c w w s) +
          c t s s * (c t w w + c w t w + c w w t) + 6 * (c w s t * c w s t) := by
    intro w s t
    have E0 : c t s w = c w s t := by rw [s12, s23, s12]
    have E1 : c t w s = c w s t := by rw [s23, E0]
    have E2 : c s t w = c w s t := by rw [s12, E0]
    have E3 : c w t s = c w s t := by rw [s23]
    have E4 : c s w t = c w s t := by rw [s12]
    linear_combination (c t s w) * (E0 + E1 + E2 + E3 + E4) + 6 * c w s t * E0
  simp only [point, Finset.sum_add_distrib]
  have z1 : ∑ w, ∑ s, ∑ t, c t t s * (c s w w + c w s w + c w w s) = 0 :=
    Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun s _ => by
      rw [← Finset.sum_mul, tr, zero_mul]
  have z2 : ∑ w, ∑ s, ∑ t, c t s t * (c s w w + c w s w + c w w s) = 0 :=
    Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun s _ => by
      rw [← Finset.sum_mul, tr13, zero_mul]
  have z3 : ∑ w, ∑ s, ∑ t, c t s s * (c t w w + c w t w + c w w t) = 0 :=
    Finset.sum_eq_zero fun w _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun t _ => by rw [← Finset.sum_mul, tr23, zero_mul]
  rw [z1, z2, z3]
  simp only [← Finset.mul_sum]
  ring

/-- **Remark 3.4, second claim.** For a harmonic cubic `T` (zero trace vector) on a space of
dimension `n ≥ 1`, the mean of `f_T(x)² = T(x,x,x)²` over the unit sphere is
`6‖T‖²/(n(n+2)(n+4))`. -/
theorem sphereAverage_cubicForm_sq_of_traceFree [Nontrivial V] (T : SymmetricCubic V)
    (hT : T.TraceFree) :
    sphereAverage (fun x => cubicForm T x ^ 2) =
      6 * ‖T‖ ^ 2 / ((Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 2) *
        (Module.finrank ℝ V + 4)) := by
  let e := stdOrthonormalBasis ℝ V
  rw [show (fun x => cubicForm T x ^ 2) = fun x => ∑ i : Fin 6 → Fin (Module.finrank ℝ V),
      T.coefficient e (i 0) (i 1) (i 2) * T.coefficient e (i 3) (i 4) (i 5) *
        ∏ k, ⟪e (i k), x⟫ from funext (cubicForm_sq_eq_pi e T),
    sphereAverage_sum_prod e, sum_mul_wickSum_six_of_traceFree e T hT,
    show (6 : ℕ) / 2 = 3 by norm_num, momentDenominator_three, ← tensorPairing_eq_sum e,
    ← inner_eq_tensorPairing, real_inner_self_eq_norm_sq]

end Moment

end

end CubicRigidity
