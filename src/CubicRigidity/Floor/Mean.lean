module

public import ThirteenPlanes.SphereMoments.Energy
public import ThirteenPlanes.HessianSpectrum.SquaresInvariance
public import ThirteenPlanes.CubicMetric

/-!
# The sphere mean of the squared length `‖T(x,x)‖²` for a cubic

For a real symmetric cubic `T` on a real inner product space of dimension `n ≥ 1`, with trace
vector `h(T)` (`⟪h(T), x⟫ = tr T(x,·)`) and Frobenius norm `‖T‖`,
`𝔼 ‖T(x,x)‖² = (2‖T‖² + ‖h(T)‖²)/(n(n+2)) ≥ ‖T‖²/N`, `N = n(n+2)/2`,
the average taken over the unit sphere. This is the paper's Lemma 3.1 (with `8 V_T = ‖T(x,x)‖²`).

## Main results

* `CubicRigidity.sphereAverage_norm_squareMap_sq_eq_trVector` (Lemma 3.1, equality).
* `CubicRigidity.norm_sq_div_le_sphereAverage_norm_squareMap_sq` (Lemma 3.1, inequality).

## Method

A restatement of the fourth-moment computation `ThirteenPlanes.sphereAverage_norm_squareMap_sq`
in a fixed orthonormal basis, converted to basis-free norms.
-/

open scoped RealInnerProductSpace BigOperators

@[expose] public section

namespace CubicRigidity

open ThirteenPlanes

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The mean of `‖T(x,x)‖²`** (paper Lemma 3.1, equality; the fourth moment of a uniform
unit vector is the sum of the three pairings over `n(n+2)`). For every symmetric cubic `T`
(zero included) on a space of dimension `n ≥ 1`,
`𝔼_{‖x‖=1} ‖T(x,x)‖² = (2‖T‖² + ‖h(T)‖²)/(n(n+2))`, with `h(T)` the trace vector. -/
theorem sphereAverage_norm_squareMap_sq_eq_trVector [Nontrivial V] (T : SymmetricCubic V) :
    sphereAverage (fun x => ‖T.squareMap x‖ ^ 2) =
      (2 * ‖T‖ ^ 2 + ‖T.trVector‖ ^ 2) /
        ((Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 2)) := by
  let e := stdOrthonormalBasis ℝ V
  rw [sphereAverage_norm_squareMap_sq e T]
  -- The basis sum of squared traces is the squared norm of the trace vector.
  have htr : T.traceNormSq e = ‖T.trVector‖ ^ 2 := by
    rw [SymmetricCubic.traceNormSq, ← e.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [real_inner_comm, SymmetricCubic.trVector, SymmetricCubic.inner_riesz,
      LinearMap.comp_apply]
  -- The Frobenius norm is the coefficient pairing.
  have hnorm : T.tensorPairing T = ‖T‖ ^ 2 := by
    rw [← SymmetricCubic.inner_eq_tensorPairing, real_inner_self_eq_norm_sq]
  rw [htr, hnorm]
  ring

/-- **The averaging bound** (paper Lemma 3.1, inequality). For every symmetric cubic `T` on a
space of dimension `n ≥ 1`, `‖T‖²/(n(n+2)/2) ≤ 𝔼_{‖x‖=1} ‖T(x,x)‖²`, i.e. `r_T ≤ 8 𝔼 V_T`. -/
theorem norm_sq_div_le_sphereAverage_norm_squareMap_sq [Nontrivial V] (T : SymmetricCubic V) :
    ‖T‖ ^ 2 / ((Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 2) / 2) ≤
      sphereAverage (fun x => ‖T.squareMap x‖ ^ 2) := by
  rw [sphereAverage_norm_squareMap_sq_eq_trVector]
  have hn : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast Module.finrank_pos
  rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [sq_nonneg ‖T.trVector‖]

end

end CubicRigidity
