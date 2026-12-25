module

public import CubicRigidity.Core.Deviation
public import CubicRigidity.Core.Cartan
public import CubicRigidity.Floor.Mean
public import CubicRigidity.Floor.CartanSphere
public import CubicRigidity.Tools.Blekherman

/-!
# The averaging bound and its equality cases

For a real symmetric cubic `T` on a finite-dimensional real inner product space `V` of dimension
`n`, the peak `sup_{‖x‖=1} ‖T(x,x)‖²` is at least the averaging bound `r_T = ‖T‖²/N`,
`N = n(n+2)/2`; equivalently `sup V_T ≥ ‖T‖²/(4n(n+2))` for the energy `V_T = ‖T(x,x)‖²/8`. For
`n ≥ 3` and `T ≠ 0` equality holds exactly on the Cartan cone (paper, Proposition 3.3).

## Main results

* `CubicRigidity.reference_le_peak`: `r_T ≤ peak T` (every dimension, every `T`).
* `CubicRigidity.norm_sq_div_le_iSup_energy`: the paper's form `‖T‖²/(4n(n+2)) ≤ sup V_T`.
* `CubicRigidity.peak_eq_reference_iff` (Proposition 3.3, equality case): for `n ≥ 3`, `T ≠ 0`,
  `peak T = r_T ↔ T ∈ cone V`; `CubicRigidity.iSup_energy_eq_iff` is the energy form.
* For `C ∈ orbit V`: `‖C(x,x)‖ = ‖x‖²`, `h(C) = 0`, `‖C‖² = N`, `r_C = 1`, `peak C = 1`,
  `δ(C) = 0`.
* `CubicRigidity.deviation_eq_zero_iff`: for `n ≥ 3`, `T ≠ 0`, `δ(T) = 0 ↔ T ∈ cone V`.

## Method

The inequality is mean ≤ maximum with Lemma 3.1. At equality the mean formula forces the trace
vector to vanish, and the nonnegative quartic `peak·‖x‖⁴ − ‖T(x,x)‖²` has mean zero, so by
Blekherman's bound (Theorem 3.8) it vanishes on the sphere. After scaling, the Cartan–Tkachev
classification of trace-free eikonal cubics (`eikonal_traceFree_classification`) places `T` on
the cone. The converse is Lemma 3.2. (The printed proof reaches constancy on the sphere
by continuity; the Lean uses Blekherman's bound in its place.)

## References

* É. Cartan, Math. Z. 45 (1939); V. G. Tkachev, Proc. Amer. Math. Soc. 138 (2010), Theorem 1.1.
* G. Blekherman, Discrete Comput. Geom. 32 (2004), Theorem 6.3, degree four.
-/

open scoped RealInnerProductSpace
open Metric

@[expose] public section

namespace CubicRigidity

noncomputable section

open ThirteenPlanes ThirteenPlanes.SymmetricCubic ThirteenPlanes.Peirce

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The trace vector -/

/-- The trace vector `h(T)` represents `x ↦ tr T(x,·)`. -/
theorem inner_trVector (T : SymmetricCubic V) (x : V) :
    ⟪T.trVector, x⟫ = LinearMap.trace ℝ V (T.L x) := by
  rw [SymmetricCubic.trVector, SymmetricCubic.inner_riesz, LinearMap.comp_apply]

/-- A cubic is harmonic (trace-free) exactly when its trace vector vanishes. -/
theorem traceFree_iff_trVector_eq_zero (T : SymmetricCubic V) :
    T.TraceFree ↔ T.trVector = 0 := by
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro x
    rw [inner_trVector, h x, inner_zero_left]
  · intro h x
    rw [← inner_trVector, h, inner_zero_left]

omit [FiniteDimensional ℝ V] in
/-- Scaling preserves harmonicity. -/
theorem traceFree_smul (c : ℝ) {T : SymmetricCubic V} (hT : T.TraceFree) :
    (c • T).TraceFree := by
  intro x
  have : (c • T).L x = c • T.L x := rfl
  rw [this, map_smul, hT x, smul_zero]

/-! ### Mean and maximum -/

/-- The sphere average of `‖x‖⁴` is `1`. -/
theorem sphereAverage_norm_pow_four [Nontrivial V] :
    sphereAverage (fun x : V => ‖x‖ ^ 4) = 1 := by
  rw [sphereAverage_congr_sphere (g := fun _ => (1 : ℝ)) (fun x hx => by simp [hx]),
    sphereAverage_const]

/-- The mean of `‖T(x,x)‖²` over the sphere is at most its peak. -/
theorem sphereAverage_norm_squareMap_sq_le_peak [Nontrivial V] (T : SymmetricCubic V) :
    sphereAverage (fun x => ‖T.squareMap x‖ ^ 2) ≤ peak T := by
  have h0 : 0 ≤ sphereAverage (fun x => peak T - ‖T.squareMap x‖ ^ 2) :=
    sphereAverage_nonneg fun x hx => sub_nonneg.mpr (norm_squareMap_sq_le_peak_of_unit T hx)
  rw [sphereAverage_sub continuous_const (continuous_norm_squareMap_sq T),
    sphereAverage_const] at h0
  linarith

/-- **The averaging bound** (paper, Proposition 3.3, inequality): `r_T ≤ peak T`. It
holds in every dimension (in dimension zero both sides vanish). -/
theorem reference_le_peak (T : SymmetricCubic V) : reference T ≤ peak T := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have h0 : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
    simp [reference, h0, N, peak_nonneg]
  · calc reference T
        = ‖T‖ ^ 2 / ((Module.finrank ℝ V : ℝ) * (Module.finrank ℝ V + 2) / 2) := rfl
      _ ≤ sphereAverage (fun x => ‖T.squareMap x‖ ^ 2) :=
        norm_sq_div_le_sphereAverage_norm_squareMap_sq T
      _ ≤ peak T := sphereAverage_norm_squareMap_sq_le_peak T

omit [FiniteDimensional ℝ V] in
/-- The supremum of the energy `V_T = ‖T(x,x)‖²/8` over the unit sphere is `peak T / 8`. -/
theorem iSup_energy (T : SymmetricCubic V) :
    (⨆ x : sphere (0 : V) 1, energy T x) = peak T / 8 := by
  simp only [energy, peak, div_eq_mul_inv]
  rw [Real.iSup_mul_of_nonneg (by norm_num)]

/-- **The averaging bound, energy form** (paper, Proposition 3.3):
`‖T‖²/(4n(n+2)) ≤ sup_{‖x‖=1} V_T(x)`. -/
theorem norm_sq_div_le_iSup_energy (T : SymmetricCubic V) :
    ‖T‖ ^ 2 / (4 * Module.finrank ℝ V * (Module.finrank ℝ V + 2)) ≤
      ⨆ x : sphere (0 : V) 1, energy T x := by
  rw [iSup_energy]
  have h := reference_le_peak T
  have : ‖T‖ ^ 2 / (4 * Module.finrank ℝ V * (Module.finrank ℝ V + 2)) = reference T / 8 := by
    rw [reference, N, div_div]
    congr 1
    ring
  rw [this]
  linarith

/-! ### The equality case -/

/-- At equality `peak T = r_T` the trace vector vanishes and `‖T(x,x)‖² = r_T ‖x‖⁴` for every
`x`: equality in mean ≤ maximum, with Blekherman's bound for the quartic
`peak·‖x‖⁴ − ‖T(x,x)‖²`. -/
theorem trVector_eq_zero_and_norm_squareMap_sq_of_peak_eq [Nontrivial V] {T : SymmetricCubic V}
    (h : peak T = reference T) :
    T.trVector = 0 ∧ ∀ x : V, ‖T.squareMap x‖ ^ 2 = reference T * ‖x‖ ^ 4 := by
  set n : ℝ := (Module.finrank ℝ V : ℝ) with hn
  have hn0 : (0 : ℝ) < n := by rw [hn]; exact_mod_cast Module.finrank_pos
  have hpos : 0 < n * (n + 2) := by positivity
  have hmean := sphereAverage_norm_squareMap_sq_eq_trVector T
  have hle := sphereAverage_norm_squareMap_sq_le_peak T
  have hge : reference T ≤ sphereAverage (fun x => ‖T.squareMap x‖ ^ 2) :=
    norm_sq_div_le_sphereAverage_norm_squareMap_sq T
  have href : reference T = 2 * ‖T‖ ^ 2 / (n * (n + 2)) := by
    rw [reference, N, ← hn]
    field_simp
  -- Equality in mean ≤ maximum leaves no room for the trace vector.
  have htr : ‖T.trVector‖ ^ 2 = 0 := by
    have hmle : (2 * ‖T‖ ^ 2 + ‖T.trVector‖ ^ 2) / (n * (n + 2)) ≤ 2 * ‖T‖ ^ 2 / (n * (n + 2)) := by
      rw [← hmean, ← href, ← h]
      exact hle
    rw [div_le_div_iff_of_pos_right hpos] at hmle
    nlinarith [sq_nonneg ‖T.trVector‖]
  refine ⟨norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp htr), ?_⟩
  -- The nonnegative quartic `peak·‖x‖⁴ − ‖T(x,x)‖²` has mean zero.
  let P : V → ℝ := fun x => peak T * ‖x‖ ^ 4 - ‖T.squareMap x‖ ^ 2
  have hP : P ∈ quarticForms V :=
    Submodule.sub_mem _ (Submodule.smul_mem _ (peak T) (norm_pow_four_mem_quarticForms (V := V)))
      (norm_squareMap_sq_mem_quarticForms T)
  have hPnn : ∀ x : V, ‖x‖ = 1 → 0 ≤ P x := fun x hx => by
    have := norm_squareMap_sq_le_peak T x
    simp only [P]
    linarith
  have havgP : sphereAverage P = 0 := by
    have hsplit : sphereAverage P = sphereAverage (fun x : V => peak T * ‖x‖ ^ 4) -
        sphereAverage (fun x => ‖T.squareMap x‖ ^ 2) :=
      sphereAverage_sub (by fun_prop) (continuous_norm_squareMap_sq T)
    rw [hsplit, sphereAverage_const_mul, sphereAverage_norm_pow_four, mul_one]
    linarith
  -- By Blekherman's bound it vanishes on the sphere; homogeneity does the rest.
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [squareMap_zero_vector]
  obtain ⟨u, hu, hxu⟩ := exists_unit_norm_squareMap_sq T hx
  have h1 := apply_le_mul_sphereAverage_of_nonneg hP hPnn hu
  rw [havgP, mul_zero] at h1
  have hPu : P u = 0 := le_antisymm h1 (hPnn u hu)
  simp only [P, hu, one_pow, mul_one] at hPu
  rw [hxu, ← h, show ‖T.squareMap u‖ ^ 2 = peak T by linarith]
  ring

/-! ### The Cartan orbit (Lemma 3.2, in the form used below) -/

/-- Elements of the orbit satisfy `‖C(x,x)‖ = ‖x‖²` and are harmonic. -/
theorem norm_squareMap_and_traceFree_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    (∀ x : V, ‖C.squareMap x‖ = ‖x‖ ^ 2) ∧ C.TraceFree := by
  rcases hC with ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩
  · exact ⟨(realCartan_pullback I).1, (realCartan_pullback I).2.1⟩
  · exact ⟨(complexCartan_pullback I).1, (complexCartan_pullback I).2.1⟩
  · exact ⟨(quaternionCartan_pullback I).1, (quaternionCartan_pullback I).2.1⟩
  · exact ⟨(nativeCartan_pullback I).1, (nativeCartan_pullback I).2.1⟩

/-- Lemma 3.2: `‖C(x,x)‖ = ‖x‖²` on the orbit. -/
theorem norm_squareMap_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) (x : V) :
    ‖C.squareMap x‖ = ‖x‖ ^ 2 :=
  (norm_squareMap_and_traceFree_of_mem_orbit hC).1 x

/-- Lemma 3.2: elements of the orbit are harmonic. -/
theorem traceFree_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) : C.TraceFree :=
  (norm_squareMap_and_traceFree_of_mem_orbit hC).2

/-- Lemma 3.2: the trace vector vanishes on the orbit. -/
theorem trVector_eq_zero_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    C.trVector = 0 :=
  (traceFree_iff_trVector_eq_zero C).1 (traceFree_of_mem_orbit hC)

/-- The orbit lives in positive dimension. -/
theorem finrank_pos_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    0 < Module.finrank ℝ V := by
  rcases allowed_of_mem_orbit hC with h | h | h | h <;> omega

/-- Lemma 3.2: `‖C‖² = N` on the orbit. -/
theorem norm_sq_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) :
    ‖C‖ ^ 2 = N (Module.finrank ℝ V) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (finrank_pos_of_mem_orbit hC)
  rw [norm_sq_of_traceFree_of_norm_squareMap C (traceFree_of_mem_orbit hC)
    (norm_squareMap_of_mem_orbit hC), N]

theorem reference_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) : reference C = 1 := by
  rw [reference, norm_sq_of_mem_orbit hC,
    div_self (N_pos (finrank_pos_of_mem_orbit hC)).ne']

theorem peak_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) : peak C = 1 := by
  obtain ⟨x, hx, hpk⟩ := exists_peak_eq C (finrank_pos_of_mem_orbit hC)
  rw [← hpk, norm_squareMap_of_mem_orbit hC, hx]
  norm_num

theorem deviation_of_mem_orbit {C : SymmetricCubic V} (hC : C ∈ orbit V) : deviation C = 0 := by
  refine le_antisymm ?_ (deviation_nonneg C)
  refine sphereSup_le (V := V) (f := fun x => |‖C.squareMap x‖ ^ 2 / reference C - 1|) le_rfl
    fun x hx => ?_
  rw [reference_of_mem_orbit hC, norm_squareMap_of_mem_orbit hC, hx]
  norm_num

/-- `peak T = r_T` on the Cartan cone. -/
theorem peak_eq_reference_of_mem_cone {T : SymmetricCubic V} (hT : T ∈ cone V) :
    peak T = reference T := by
  rcases hT with rfl | ⟨c, C, hC, rfl⟩
  · have h1 := peak_smul 0 (0 : SymmetricCubic V)
    have h2 := reference_smul 0 (0 : SymmetricCubic V)
    rw [zero_smul] at h1 h2
    rw [h1, h2]
    ring
  · rw [peak_smul, reference_smul, peak_of_mem_orbit hC, reference_of_mem_orbit hC]

/-- A harmonic cubic with `‖T(x,x)‖² = r ‖x‖⁴`, `r > 0`, in dimension at least three lies on
the Cartan cone (Cartan 1939; Tkachev 2010, Theorem 1.1, after scaling). -/
theorem mem_cone_of_eikonal (hn : 3 ≤ Module.finrank ℝ V) {T : SymmetricCubic V}
    (hT : T.TraceFree) {r : ℝ} (hr : 0 < r) (hsq : ∀ x : V, ‖T.squareMap x‖ ^ 2 = r * ‖x‖ ^ 4) :
    T ∈ cone V := by
  set S : SymmetricCubic V := (Real.sqrt r)⁻¹ • T with hS
  have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hSsq : ∀ x : V, ‖S.squareMap x‖ ^ 2 = ‖x‖ ^ 4 := by
    intro x
    rw [hS, norm_squareMap_sq_smul, hsq, inv_pow, Real.sq_sqrt hr.le, ← mul_assoc,
      inv_mul_cancel₀ hr.ne', one_mul]
  have hSorb : S ∈ orbit V := by
    rcases eikonal_traceFree_classification hn S (traceFree_smul _ hT) hSsq with
      ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  refine Or.inr ⟨Real.sqrt r, S, hSorb, ?_⟩
  rw [hS, smul_smul, mul_inv_cancel₀ hsr, one_smul]

/-- **Equality in the averaging bound** (paper, Proposition 3.3): for `n ≥ 3` and
`T ≠ 0`, `peak T = r_T` exactly when `T` lies on the Cartan cone. -/
theorem peak_eq_reference_iff (hn : 3 ≤ Module.finrank ℝ V) {T : SymmetricCubic V}
    (hT : T ≠ 0) : peak T = reference T ↔ T ∈ cone V := by
  refine ⟨fun h => ?_, peak_eq_reference_of_mem_cone⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨htr, hsq⟩ := trVector_eq_zero_and_norm_squareMap_sq_of_peak_eq h
  exact mem_cone_of_eikonal hn ((traceFree_iff_trVector_eq_zero T).2 htr) (reference_pos hT) hsq

/-- **Equality in Proposition 3.3.** For `n ≥ 3` and `T ≠ 0`, equality in the energy bound
`norm_sq_div_le_iSup_energy` holds exactly when `T` lies on the Cartan cone. -/
theorem iSup_energy_eq_iff (hn : 3 ≤ Module.finrank ℝ V) {T : SymmetricCubic V} (hT : T ≠ 0) :
    (⨆ x : sphere (0 : V) 1, energy T x) =
        ‖T‖ ^ 2 / (4 * Module.finrank ℝ V * (Module.finrank ℝ V + 2)) ↔ T ∈ cone V := by
  have : ‖T‖ ^ 2 / (4 * Module.finrank ℝ V * (Module.finrank ℝ V + 2)) = reference T / 8 := by
    rw [reference, N, div_div]
    congr 1
    ring
  rw [iSup_energy, this, ← peak_eq_reference_iff hn hT]
  constructor <;> intro h <;> linarith

/-- For `n ≥ 3` and `T ≠ 0`, the deviation `δ(T)` vanishes exactly on the Cartan cone. -/
theorem deviation_eq_zero_iff (hn : 3 ≤ Module.finrank ℝ V) {T : SymmetricCubic V}
    (hT : T ≠ 0) : deviation T = 0 ↔ T ∈ cone V := by
  constructor
  · intro h
    rw [← peak_eq_reference_iff hn hT]
    have hr := reference_pos hT
    have hunit : ∀ x : V, ‖x‖ = 1 → ‖T.squareMap x‖ ^ 2 = reference T := by
      intro x hx
      have h1 := abs_div_reference_sub_one_le_deviation T hx
      rw [h] at h1
      have h2 : ‖T.squareMap x‖ ^ 2 / reference T - 1 = 0 := abs_nonpos_iff.mp h1
      field_simp at h2
      linarith
    obtain ⟨x, hx, hpk⟩ := exists_peak_eq T (finrank_pos_of_ne_zero hT)
    rw [← hpk, hunit x hx]
  · rintro (h | ⟨c, C, hC, rfl⟩)
    · exact absurd h hT
    · have hc : c ≠ 0 := by
        rintro rfl
        exact hT (zero_smul ℝ C)
      rw [deviation_smul hc, deviation_of_mem_orbit hC]

end

end CubicRigidity
