module

public import CubicRigidity.Contracts.Rigidity
public import CubicRigidity.Tools.FiveDirections

/-!
# The dimension bound for a symmetric pencil

`CubicRigidity.pencilDimRule` proves the statement `PencilDimRule` by the
five-direction argument of `CubicRigidity.Tools.FiveDirections`: a symmetric pencil
`P : V → End U` with `dim U = 2m`, `dim V = m + 1`, `m > 0`, `B > 0` and squared norms in
`[0.69 B, B]` on unit pairs has `m ∈ {1, 2, 4, 8}`. The formalization appendix describes this
linear algebra proof of the dimension step in Lemma 5.5.
-/

@[expose] public section

namespace CubicRigidity

/-- The dimension bound for nearly isometric symmetric pencils: `m ∈ {1, 2, 4, 8}`. -/
theorem pencilDimRule : PencilDimRule :=
  fun _ _ _ _ _ _ _ _ m B P hm hB hU hV hP hb => pencil_dim m B P hm hB hU hV hP hb

end CubicRigidity
