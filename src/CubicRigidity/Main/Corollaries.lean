module

public import CubicRigidity.Main.Corollaries.Stability
public import CubicRigidity.Main.Corollaries.Squares
public import CubicRigidity.Main.Corollaries.Product

/-!
# Consequences of the splitting, stability and gap estimates

The following results combine the estimates in `CubicRigidity.Contracts.Rigidity`.

* `CubicRigidity.Main.Corollaries.Stability`: Theorem 5.6 (`gap_theorem`), Theorem 5.9
  (`stab_theorem`), Corollary 5.10 (`rigidity_corollary`), Corollary 3.9 (`onesided_stab`),
  Remark 5.11 (`rigidityConstant_optimal_mem_Icc`, `ternary_example`) and the discussion's
  bounds on the excess of the peak (`one_div_fourteen_le_mul_excess`, `four_fields_excess`);
* `CubicRigidity.Main.Corollaries.Squares`: the chain (6.3) of Lemma 6.3
  (`squares_chain`, through `responseDefect`);
* `CubicRigidity.Main.Corollaries.Product`: Lemma 5.5 with its printed bound `5/9`
  (`hidden_product`).
-/

@[expose] public section
