# Licences, source attribution and modifications

## Project code

Project code is licensed under Apache-2.0, in [LICENSE](LICENSE), to the extent that contributors hold or may license the relevant rights. This grant does not assert exclusive copyright over AI-generated output, mathematical facts or ideas. The source excerpts below come from earlier AI-generated work of the author and retain their Apache-2.0 attribution. The imported packages keep their own notices.

## Dependencies

These are Lake dependencies, fetched at the revisions pinned in [lake-manifest.json](lake-manifest.json). Each library retains its notices in its own checkout.

| Dependency | Revision | Licence | Use |
|---|---|---|---|
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Apache-2.0 | General library. The statement file imports only Mathlib. |
| [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes/tree/1757cc7c89275ab7add4f8bbde4ca7171422bbc4) v1.0.2, earlier AI-generated work of the author, [PALOMAR-2026-11-27-000073](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000073&version=1) version 1 (registered at v1.0.0, `38a79db212924d3f85f38d86277330d833f8c83f`, with the same Lean sources) | `1757cc7c89275ab7add4f8bbde4ca7171422bbc4` | Apache-2.0 | Imported by the library in proofs only. It supplies symmetric cubics with their Frobenius metric, the four model cubics, the classification of cubics of constant energy (`ThirteenPlanes.Peirce.harmonicRoundCubic_identification`, `ThirteenPlanes.ClosedBlocks.tkachevNonharmonic`), the one-loop potential and its gradient, the orthogonal-product form of Hurwitz's theorem (`ThirteenPlanes.MarkedPlane.orthogonalProduct_isotopicToHurwitz`) and the closed planes of the quaternionic model. Its [notices](https://github.com/macgregor-sudo/cartan-cubic-planes/blob/1757cc7c89275ab7add4f8bbde4ca7171422bbc4/THIRD_PARTY_NOTICES.md) credit modules from earlier work of the author and four retained modules from the [Tau Ceti project](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) (Apache-2.0). |
| [quaternionic-mub-bound](https://github.com/macgregor-sudo/quaternionic-mub-bound/tree/12f6e508223a02fe465e4fb7f0c8e454daf720f3) v1.0.0, earlier AI-generated work of the author, [PALOMAR-2026-12-10-000057](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000057&version=1) version 1 | `12f6e508223a02fe465e4fb7f0c8e454daf720f3` | Apache-2.0 | Imported only by `src/CubicRigidity/Rigidity/FivePlanes.lean`, for `QuaternionicMUB.DimensionThree.maximum_four`. |
| [albert-sequential-measurements](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/10e5ca8ce341a1cb3a812569d3081005a40007c8) v2.0.0, earlier AI-generated work of the author, [PALOMAR-2026-11-27-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=1) version 1 | `10e5ca8ce341a1cb3a812569d3081005a40007c8` | Apache-2.0 | A dependency of cartan-cubic-planes and quaternionic-mub-bound. `src/CubicRigidity/Tools/Hurwitz.lean` uses its `CompositionAlgebra.hurwitz_classification`, adapted there from [composition-algebras](https://github.com/ehrlich-b/composition-algebras/tree/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee) by Bryan Ehrlich (Apache-2.0, [PALOMAR-2026-08-29-000018](https://palomar-registry.org/entry?id=PALOMAR-2026-08-29-000018&version=1)). That package's own [notices](https://github.com/macgregor-sudo/albert-sequential-measurements/blob/10e5ca8ce341a1cb3a812569d3081005a40007c8/THIRD_PARTY_NOTICES) credit its sources. |

Mathlib brings in the following locked dependencies.

| Dependency | Pinned source revision | Licence |
|---|---|---|
| plausible | [`054b228ce0ac61d767c6e71ba73a24728f191b72`](https://github.com/leanprover-community/plausible/tree/054b228ce0ac61d767c6e71ba73a24728f191b72) | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/054b228ce0ac61d767c6e71ba73a24728f191b72/LICENSE) |
| LeanSearchClient | [`4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9`](https://github.com/leanprover-community/LeanSearchClient/tree/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9) | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9/LICENSE) |
| importGraph | [`8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0`](https://github.com/leanprover-community/import-graph/tree/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0) | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0/LICENSE) |
| proofwidgets | [`2f0f3520daeac2d9310ff25b7a877a0e5cdaa203`](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203/LICENSE) |
| aesop | [`66ff77cf0c4c898799e4b94d14db55f7a02d0c5a`](https://github.com/leanprover-community/aesop/tree/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a/LICENSE) |
| Qq | [`ff055a2fcc835935e0ae607339b455a5f5896b4b`](https://github.com/leanprover-community/quote4/tree/ff055a2fcc835935e0ae607339b455a5f5896b4b) | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/ff055a2fcc835935e0ae607339b455a5f5896b4b/LICENSE) |
| batteries | [`b4b25a3886a16daacaf6615c2eea7170a6e8f458`](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/b4b25a3886a16daacaf6615c2eea7170a6e8f458/LICENSE) |
| Cli | [`50810f72af7618bee62fe9800dc26e806c188703`](https://github.com/leanprover/lean4-cli/tree/50810f72af7618bee62fe9800dc26e806c188703) | [MIT](https://github.com/leanprover/lean4-cli/blob/50810f72af7618bee62fe9800dc26e806c188703/LICENSE) |

The [importGraph HTML template and vendored JavaScript](https://github.com/leanprover-community/import-graph/tree/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0/html-template) carry separate MIT notices in that checkout. The composition-algebras sources in albert-sequential-measurements retain their [original licence](https://github.com/macgregor-sudo/albert-sequential-measurements/blob/10e5ca8ce341a1cb3a812569d3081005a40007c8/src/CompositionAlgebras/LICENSE) and source headers.

## Copied and adapted Lean source

The following source excerpts are from cartan-cubic-planes, earlier AI-generated work of the author. They carry Apache-2.0 under the pinned package's [licence](https://github.com/macgregor-sudo/cartan-cubic-planes/blob/1757cc7c89275ab7add4f8bbde4ca7171422bbc4/LICENSE).

| Original source | Use in this package |
|---|---|
| [`src/CartanCubicPlanes/Challenge.lean`, lines 80–144](https://github.com/macgregor-sudo/cartan-cubic-planes/blob/1757cc7c89275ab7add4f8bbde4ca7171422bbc4/src/CartanCubicPlanes/Challenge.lean#L80-L144) | The block from `ComplexMatrix3` through `AlbertCartanForm` is reproduced verbatim inside `Challenge.CartanRigidity` in both `Challenge.lean` and `Definitions.lean`. The surrounding orbit definition applies the trace-cubic predicates to the Euclidean coordinate space `EuclideanSpace ℝ (Fin n)`. |
| [`src/ThirteenPlanes/Quaternionic/Definitions.lean`, lines 34–35](https://github.com/macgregor-sudo/cartan-cubic-planes/blob/1757cc7c89275ab7add4f8bbde4ca7171422bbc4/src/ThirteenPlanes/Quaternionic/Definitions.lean#L34-L35) | `realQuaternionStarModule` is a local instance in those same files and spells out `Quaternion ℝ`. Its proof is reproduced verbatim. |
| [`src/ThirteenPlanes/Basins/Existence.lean`, lines 68–108](https://github.com/macgregor-sudo/cartan-cubic-planes/blob/1757cc7c89275ab7add4f8bbde4ca7171422bbc4/src/ThirteenPlanes/Basins/Existence.lean#L68-L108) | `src/CubicRigidity/Flow/GlobalODE.lean` generalizes `exists_forward_of_lipschitz` from `ℝ × ℝ` to a complete real inner product space, using `Solves`. The interval-gluing block is reproduced verbatim. |
| [`src/ThirteenPlanes/Peirce/SlotTransport.lean`, lines 112–123](https://github.com/macgregor-sudo/cartan-cubic-planes/blob/1757cc7c89275ab7add4f8bbde4ca7171422bbc4/src/ThirteenPlanes/Peirce/SlotTransport.lean#L112-L123) | The body of `diagonal_polarization` is reproduced with public theorem names in `src/CubicRigidity/Floor/Ternary/Equality.lean` and `src/CubicRigidity/Flow/RoundFlow/Identities.lean`. The same calculation also appears in [`CartanTrilinear.lean`, lines 49–61](https://github.com/macgregor-sudo/cartan-cubic-planes/blob/1757cc7c89275ab7add4f8bbde4ca7171422bbc4/src/ThirteenPlanes/Peirce/CartanTrilinear.lean#L49-L61) as `diagonal_polarize`. |

The octonion block's Cayley–Dickson convention and Hermitian upper-entry coordinates follow `Octonion`, `octMul`, `octConj`, `Albert` and `albertMatrix` in [the earlier albert-sequential-measurements statement file](https://github.com/macgregor-sudo/albert-sequential-measurements/blob/10e5ca8ce341a1cb3a812569d3081005a40007c8/src/Challenge.lean#L49-L107), also Apache-2.0.

## Mathematical citations

The papers and books cited in the README and in docstrings are mathematical references. The tables above identify the code sources separately.

Thank you to the authors and maintainers credited above and to the Lean and Mathlib contributors. "If I have seen further it is by standing on the sholders of Giants." — Isaac Newton, letter to Robert Hooke, 1676.

Except for attributed third-party material, all text and code is AI-generated under Robert MacGregor’s direction.
