# Regular critical triple systems

A mathematical proof and a Lean 4 project for [JSP-000690](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0601-0700.md#JSP-000690), the **chromatic** question in [Erdős 834](https://www.erdosproblems.com/834).

[Read the mathematical proof](PROOF.md) · [Formal theorems](Triples/Main.lean) · [Audit](Audit.lean)

For each $k\ge0$ we construct $6\cdot 2^k$-regular, three-uniform, three-chromatic hypergraphs of infinitely many orders. Deleting any edge or any vertex drops the chromatic number to exactly two. In fact every odd multiple of

$$
\prod_{j=0}^{k}(9\cdot2^j-1)
$$

is an admissible order. The case $k=1$ gives degree 12 and includes a 136-vertex solution to the original minimum-degree question.

## What is proved

- [`Triples.family_at`, `Triples.factor_succ`, `Triples.infinite_orders` and `Triples.unbounded`](Triples/Main.lean) prove the stated family, order formula and unboundedness.
- [`Erdos834.erdos_834.parts.ii`](Triples/Main.lean) gives the existence theorem on `Fin n`, with the quantifiers of [Formal Conjectures, part ii](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/834.lean). The JSP entry asks expressly for chromatic criticality. The transversal interpretation in part i is a separate question outside this project.
- [`Bridge.lean`](Triples/Bridge.lean) uses the five relevant [finite hypergraph definitions](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) with local imports and expanded cardinality notation. A proper colouring makes every edge nonmonochromatic. Vertex deletion retains the now isolated vertex in the ambient type and filters out its incident edges, exactly as in part ii.

| Proof step | Lean sources |
| --- | --- |
| Indexed triples, odd cycles and auxiliary seed | [Basic](Triples/Basic.lean), [Cycle](Triples/Cycle.lean), [Seed](Triples/Seed.lean) |
| Expansion forces equal colours at flags of the same origin | [Expand](Triples/Expand.lean) |
| Each edge has a witness making exactly that edge monochromatic | [Witness](Triples/Witness.lean) |
| Incidence bijections double the degree, iteration counts vertices and edges | [Degree](Triples/Degree.lean), [Family](Triples/Family.lean) |
| Conversion to finite sets preserves degrees and gives exact chromatic numbers | [Bridge](Triples/Bridge.lean) |

Only the auxiliary seed permits a repeated vertex within a triple. The first expansion separates its positions. Witness colourings separate all distinct edge indices, so passing to a set of edges does not lose multiplicity.

## Attribution and scope

[Ruiliang Li](https://arxiv.org/abs/2512.24850) solved the minimum-degree question in 2025, including a nine-vertex chromatic example. Earlier Lean submissions include [PR 747](https://github.com/TheJustinSunPrize/awards/pull/747) and [PR 5971](https://github.com/TheJustinSunPrize/awards/pull/5971). For regular examples and related results see [PR 1097](https://github.com/TheJustinSunPrize/awards/pull/1097), [PR 2545](https://github.com/TheJustinSunPrize/awards/pull/2545), [PR 5600](https://github.com/TheJustinSunPrize/awards/pull/5600) and [PR 5863](https://github.com/TheJustinSunPrize/awards/pull/5863).

For dense critical hypergraphs and earlier uses of constraints enforcing equality, see [Rödl and Siggers](https://doi.org/10.1002/jgt.20166), especially [Theorem 2.1 and Construction 3.1 of the technical report](https://www.cs.emory.edu/technical-reports/techrep-00070.pdf). Density controls average degree. The question studied here is exact regularity, with explicit orders for infinitely many degrees. Our systems may have two edges sharing two vertices. We do not claim all degrees, minimal order, global priority or a first formalization of the original existence statement.

[jackanderson123456](https://github.com/jackanderson123456) set the research goal and authorized submission. OpenAI Codex and collaborating AI agents developed the arguments, wrote the exposition and Lean code, and ran the local checks. The adapted finite definitions and original statement are copyright 2026 The Formal Conjectures Authors under [Apache 2.0](LICENSE-APACHE). Mathematical and formal review are pending. No independent human verification is claimed.

## Reproduce

Use the selected commit and [Lean 4.34.1](lean-toolchain). The [manifest](lake-manifest.json) pins nine dependencies, including mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
lake env leanchecker --verbose Triples Audit
lake env leanchecker --fresh --verbose Audit
```

The [audit](Audit.lean) prints the trust dependencies of 23 declarations. Each uses a subset of `propext`, `Classical.choice` and `Quot.sound`. These checks concern the formal proof. Novelty, attribution and correspondence with the problem require separate review.
