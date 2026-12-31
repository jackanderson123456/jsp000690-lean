# Regular critical triple systems of unbounded degree

The question in [JSP-000690](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0601-0700.md#JSP-000690) asks for minimum degree at least seven. [Ruiliang Li](https://arxiv.org/abs/2512.24850) already answered this question. We address the chromatic interpretation throughout. A proper colouring of a triple system gives each edge at least two colours.

## Theorem

Let $A_0=1$ and $A_{j+1}=(9\cdot 2^j-1)A_j$. For any integers $k,t\ge 0$, there is a simple $3$-uniform hypergraph with

$$
|V|=(2t+1)A_{k+1},\qquad d(v)=6\cdot 2^k\quad (v\in V)
$$

whose chromatic number is three and falls to exactly two on deletion of any one edge or vertex. Vertex deletion removes the incident edges. Thus an unbounded sequence of regular degrees is possible, each at infinitely many orders. For example,

| $k$ | Degree | Orders obtained | Edges at the first order |
| --- | ---: | --- | ---: |
| 0 | 6 | odd multiples of 8 | 16 |
| 1 | 12 | odd multiples of 136 | 544 |
| 2 | 24 | odd multiples of 4760 | 38080 |

The second row answers the original question. These orders are sufficient, with no claim of optimality. The formal statement is [`Triples.family_at`](Triples/Main.lean).

## 1. Indexed triples

Temporarily work with a list of three positions at each edge index $e\in E$. Write $f(e,j)\in V$ for the vertex in position $j$. An occurrence is a pair $p=(e,j)$, with origin $v(p)=f(e,j)$. At this stage count occurrences with multiplicity. Assume the following properties.

1. Each vertex has exactly $d\ge 2$ occurrences.
2. Every binary colouring makes at least one triple monochromatic.
3. For each edge index $e$ there exists a binary colouring making $e$ the **only** monochromatic triple. Call this a witness for $e$.

For the seed, index vertices and edges by residues $i$ modulo $2t+1$ and use triples $(i,i,i+1)$. Each vertex occurs three times. A proper colouring would have to alternate around an odd cycle. To witness edge $i$, give its two endpoints the same colour and alternate along the remaining path of even length. For $t=0$ there is a single triple of three copies of the same vertex, for which these assertions also hold. Repetitions in the seed disappear in the first expansion.

## 2. Expansion

Put $\ell=2d-1$. Introduce a distinct vertex $b_p$ for each occurrence and a separate cycle of $\ell$ vertices $z_{v,x}$ at each old vertex $v$, with $x$ taken modulo $\ell$. The only new triples are

$$
P_e=\{b_{(e,0)},b_{(e,1)},b_{(e,2)}\},\qquad
Q_{p,x}=\{b_p,z_{v(p),x},z_{v(p),x+1}\}.
$$

Each triple has three distinct vertices since $\ell\ge3$. Each $b_p$ lies in one $P$ and $\ell$ triples of type $Q$. Each $z_{v,x}$ occurs in two consecutive pairs, each used by all $d$ occurrences at $v$. The new degree is exactly $2d$. The number of new vertices is $(d+\ell)|V|=(3d-1)|V|$.

**Obstruction.** In a proper binary colouring, each odd cycle has an adjacent pair of the same colour. All flags $b_p$ of that origin must take the opposite colour by the corresponding $Q$ triples. Giving each old vertex the common colour of its flags would properly colour all old triples by the $P$ constraints. This contradicts property 2.

**Witness for $P_e$.** Take a witness $a$ for $e$ in the old system. Colour each $b_p$ by $a(v(p))$ and all vertices on the cycle at $v$ by the opposite of $a(v)$. Every $Q$ is proper and the $P$ triples reproduce the old colouring.

**Witness for $Q_{p,x}$.** Write $p=(e,j)$ and start with the preceding witness for $P_e$. Flip $b_p$. This fixes $P_e$ and affects no other $P$. On the cycle at $v(p)$, set the chosen adjacent pair to the flipped colour and alternate along the complementary path of length $\ell-1$. All other adjacent pairs on this cycle are now bichromatic. At the chosen pair all flags except $b_p$ have the opposite colour. No other cycle is affected. Thus exactly $Q_{p,x}$ is monochromatic.

These witnesses also prove there are no repeated edges. Two indices with the same underlying set could never be separated by such a colouring. This proves that expansion preserves all three properties and produces a simple triple system.

## 3. Iteration and exact chromatic numbers

After $j$ steps the degree is $3\cdot2^j$. The next order multiplier is $3(3\cdot2^j)-1$, giving the claimed parameters after $k+1$ steps.

Deleting an edge permits its witness colouring. For a vertex, take the witness for any incident edge, which exists by positive degree, and remove that vertex and its incident edges. The resulting colourings use at most two colours. For every vertex there is an edge avoiding it, since otherwise colouring that vertex alone in one colour and all others in another would be proper. Hence vertex deletion leaves an edge. Edge deletion also leaves an edge by applying the same observation to one vertex of the deleted edge. Thus both deletions leave chromatic number exactly two.

Finally give any one vertex a third colour in a proper binary colouring after its deletion. Every incident triple has two other vertices, so this properly colours the full system. The binary obstruction proves that its chromatic number is exactly three. This completes the proof.

See [the project overview](README.md) for prior work, attribution, formal definitions and verification.
