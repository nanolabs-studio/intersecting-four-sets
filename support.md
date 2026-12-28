# Requiring every point to occur

**Diego Roldan · Nanø Labs Research**

Companion to [the proof of the bound 42](proof.md). The problem is for intersecting families of distinct four-element sets with covering number four. Here the number $n$ counts the points in the union, so there are no unused points. Write $M(n)$ for the largest possible number of edges.

| $n$ | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $M(n)$ | 35 | 35 | 41 | 42 | 41 | 39 | 37 | 35 | 35 | 35 |

The maximum with unused points allowed is the running maximum of this row. It is constant from ten onward. The exact support version continues to change. The version allowing unused points for $n\ge8$ is the one in [*Intersecting families with covering number three II*, Problem 1.3](https://arxiv.org/pdf/2605.08603#page=2).

## Extremal examples and small supports

[Ten explicit examples](witnesses.json) give the lower bounds. A positive integer encodes the points of a row by its set bits, starting with bit zero. The [driver](verify.py) converts each row to an ordinary set. It checks row sizes, distinctness, the full union, all pair intersections and escape from every triple.

For $n<7$ the complement of any three support points covers the family and has size at most three. A nonempty four-uniform family has at least four points. For $n=7$ there are only 35 rows. For eight points each complementary pair contributes at most one row, again giving 35.

## Bounding the degree of the most frequent point

Use $x,K,W,w,T,I,U,A$ from the main proof. Set $d=|U|$, and seek a family with at least $g$ edges and at least $n_0$ points. We require $r=\max(1,n_0-w)$ or more distinct exterior points. Join two triples in $T$ if they are disjoint. They must use the same exterior point, since their two four-sets intersect. Every triple has a partner, so every exterior point accounts for at least two triples. This gives

$$
|T|\ge2r,\qquad
\deg_F(v)\le\deg_F(x)\le |T|-2(r-1)\le L=d-2(r-1).
$$

There are at least $r$ connected components. Picking one disjoint pair for each exterior point gives an induced matching of size at least $r$ in the graph on $U$. To find such a matching, try the smallest endpoint and its possible partners, exclude their neighbours, and repeat. Only the existence of a matching is tested here.

Besides $d+|A|\ge g$, the program requires, writing $d_X(v)$ for the degree in list $X$,

$$
\begin{aligned}
4g &\le d+wL,\\
d_K(v)+2(r-1)&\le |U_{\bar v}|,\\
g&\le L+|U_{\bar v}|+|A_{\bar v}|,\\
4g&\le d+\sum_{v\in W}\min(L,d_U(v)+d_A(v)).
\end{aligned}
$$

Here a subscript with a barred point selects the rows avoiding it. The first and last inequalities count incidences, with one outside incidence per triple. The second follows from $d_K(v)+d_T(v)\le |T|-2(r-1)$, then $T\subseteq U$. The third splits by membership of $v$.

## The exhaustive test

The [search](support.cpp) maintains $P\subseteq T\subseteq U$, $K\subseteq I\subseteq A$. The main proof's conflict split either discards a triple or puts it in $P$ and removes the incompatible internal rows. Isolated triples are removed and the branch closes if a forced triple is lost.

When every possible triple meets every possible internal row, count the components of the disjointness graph on $U$.

* **Fewer than $r$.** Deleting triples might increase the count. Branch on deleting or forcing an undecided triple. Reject only if there are no undecided triples left or a necessary condition fails.
* **At least $r$.** Leave $U$ as an upper estimate. If a triple meets every member of $U$ and $A$, it covers the entire family, closing the branch. For this test it suffices to search triples meeting $K$ inside $W$. A cover of size three must have all its points in $W$. Whenever two possible internal rows are disjoint, branch on deleting one or the other. Any remaining case is counted conservatively as a survivor.

The search tests the following seven exclusions. A zero in the last column suffices. The nine-point test ignores $w\ge9$ because $x$ lies outside $W$.

| Support | Minimum edges | Calls to the main search | Survivors |
|---|---:|---:|---:|
| Exactly 9 | 42 | 141,684,892 | 0 |
| At least 10 | 43 | 94,061,069 | 0 |
| At least 11 | 42 | 61,019,799 | 0 |
| At least 12 | 40 | 56,144,279 | 0 |
| At least 13 | 38 | 55,676,275 | 0 |
| At least 14 | 36 | 103,682,560 | 0 |
| At least 17 | 1 | 13,305 | 0 |

## Reproduction and limits

Run `python3 -I -B verify.py` from the repository root. The [record](results.json) includes the seven exclusions and ten positive controls. In each positive control the search must accept the kernel extracted from an example at its own threshold. Existence is checked by directly verifying the example itself. The proof of the table does not require counting isomorphism types.

The upper bound of sixteen on the size of the support was already known. See Hanson and Toft, *On the maximum number of vertices in n-uniform cliques*, Ars Combinatoria **16A** (1983), 205–216, as cited by [Majumder, p. 3](https://arxiv.org/pdf/1402.7158#page=3). One can extend a family to a maximal one on the same support. Any edge introducing a new point would have to meet the old family in a cover of at most three points, which is impossible. The last line of the computation also checks the bound directly.

These computations are external to Lean. See the [overview](README.md) for the scope of the checks, related work and the role of AI. We make no claim of priority for the table.
