# The bound and its equality cases

[Overview](README.md) · [Exact support sizes](support.md) · [Search output](results.json)

**Theorem.** Let $F$ be an intersecting family of distinct four-element sets with covering number four. Then $|F|\le 42$. Up to relabelling the union of the sets, equality holds for precisely the two known families on ten points.

A cover meets every member of $F$. Since each member is itself a cover, the covering condition says that every triple of points misses at least one member. We call the members edges and refer to their union as the support. The upper bound answers the question in [2]. The proof and equality classification use a finite computation.

## 1. Why 42 can be attained

Use the cyclic construction in [1]. Take three disjoint triples $A_0,A_1,A_2$, with a marked pair $P_i$ in each. For every $i$, form the two edges consisting of $A_i$ and one point of $P_{i+1}$, with indices modulo three. Call these six edges the base.

The base is intersecting. Any set missing $A_i$ must contain all of $P_{i+1}$ to cover the two edges based at $A_i$. No pair covers the base. Among the original nine points, the triples that cover it are exactly the following.

- Choose one point in each block. This gives 27 triples.
- Omit one block $A_i$, take $P_{i+1}$ and choose one point of $A_{i+2}$. This gives nine more triples.

Adjoin **the same tenth point** to each of these 36 triples. All resulting edges meet the base, and all meet each other. A covering triple containing the tenth point would leave only two points for the base. A covering triple in the nine original points must be among the 36 listed above. Each leaves a point free in every block, so a disjoint triple of the first kind supplies an edge it misses. This proves sharpness once the upper bound is established.

## 2. A reduction using one point

The family is finite even if the ambient set is infinite. Starting with the empty set, choose an edge disjoint from the current set of fewer than four points and branch by adjoining one of the four points of that edge. Every edge containing the current set contains at least one child because the family is intersecting. Thus every edge occurs at depth four, giving at most $4^4$ edges.

Choose a point $x$ of maximum degree. Some edges avoid $x$, and no pair covers all of those edges. Otherwise the pair together with $x$ would cover $F$. Choose an inclusion-minimal subfamily $K$ of the edges avoiding $x$ that has no cover of size at most two. Call $K$ a kernel. Write $W$ for its support and $w$ for the size of $W$.

Every edge meets every row of $K$, so at least three of its points lie in $W$. Write $I$ for the internal edges, contained entirely in $W$. Each remaining edge consists of a triple $t$ in $W$ and one exterior point $y$. Write $T$ for the set of these triples.

**A triple determines its exterior point.** There is an edge missing $t$. To meet every edge formed from $t$, this edge must contain every exterior point used with $t$. It has room for only one. Its own triple gives a disjoint partner for $t$ in $T$. Two disjoint triples of $T$ must therefore carry the same exterior point.

It follows that $m=|F|=|T|+|I|$. The degree of any point is at most the degree of $x$, which is at most $|T|$ since $x$ lies outside $W$.

## 3. Generating every kernel

Start with one four-set. At each step choose any pair meeting all current rows, allowing repetition. If none exists, report the current family. Otherwise try every new four-set missing the pair and meeting every row. Enumerate its nonempty subset of old points, filling any remaining positions with distinct fresh points. Retain the extension only if each row has a witness of at most two points missing that row and meeting every other row.

**Completeness.** For any partial copy of a target kernel, minimality supplies the required witnesses by restricting its deletion witnesses to the current support. As soon as there are two rows these restrictions are nonempty, and a singleton can be repeated. Some row of the target misses the chosen covering pair, so an extension in the target is always among the possibilities. A terminal partial copy must be the whole target by minimality. [The generator](kernels.py) merges only families with identical complete lists of rows after a permutation of their points. This preserves a copy of every target.

**Termination.** Use the set-pairs argument of Bollobás [4]. For each row $E$ choose a witness $B_E$. In a uniformly random ordering of all current points the probability that every point of $E$ precedes every point of $B_E$ is

$$
\binom{4+|B_E|}{4}^{-1}\ge \frac{1}{15}.
$$

These events are pairwise disjoint. For different rows $E,D$, a point in $E\cap B_D$ and a point in $D\cap B_E$ would have to occur in opposite orders. Hence there are at most 15 rows at every retained step.

The generator returns 6,782 terminal families. The [driver](verify.py) independently checks the row sizes, pairwise intersections, absence of a two-point cover and the deletion witnesses of each terminal family.

## 4. Excluding 43

Let $U$ contain the possible triples and $A$ the possible internal edges. Initially these are all triples and four-sets in $W$ meeting every row of $K$. Write $U_{\bar v}$ and $A_{\bar v}$ for the sublists avoiding $v$. As long as $T\subseteq U$ and $I\subseteq A$, the following bounds hold.

$$
\begin{aligned}
m &\le |U|+|A|,\\
4m &\le (w+1)|U|,\\
m &\le |U|+|U_{\bar v}|+|A_{\bar v}| \qquad (v\in W).
\end{aligned}
$$

The first follows from the count of edges. For the second, count incidences inside $W$ using the degree bound, and count exactly one outside incidence per triple of $T$. For the third, separate edges containing $v$ from those avoiding it.

For a threshold $g$, the [search](upper.cpp) does the following.

1. Delete triples with no disjoint partner in $U$. Close the branch if a bound excludes $m\ge g$.
2. Choose a triple $t$ in $U$ disjoint from some member of $A$. If there is none, report a surviving leaf.
3. In one branch remove $t$ from $U$. In the other retain only the members of $A$ meeting $t$.

Each branch shortens at least one list. A true family of size at least $g$ survives in the first branch if $t$ is absent from $T$, and in the second if $t$ belongs to $T$. Deleting isolated triples is safe by Section 2.

| Threshold | Kernels | Recursive calls | Surviving leaves |
|---:|---:|---:|---:|
| 43 | 6,782 | 149,831,064 | 0 |
| 42 | 6,782 | 242,782,582 | 16 |

The first row proves the upper bound, subject to the finite computation. The second row is used for classification.

## 5. Identifying the equality cases

At every surviving leaf for 42, the computation finds $w=9$ and $|U|+|A|=42$. Any realizing family must therefore use every option in both lists. Join disjoint triples in $U$. The graph is connected in every case. Section 2 then forces a single common exterior point, so all ten points and all 42 edges are determined up to relabelling.

The second model in [3] can be described using four disjoint blocks $B,C,D,H$ of sizes 2, 3, 3 and 2, respectively. Take the union of $B$ and $H$, the two edges formed from $D$ and one point of $B$, and for each pair in $C$ add the following 13 edges. Adjoin all of $B$ to the pair, or adjoin one point of $B\cup H$ and one point of $D$. This gives $3+3\cdot13=42$ edges.

The driver checks the defining conditions on both models and on every leaf. It tries every bijection preserving point degrees and compares the complete edge sets. The different maximum degrees distinguish the models. The [output](results.json) records one bijection per leaf, mapping point $i$ to entry $i$ of `one_map`, starting at zero.

| Model | Maximum degree | Leaves | Automorphisms | Labelled copies |
|---|---:|---:|---:|---:|
| Cyclic | 36 | 1 | 24 | 151,200 |
| Second | 26 | 15 | 144 | 25,200 |

The counts of leaves depend on the search. There are exactly two isomorphism types. The orbit sizes on a fixed set of ten labelled points give $10!/24+10!/144=176{,}400$ families in total. The labelled count was already reported in [5] when we recomputed it.

## Verification boundary

[FourTraces](lean/FourTraces.lean) and [FourConflict](lean/FourConflict.lean) check the finite-family reduction, abstract generation and soundness of the search rules. The last theorem, `Nano.Four.upper_of_closed_outputs`, has a premise requiring the concrete trees to close. Sections 3–5 use Python and C++ for the finite enumeration, its representation up to relabelling, the closure checks and the isomorphisms. See the [reproduction instructions](README.md#reproduce-the-results).

## References

1. [*Uniform intersecting families with covering number four*](https://doi.org/10.1016/0097-3165(95)90020-9). Journal of Combinatorial Theory, Series A **71** (1995), 127–145. Example 1 and Remark 1.
2. [*Covers in uniform intersecting families and a counterexample to a conjecture of Lovász*](https://doi.org/10.1006/jcta.1996.0035). Journal of Combinatorial Theory, Series A **74** (1996), 33–42. Problem 1 asks about the maximum on p. 39.
3. [*A note on a series of families constructed over the Cyclic graph*](https://doi.org/10.1016/j.jcta.2018.02.001). Journal of Combinatorial Theory, Series A **157** (2018), 41–48. Examples 1.3 and 1.4.
4. [Bollobás's two families theorem](https://yufeizhao.com/pm/1.pdf#page=9), in Yufei Zhao, *Probabilistic Methods in Combinatorics*.
5. S1277, *The order-four Erdős–Lovász maximum is 42* and *Equality in the order-four Erdős–Lovász maximum*. Entry 859 in the Astra 6.3 collection maintained by Adrián Vázquez Velasco. GitHub repository `aadrianvv/kiwi-math-slopdrop`, revision `b030974a84e5cad39b7a5ba1c3996634f488f03e`, file `review/reports/s1277.md`. Accessed on 23 December 2026. The revision was unavailable at its original URL on 28 December 2026. That proof uses a two-point reduction. Our proof uses a maximum-degree point.
