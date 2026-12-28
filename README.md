# Intersecting 4-sets with covering number four

**Diego Roldan** · Nanø Labs Research

*Proposed computer-assisted proof · Awaiting independent review*

How many distinct four-element sets can we choose if every two intersect, yet no three points together meet every set?

We obtain a maximum of **42**. Up to renaming the points, exactly **two families** attain it. Both use ten points. The two examples were known. The argument here rules out any family of size 43 or more and checks that every family of size 42 has one of those two forms.

[Main proof and equality cases](proof.md) · [Exact support sizes](support.md) · [Reproducible output](results.json)

## The idea

Choose a point that occurs most often. Among the sets avoiding it, keep a minimal collection that no pair of points covers. Every set in the original family must contain at least three points from this smaller collection. The key is that whenever a set has a fourth point outside the collection, the three inside points determine it uniquely.

This reduces the search to 6,782 small families, called kernels. At threshold 43 the search leaves no candidates. At threshold 42 it leaves 16 cases, which reduce to the two known examples after relabelling.

## Related work and manuscript history

The question about the maximum appears in [Problem 1, p. 39 (1996)](https://doi.org/10.1006/jcta.1996.0035). An earlier draft containing the upper bound and the classification of equality cases was shared privately on 21 December 2026.

[S1277 in the collection maintained by Adrián Vázquez Velasco](proof.md#references) reports the same maximum and classification using a different reduction based on two points. We checked the cited version on 23 December 2026. We make no claim of priority.

## What changes if every point must occur?

The [appendix](support.md) treats the size of the union as an exact constraint. With ten points the maximum is 42. Requiring an eleventh point to occur reduces it to 41. The maximum drops to 39 with twelve points and 37 with thirteen.

| Points used | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum number of sets | 35 | 35 | 41 | 42 | 41 | 39 | 37 | 35 | 35 | 35 |

## Reproduce the results

Use Python 3.9 or later and a C++17 compiler on macOS or Linux. The scripts use only the standard library. Run from the repository root with assertions enabled.

~~~sh
python3 -I -B verify.py > actual.json
diff -u results.json actual.json
~~~

The first command regenerates the catalogue and checks both the main proof and the appendix. The second should print nothing. To check just the maximum and equality cases, run `python3 -I -B verify.py --main-only`. Set `CXX` to a compiler executable if needed. The default is `c++`.

- [kernels.py](kernels.py) generates the catalogue from a single four-set.
- [upper.cpp](upper.cpp) runs the two searches. [verify.py](verify.py) checks the catalogue entries, identifies all equality cases and counts their symmetries.
- [support.cpp](support.cpp) tests the upper bounds for exact support. [witnesses.json](witnesses.json) supplies explicit examples for the lower bounds and positive controls.

## Scope of verification

[Lean 4 and Mathlib v4.37.1](lean/) check the mathematical reduction for finite families, the abstract generation argument and the rules for closing branches. The final Lean theorem assumes that the concrete search trees close. The enumeration, relabelling tests and exact-support calculations run outside Lean.

Diego Roldan initiated and directed this project. OpenAI Codex developed the mathematical arguments, wrote the programs and Lean proofs, ran the checks and drafted the exposition. Diego has not independently verified the mathematics. Corrections and references to earlier work are welcome.
