# Formal part of the proof

The two Lean modules use Lean and Mathlib v4.37.1. With Elan installed, run the following from the root of the repository. The first run may download the toolchain, dependencies and compiled Mathlib cache.

~~~sh
cd lean
lake exe cache get
lake build
~~~

To inspect the individual declarations and their dependencies, run the following in the same directory.

~~~sh
lake env lean FourTraces.lean
lake env lean FourConflict.lean
~~~

- [FourTraces](FourTraces.lean) treats the reduction for a finite family. It includes the trace count, degree bounds, disjoint partners and sufficient conditions for equality to force a common exterior point.
- [FourConflict](FourConflict.lean) covers the abstract generation and branch rules. Its theorem `Nano.Four.upper_of_closed_outputs` derives the upper bound **assuming that the search closes for the generated kernels**.

Each module ends with axiom checks. The 27 declarations use only standard Lean axioms. The files do not establish that the specific computation ran correctly. The concrete catalogue, tree closures, equality classification and exact-support table are checked by the [separate computation](../README.md#reproduce-the-results).
