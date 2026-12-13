# The Sidon decomposition problem

For a compact Hausdorff abelian group $H$, a set of nontrivial characters of $H$ is Sidon if and only if it is a finite union of quasi-independent sets. This project proves both directions in Lean, including the analytic steps.

The case of the integers follows by taking $H$ to be the circle. Under the usual identification of its dual with $\mathbb Z$, the character $t \mapsto e^{2\pi i n t}$ corresponds to $n$. The formal statement uses the full character group, so this specialization requires no hypothesis on the growth of the integers in the set.

## Reading the statements

[Challenge.lean](Challenge.lean) imports only Mathlib. Its three theorem statements have corresponding proofs in [Solution.lean](Solution.lean). The solution imports the development in [Sidon](Sidon) and never imports the challenge. The three `sorry` stubs belong exclusively to the statement file.

| Lean declaration | Mathematical assertion |
| --- | --- |
| `Sidon.sidon_iff` | The analytic Sidon inequality is equivalent to a finite quasi-independent partition. |
| `Sidon.decomposition` | For each $S>0$ one number of parts works for every group and every set satisfying the Sidon inequality with constant $S$. |
| `Sidon.partition` | Fix $\delta>0$. If every finite $B\subseteq\Lambda$ contains a quasi-independent $Q$ with $|Q|\geq\delta|B|$, then $\Lambda$ has a partition into at most $K(\delta)$ quasi-independent sets. Here the ambient group is an arbitrary abelian group. |

Mathlib writes the group of characters multiplicatively. The type `Additive (PontryaginDual H)` uses addition for the same operation. Its zero is the trivial character. The predicate `AddDissociated` says that finite subsets with the same sum must coincide. A finite cover by such sets can be made disjoint by assigning each point to the first set containing it. Conversely the nonempty level sets of a map into `Fin K` form a partition with at most $K$ parts. Values of the map outside $\Lambda$ play no role.

For a finite trigonometric polynomial the norm attains its maximum by compactness. We express the Sidon bound by the existence of a point witnessing the inequality for each polynomial. The coefficients can be arbitrary complex numbers. They are given as a function on the dual and only the values on the finite set in the sum are used. The empty set is allowed.

## Proof

Start with the finite partition problem. If every assignment of vectors in $\{0,1\}^d$ fails, every assignment gives a nonzero signed relation on a set where the assignment is constant. Each coordinate then gives a linear equation. Once the signs and the other coordinates are fixed, the equation determines the entries on any quasi-independent subset of the support.

The difficulty is that the relation can depend on the assignment. We change the assignment on part of the support and repeat. Each point has its own sequence of independent vectors. Its level counts the number of times it has advanced in this sequence. The selection lemma gives a level at which the relations advancing that level have enough points in common with the random assignment we will count.

In independent repetitions we put the first vector read at the selected level of each point into a distinguished assignment. Reordering by first use preserves the uniform distribution. Summing the retained relations now leaves a sign at every point and a contribution from the other vectors. Two counts are needed for the latter contribution. One counts its coordinates, the other its representations using the fixed vectors. Taking the smaller bound and summing over the numbers of repetitions gives a contradiction for a dimension depending only on the density. Compactness passes the same partition bound to arbitrary sets.

The [analytic arguments](AnalyticArguments.md) explain how signed products give the required density and how two Riesz products prove the reverse implication. All of these steps are included in the development.

| Step | Principal sources |
| --- | --- |
| Fixed signed equations and weighted counting | [Count](Sidon/Count.lean), [Weights](Sidon/Weights.lean), [Record](Sidon/Record.lean), [Counting](Sidon/Counting.lean) |
| Selection of relations | [Process](Sidon/Process.lean), [Charge](Sidon/Charge.lean), [Selection](Sidon/Selection.lean), [History](Sidon/History.lean) |
| Independent repetitions | [Requests](Sidon/Requests.lean), [Average](Sidon/Average.lean), [Lower](Sidon/Lower.lean), [Normalize](Sidon/Normalize.lean) |
| Recovery of the signs and sums | [Coefficients](Sidon/Coefficients.lean), [Ordered](Sidon/Ordered.lean), [Equations](Sidon/Equations.lean), [Reports](Sidon/Reports.lean) |
| Counting at a fixed number of repetitions | [Frequency](Sidon/Frequency.lean), [Values](Sidon/Values.lean), [Uniform](Sidon/Uniform.lean), [Fixed](Sidon/Fixed.lean) |
| Geometric estimates and choice of dimension | [Upper](Sidon/Upper.lean), [Levels](Sidon/Levels.lean), [Tail](Sidon/Tail.lean), [Assemble](Sidon/Assemble.lean) |
| Arbitrary groups and infinite sets | [Partition](Sidon/Partition.lean), [Compact](Sidon/Compact.lean) |
| Sidon inequality implies proportional subsets | [Compression](Sidon/Compression.lean) through [Forward](Sidon/Forward.lean) |
| A finite union satisfies the Sidon inequality | [Haar](Sidon/Haar.lean) through [Union](Sidon/Union.lean) |

## Reproduction

Use the release in `lean-toolchain` and the dependency revisions in `lake-manifest.json`. With Elan installed, run the following from the project root.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Audit.lean
```

The challenge build reports its three statement stubs. Each solution theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. See [the verification record](Verification.md) for the comparison and second kernel check.

## Scope and provenance

The main source is Mark Lewko's December 2026 working manuscript *The Sidon Decomposition Problem*, Theorems 1.2 and 1.3. The finite proof adapts Sections 2–4 using a finite probability space, powers of sixteen for the repetition counts and a permutation proof for the reordered vectors. The formalization proves the analytic implications directly. It makes no claim about the sharp dependence on density, the quadratic bound in the Sidon constant or the examples in Sections 5–7.

Gilles Pisier's *Arithmetic characterizations of Sidon sets*, Bull. Amer. Math. Soc. (N.S.) **8** (1983), 87–89, gives the arithmetic context. Mark Lewko's [earlier paper](https://arxiv.org/abs/2606.06669) concerns groups of bounded torsion. The present partition theorem places no restriction on the exponent. The project uses Mathlib and contains the proof developed for this manuscript. No priority claim or independent survey of other formalizations is made.

Mark Lewko initiated and directed this project. OpenAI Codex developed the Lean proofs and the direct analytic arguments, ran the local checks and prepared this documentation. The manuscript was developed with AI assistance. No independent human verification is claimed. The source is licensed under [Apache-2.0](LICENSE).
