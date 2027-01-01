# Joint realizations of colour quotas and linear thresholds for one-subdivisions

[中文成果说明](README.zh-CN.md) · [Paper and proofs](PAPER.md) · [Lean proof map](CLAIMS.md) · [Literature review](PRIORITY.md) · [Verification summary](verification/summary.txt) · [Full log](verification/check.txt)

Two colourings of the same complete graph with the same prescribed colour counts impose complementary constraints on any target forced by those counts. Together the constraints give a **five-label test**. Four labels do not suffice for this structural implication.

For one-subdivisions of loopless multigraphs with an edge and multiplicity at least three on each adjacent pair, the threshold grows linearly exactly when the base is nonbipartite. The theorem below also allows certain pairs of multiplicity two.

[Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2) prescribe the exact number of edges in each labelled colour class of a complete graph. For fixed $H$, $g(H,k)$ is the least start after which at every order every legal vector admits some realization avoiding rainbow $H$. Zero entries and additional host edges are allowed. An absent start has value infinity.

## Results

1. [A realization at every order $n\ge8k$](Rainbow/Sync.lean#L52) puts all vertices in one order with two types, A and B. An edge takes the earlier endpoint's primary label except that B–B edges use its secondary label. Opposite rows share a primary colour. This makes it possible to sort column cuts after paying for the internal edges.
2. [Two realizations](Rainbow/JointRoot.lean#L39) of the same vector give independent restrictions on a forced target. The new realization bounds distinct witnesses at the first vertex of a same-type set. The other supplies a partition into two forests with binary rows. The conflict graph on the columns can be coloured with two plus three labels, improving the [earlier seven](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86). Failure of this five-label condition implies $g(H,k)\le8k$ and linear order.
3. [A 109-vertex graph of degeneracy two](Rainbow/Sharp.lean#L388) passes both tests but cannot be represented with four labels even if the partition can change. This is sharpness for the tests. We do not know the best label cap for all targets with superlinear thresholds.
4. [One set of marked vertices](Rainbow/Unification.lean#L40) works on every cyclic induced subgraph. The new test recovers the earlier saturation and triangle-free density obstructions. [A three-hub construction](Rainbow/Unification.lean#L99) separates it from their joint use with the former endpoint count.
5. [Exact test on multigraphs](Rainbow/Lift.lean#L143). For a one-subdivision the joint test asks whether one can partition and order the original vertices with same-type forward multiplicity at most one on A and two on B. Failure implies linear growth, for example on the one-subdivision of a six-clique. [Pairwise short-route constraints](Rainbow/RoutesTest.lean#L68) work on arbitrary graphs and include an obstruction at a shared vertex.

![Sharpness of the structural implication](sharp.svg)

## A two-way threshold theorem

Let $F$ be a finite loopless multigraph with an edge. Subdivide every edge once, preserving separate midpoints for parallel edges. Suppose every positive pair has multiplicity at least three. More generally, a double pair $xy$ is permitted when some pair $uv$ has multiplicity at least two and both $xu$ and $yv$ have multiplicity at least three.

| Base $F$ | Threshold of the one-subdivision |
|---|---|
| Nonbipartite | $\Theta_F(k)$, with $8k$ an admissible start for each positive $k$ |
| Bipartite | Superlinear with lower bound $\Omega_F(k^{4/3})$. The order is exactly $k^{4/3}$ if some nonempty set of $v$ vertices supports at least $2v$ edges counted with multiplicity |

[Least-start equivalences](Rainbow/Threshold.lean#L109) · [More general sufficient conditions](Rainbow/RoutesTest.lean#L165) · [Separate chromatic tests](Rainbow/Double.lean#L182). The bipartite forcing estimate and the dense upper bound are inherited. In the linear direction it already suffices that the pairs of multiplicity at least three form a nonbipartite graph, with no assumptions on the other pairs.

The full degeneracy-two problem remains open here. We have no general forcing converse to the joint test and no exact order for the ordinary one-subdivision of $K_5$. No claim of priority, first formalization or peer review is made.

## Verification

Use Lean 4.19.0 as pinned, Git and Python 3.10 or newer. For a fresh checkout with Elan and working access to the mathlib cache, run

```sh
lake exe cache get
python verify.py
```

With an existing cache containing the nine repositories at the exact revisions in [lake-manifest.json](lake-manifest.json), run

```sh
python verify.py --packages PATH_TO_PACKAGES
```

The [driver](verify.py) checks the Lean release and dependency revisions and rejects modified tracked dependency files. It rebuilds all project modules with one Lean thread and warnings treated as errors into a fresh temporary directory. [Audit.lean](Audit.lean) checks and prints public named declarations and audits the transitive axioms of the entire project. [Replay.lean](Replay.lean) resubmits all project constants to the kernel in a base environment containing only external imports. It rejects unsafe or partial declarations, project axioms and nonidentical duplicate declarations. The base environment, Lean kernel and the external dependencies are trusted. The script does not rebuild all of mathlib from source.

[Recorded run](verification/check.txt) covers 77 modules and 287 public named theorem and lemma commands. There are 1,338 distinct declarations, including 1,060 theorem declarations. The repeated equation theorem Rainbow.Cuts.spend.eq_1 has identical type and proof. The transitive axiom union consists of propext, Classical.choice and Quot.sound. SHA-256 digests of verification inputs follow the replay. The optional --record flag writes the log only after success.

## Experiments

```sh
python construct.py
python construct.py --quotas 10 30 260 --matrix
python diagnose.py
python diagnose.py --base prism.json
```

[construct.py](construct.py) prints the ordered list of triples (type, primary, secondary) for an input vector. Colours are numbered from zero. It checks every edge count directly. Its default run checks [1,572 vectors](verification/construct.txt), including all two-colour histograms at 16 and 17 vertices.

[diagnose.py](diagnose.py) takes a JSON object with a vertex count and a list of triples [first endpoint, second endpoint, multiplicity], one entry per unordered pair, numbered from zero. See [prism.json](prism.json). The --base mode treats the input as a multigraph before subdivision. The --target mode takes a simple graph directly. Both modes enumerate partitions and are intended for small inputs. An undecided result records the limit of the implemented tests. The [example transcript](verification/examples.txt) is exploratory. Neither script supplies any premises to Lean.

QingCaiA · 13 December 2026. OpenAI Codex contributed to the research, proofs, implementation, checks and writing. Code [MIT](LICENSE), paper and explanations [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Sources and notices](NOTICE.md).
