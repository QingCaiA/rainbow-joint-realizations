# Credits and licensing

QingCaiA, *Prescribed colour classes and a common order for endpoint colours*. Research preprint, 13 December 2026. [Project](https://github.com/QingCaiA/rainbow-joint-realizations).

OpenAI Codex contributed to mathematical research, proof design, Lean formalization, implementation, experiments, checking, literature comparisons and drafting. No peer review or priority certification is implied.

© 2026 QingCaiA. The software, Lean sources, scripts and configuration use the [MIT licence](LICENSE). The paper, explanatory text, figure and reports use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Please give credit, link the licence and indicate changes.

## Proof source provenance

All incorporated proof sources have the same copyright holder and MIT licence. The full original permission and disclaimer appear in LICENSE. The project contains the proof dependencies needed to check the new results independently. Results from those dependencies are credited to the earlier work. Two direct sources are used.

### [rainbow-quota-obstructions, 4ba8943](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86)

See the [source notice and its earlier attributions](https://github.com/QingCaiA/rainbow-quota-obstructions/blob/4ba894334073863bfe1d67983500446f28618f86/NOTICE.md). The following 56 modules under Rainbow are unchanged.

Absorb, Allocation, Allowances, AnyBudget, Axis, Basic, Budget, Bundle, Charges, Counts, Crossing, Dichotomy, Erasure, Estimate, Extraction, FanBudget, Fence, Forcing, Frame, Gauge, Graph, Holes, Incidence, LinearLower, Moment, Orders, Outside, PackingLaw, Paint, PaintRows, Paired, Payments, Profile, Realize, Rectangle, Rich, Rows, RowShares, Shield, Simultaneous, SpineDegree, Spines, Stack, Subdivide, Template, Tips, Transfer, Unequal, Upper, UpperCuts, UpperGrowth, UpperPlan, UpperPotential, UpperSizes, UpperSplit and Weighted.

The toolchain file, Lake files, verify.py and Replay.lean are retained. Audit.lean retains the audit logic with a regenerated inventory. The root imports were regenerated. In the new files, Model retains tally from Converse. Five adapts the palette union and complement arguments of Incidence and Extraction. JointRoot adapts the least-start argument of Extraction. Double uses the deletion scheme of Incidence. Triple adapts the bipartite double-cover argument from Dichotomy, using only the forcing estimate for the lower bound. Threshold adapts the proof from Degree to two parallel indices and uses a four-cycle argument as in Pinning. Sharp uses the leaf-removal argument of Frame and the private-triangle strategy of Pinning. Petals shares the private-triangle construction. The payment code uses the old two-colour assignment and transport conventions. The constant-mark comparison uses the variable marking idea of Family.

### [rainbow-defect, b2be428](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3)

See the [source notice and earlier attributions](https://github.com/QingCaiA/rainbow-defect/blob/b2be428c3744b266f1b0236a9518311f728040b3/NOTICE.md). Git attributes preserve the audited Lean source bytes. ClearDefs and Clearing are retained with line endings normalized. Saturation additionally includes the count and insertion lemma from its upstream Graph file. Deficit retains the earlier numerical estimates and adds uniform_account using the earlier reserve argument. Unification relates these interfaces to the common-order condition. The two upstream Graph files use the same mathematical notion of copy. The combined library uses one copy definition from the first source.

All papers, scripts and explanatory materials for the new results were prepared for this project. The paper restates earlier inputs with attribution and new explanations. The repository excludes build trees and external dependency sources.

## External dependencies

[Lean 4.19.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) retains its [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES). The nine external package revisions are in [lake-manifest.json](lake-manifest.json). Their licences stay with their repositories.

| Dependency | License at the version used |
|---|---|
| Lean 4.19.0 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) |
| mathlib | [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache 2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache 2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache 2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache 2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache 2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache 2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache 2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
