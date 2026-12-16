# Proposition 3.3 · Verification record

[Paper, pp. 3–4](../Theorem.pdf) · [Original proof](../Quartets.lean#L822) · [Additional Lean checks](lean/RankAudit.lean) · [Reproduce the checks](Reproduce.md)

Can a unitary matrix lose all extra negative real quartets under an arbitrarily small change while an entire block remains fixed? For the family in the [paper](../Theorem.tex), the formal answer is yes. The hypothesis is **exact support**. A hit requires a **zero imaginary part** and a **strictly negative real part**.

**Unverified alternative.** The [proposed Haar argument](unverified/) and its almost-sure claim have no formal verification or independent human review. None of the checks below evaluates that argument. Relative openness and density alone do not imply probability one.

## What the formal checks establish

| Claim | Where to inspect it |
| --- | --- |
| The paper’s support, core proportionality, quartet sign and two marked families agree with the formal definitions. | [Bridge.lean](Bridge.lean) |
| The row and column label maps are bijections for general k. The block-by-block mask matches, and the complex span has dimension one exactly when the two core rows are proportional, given a nonzero first row. | [supportMatch and rank_iff](lean/RankAudit.lean#L38) |
| For every k ≥ 2 and every nonempty set of dependent pairs, the exact hit set is attained. It occurs on a relatively open dense subset of the corresponding realization space. | [rank33](lean/RankAudit.lean#L89) |
| Starting with any such realization, fix every entry of its top-tail block. The same exact hit set occurs on a relatively open dense subset of this smaller space. | [fixedFiber](lean/RankAudit.lean#L100) |

The two additional Lean files import the original proof. They check the translation of the claims into mathematical definitions. The formalization uses labelled sums for rows and columns, with tail columns first. The paper orders the core first. In the fixed block, only intersections of **top rows and tail columns** stay fixed. Bottom entries in tail columns may change.

## Machine checks

- **Lean 4.26.0** rebuilt the local sources. The [kernel replay](evidence/formal/kernel.log) reports 290 local constants. The imported libraries form part of this check’s trusted base.
- **Nanoda**, an external Rust checker, accepted [16 named theorems](lean/checker.json) and their dependencies, [29,196 declarations in total](evidence/formal/nanoda.log). Inspect the [types and three allowed axioms](evidence/formal/checked-statements.txt). A [deliberately invalid proof](evidence/formal/negative-control.log) was rejected. This check depends on faithful export.
- **Lean4Lean** crashed in the [stock run](evidence/stock-checker/status.txt). A supplementary run succeeded with a [local patch](lean/cleanup.patch) that omits two memory-release calls after replay. This modification applies only to Lean4Lean. The Nanoda run used unmodified sources.

## Exact examples

For every nonempty choice of dependent pairs at orders 7, 11, 15, 19 and 23, the [experiment](exact/stress.py) constructs one real matrix and a nearby complex matrix with the same block. Across [119 pairs](evidence/stress.csv), it checks 2,168,725 supported rectangle positions before and after the change. All 6,256 required occurrences survived. All 1,038,487 additional occurrences disappeared. These are finite examples of the theorem.

For one order-seven example, a tolerance of 10⁻¹² reports **98 hits** where exact arithmetic finds **six**. The [control program](exact/controls.py) reproduces the 92 false positives. A [separate enumeration](exact/printed.py) checks the printed integer matrices, Gram diagonals and order-seven counts against the [short note’s source](../../Seven.tex).

## Scope and provenance

The audit uses [v1.0.0](https://github.com/BenBass91/seven-quartets/tree/94a0cdf5e35540c0782745e3646acb527342f244) and the [first audit commit](https://github.com/BenBass91/seven-quartets/tree/f81908905fc185f77dd78cde8597858a9dbb9f5f/General/Audit). The original [Linux replay](Linux-replay.txt), [bridge output](Bridge-output.txt) and [order-seven output](Order-seven.txt) remain available.

Benjamin A. Soldate initiated and directed the research. ChatGPT and Codex developed the mathematics, formalization and additional checks. Machine checking addresses the formal claims. Human mathematical assessment, novelty and the scope of any applications remain open.
