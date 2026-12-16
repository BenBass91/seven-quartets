# Proposition 3.3 correspondence check

This AI-assisted audit covers [v1.0.0](https://github.com/BenBass91/seven-quartets/tree/94a0cdf5e35540c0782745e3646acb527342f244). It imports the existing proof. Independent human review and the question of novelty remain open.

[Bridge.lean](Bridge.lean) restates the support in equation (1.1), proportionality of the two core rows, the strict negative-real test and both families in equation (1.2) of the [manuscript](../Theorem.pdf). It uses the project's index types and Mathlib's unitary group.

- `Audit.proposition33` proves existence and relative openness and density of the exact hit-set condition for every nonempty index set and every k ≥ 2.
- `Audit.fixedBlock` proves that every open neighborhood of a realization contains one with exactly the prescribed hits and the same entire top-tail block.

Two interpretation steps remain visible to the reader. Lean orders tail columns before core columns. Every core row is nonzero by exact support, so proportionality here is equivalent to a one-dimensional span.

## Reproduce from the repository root

Follow the [Lean setup instructions](../README.md) first.

```sh
python3 check.py
cd General
sh check.sh
lake env lean -DwarningAsError=true Audit/Bridge.lean
```

The Linux run passed the [order-seven checks](Order-seven.txt), [build and kernel replay](Linux-replay.txt) and [bridge checks](Bridge-output.txt). The replay uses Lean's own kernel on Quartets.lean. The separate bridge command elaborates both audit theorems and prints their axiom dependencies.
