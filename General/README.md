# Selecting negative real quartets for every $k\ge 2$

**Published for review.** This work has not yet been reviewed by a qualified human.

[Theorem and proof (PDF)](Theorem.pdf) · [LaTeX source](Theorem.tex) · [Lean source](Quartets.lean) · [Reference run](Verification.log)

[Theorem 1.1](Theorem.pdf) concerns a family of complex unitaries with a prescribed **exact** support. A square consists of two distinct rows and two distinct columns with all four entries nonzero. Each row pair and each column pair is unordered. A hit requires

$$\overline{U_{ri}} U_{rj} U_{si} \overline{U_{sj}} \in \mathbb R_{<0}.$$

Thus its imaginary part must be zero. A list is a set of supported squares fixed before the matrix is known. It must contain a hit for every realization. In order $4k-1$ the constructed pattern has shortest lists of size $k$, exactly $(4k-2)^k$ of those lists, and a sharp minimum of $4k-2$ simultaneous hits.

## Check the proof

Use a POSIX shell, Git and [elan](https://github.com/leanprover/elan). Start inside the **General** directory in the repository or the extracted ZIP. Network access is needed the first time to obtain the pinned toolchain, packages and compiled imports. Check the files before building.

```sh
shasum -a 256 -c SHA256SUMS
lean --version
lake --no-cache exe cache get $(sed -n 's/^import //p' Quartets.lean)
sh check.sh
```

On systems with GNU coreutils, `sha256sum -c SHA256SUMS` performs the same file check. The [toolchain](lean-toolchain) pins Lean 4.26.0. The [manifest](lake-manifest.json) locks all nine dependencies, including Mathlib at `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`. Use the pinned versions when reproducing the run.

[check.sh](check.sh) builds the project, compiles [Inspect.lean](Inspect.lean) with warnings treated as errors, and runs [Replay.lean](Replay.lean). A successful check ends with `PASS: kernel replay, required declarations and axiom audit`. The recorded build replayed 290 constants, including 210 theorem declarations counting generated auxiliaries.

To compile the main file separately with warnings treated as errors, run the following from this directory after the dependencies are available.

```sh
lake env lean -t 0 -DwarningAsError=true -o Quartets.olean Quartets.lean
lake env lean --run Replay.lean Quartets.olean
```

## Read the formal statement

The inputs to [Quartet.general](Quartets.lean#L1302) are a natural number $k$ and a proof of $2\le k$. Existence of exact realizations and the sharp bounds are conclusions. [Quartet.realizes_iff](Quartets.lean#L1244) links the row Gram condition to Mathlib's complex unitary group.

Both index types are `(G × Bool) ⊕ D` with `G = Fin k` and `D = Fin (2*k-1)`. The Boolean values identify $a,b$ on rows and $p,q$ on columns. The other summand denotes bottom rows or core columns. Lean starts at zero and puts tail columns first. The PDF puts the core first. The inspection file checks both permutations and all 49 support bits at order seven, along with specializations to orders seven and eleven.

| Argument | Source in the Quartet namespace |
|---|---|
| Exact support and sign | [Mask, Realizes and Hit](Quartets.lean#L75) |
| Orthogonal subspaces and forced groups | [some_line](Quartets.lean#L242), [primary](Quartets.lean#L281), [secondary](Quartets.lean#L490) |
| Complex rotations and persistence | [phase_test](Quartets.lean#L380), [stuck_forced](Quartets.lean#L608) |
| Simultaneous avoidance and realization | [open_dense](Quartets.lean#L849), [isolate](Quartets.lean#L983) |
| Guarantee and counts | [covers_iff](Quartets.lean#L1092), [lists_count](Quartets.lean#L1115), [hits_min](Quartets.lean#L1138) |
| Optimal probability for a single random choice | [maximin](Quartets.lean#L1188) |
| Selection using at most $3(k-1)$ exact squared moduli | [observation_bound](Quartets.lean#L1379) |

**Proposition 3.3.** The written proof and Lean both use two-coordinate complex rotations. The rotations preserve the top rows' entire tail block. A local minor test restricts which hits can persist. Within each prescribed set of dependent row pairs, a finite intersection of relatively open dense sets removes every additional hit simultaneously. The rotation proof is given in full on pages 3 and 4 of the PDF.

## What the check establishes

The replay checks the compiled local declarations with Lean's own kernel against the pinned imports. It rejects local axioms, unsafe or partial declarations, missing required theorems and any transitive axiom dependency outside `propext`, `Classical.choice` and `Quot.sound`. The trusted base includes Lean and its imported library. The replay uses the same kernel as the original build.

The declarations concern this family and exact comparisons. Please check that their definitions capture the intended mathematics. A shorter guaranteeing list for this family or a realization missing one hit in every group would contradict the theorem.

To typeset the accompanying proof with TeX Live and the newtx fonts, run `latexmk -pdf Theorem.tex`.

## AI disclosure

Benjamin A. Soldate initiated the underlying graph investigation, directed the research and requested verification. OpenAI ChatGPT and Codex formulated the selection problem, developed the constructions and proofs, wrote the Lean formalization, and prepared the accompanying text and code. Codex developed the complex rotation argument. The verification log records machine checks of the formal statements. Independent mathematical feedback is welcome in the [public issue tracker](https://github.com/BenBass91/seven-quartets/issues).
