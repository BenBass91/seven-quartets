# Selecting negative real quartets in unitary matrices

**Published for review.** This work has not yet been reviewed by a qualified human.

Can a unitary's zero pattern force an exact phase opposition somewhere, while every individual location remains avoidable? **How many locations must we choose in advance to guarantee finding one?**

[Seven-by-seven example](Seven.pdf) · [General theorem and proof](General/Theorem.pdf) · [Run the Lean verification](General/README.md) · [Download v1.0.0](https://github.com/BenBass91/seven-quartets/releases/tag/v1.0.0)

## The general theorem

For each integer $k\ge 2$, there is a connected zero pattern of order $4k-1$ with exactly $k$ disjoint groups of marked rectangles. Every complex unitary with exactly that pattern has a strictly negative real quartet at **every** rectangle of at least one group. Each group occurs as the entire set of hits in some realization.

A fixed list of supported rectangles therefore guarantees a hit exactly when it meets all $k$ groups.

| Parameter | General formula | Order 7 | Order 11 |
|---|---:|---:|---:|
| Shortest guaranteeing list | $k$ | 2 | 3 |
| Minimum simultaneous hits | $4k-2$ | 6 | 10 |
| Number of shortest lists | $(4k-2)^k$ | 36 | 1,000 |

Page 3 of the [proof](General/Theorem.pdf) gives the complex rotations. Proposition 3.3 on page 4 uses them to remove all additional hits while keeping the tail block fixed. The main Lean declaration is [Quartet.general](General/Quartets.lean#L1302). See the [build and replay transcript](General/Verification.log).

## Start with order seven

[Two-page note](Seven.pdf) · [LaTeX source](Seven.tex) · [Integer data](witnesses.txt) · [Exact checker](check.py)

The first page proves the separation using a dimension count and signs in a small integer matrix. The second gives a complex example and sharp counts.

Use the exact zero pattern below. A star means a required nonzero. The first three columns form the core.

```text
          1 2 3   p1 p2 q1 q2
     a1   * * *    *  .  .  .
     a2   * * *    .  *  .  .
     b1   * * *    *  .  *  .
     b2   * * *    .  *  .  *
     c1   * * *    *  *  *  *
     c2   * * *    *  *  *  *
     c3   * * *    *  *  *  *
```

For two distinct rows and two distinct columns, with all four corners present, call their rectangle a hit when

$$W_U(r,s;i,j)=\overline{U_{ri}}U_{rj}U_{si}\overline{U_{sj}}\in\mathbb R_{<0}.$$

The imaginary part must vanish. Rows and columns are labelled, with each pair taken unordered.

- **Two rectangles suffice.** For every realization, at least one of the rectangles on rows $(a_1,b_1)$ and columns $(1,p_1)$ or rows $(a_2,b_2)$ and columns $(1,p_2)$ is a hit.
- **No single rectangle suffices.** For each proposed rectangle there exists a realization in which its product is positive.
- **Sharp counts.** The minimum number of simultaneous hits is six. Exactly 36 two-element lists guarantee a hit.

## What to check

1. Do orthogonality and the three core columns force one of the two row pairs to be proportional on the core?
2. Can every supported rectangle be moved to a positive product in the real matrix on page 1 using only the stated symmetries?
3. In the general proof, does the local minor argument on page 3 cover the rotations needed for Proposition 3.3?
4. Does an earlier result imply the separation, even under another name?

For a mathematical objection, identify the step and give a counterexample or missing hypothesis if possible. For an earlier result, a title and theorem or page number would help. [Issue #1](https://github.com/BenBass91/seven-quartets/issues/1) concerns the original order-seven argument. Please open a separate issue for the general theorem.

## Reproduce the order-seven checks

From this folder with Python 3.10 or later, run

```sh
python3 -B check.py
```

The script uses only the standard library. It checks row norms, orthogonality, exact support and quartet signs with integer arithmetic. It verifies that the 72 relabellings of the real matrix have no hit in common. The two complex matrices each have 6 negative real, 7 positive real and 170 nonreal quartets on the 183 supported rectangles. Their disjoint hit sets leave 36 candidate pairs. The paper's dimension argument proves that those pairs suffice for every realization. Sampling examples alone could not establish that implication.

The Python checker concerns only the displayed example. The general Lean theorem specializes to its pattern. The short note's separate sign argument and the printed witness calculations are outside the Lean proof.

## AI disclosure

Benjamin A. Soldate initiated the underlying graph investigation, directed the research and requested verification. OpenAI ChatGPT and Codex formulated the selection problem, developed the constructions and proofs, wrote the Lean formalization, and prepared the accompanying text and code. Codex developed the complex rotation argument. The original oscillator project also received assistance from Claude. Gemini commentary concerned physical interpretations outside this release.

For context see [Severini and Szöllősi on combinatorial orthogonality](https://arxiv.org/abs/0709.3651) and [Larson, Lins and Mitchell on graphs of unitary matrices](https://math1um.github.io/Research/r18.pdf#page=7).
