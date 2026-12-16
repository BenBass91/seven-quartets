# A forced negative quartet with no fixed location

**A request for independent mathematical review · 15 December 2026**

Can the locations of the zeros in a complex unitary force an exact phase opposition somewhere, while leaving every individual location avoidable?

[Read the two-page note](Seven.pdf) · [LaTeX source](Seven.tex) · [Integer data](witnesses.txt) · [Exact checker](check.py)

**Page 1 is the whole argument for the separation.** It uses a dimension count and signs in a small integer matrix. No software is needed. Page 2 uses a second, complex example to give sharper counts. A correction to either part is welcome.

## The claim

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
- **Optional stronger claim.** The minimum number of simultaneous hits is six. Exactly 36 two-element lists guarantee a hit.

## What to check

1. Do orthogonality and the three core columns force one of the two row pairs to be proportional on the core?
2. Can every supported rectangle be moved to a positive product in the real matrix on page 1 using only the stated symmetries?
3. Does an earlier result imply the separation, even under another name?

For a mathematical objection, identify the step and give a counterexample or missing hypothesis if possible. For an earlier result, a title and theorem or page number would help. Public comments in the repository's **Issues** tab are welcome.

## Optional reproduction

From this folder with Python 3.10 or later, run

```sh
python3 -B check.py
```

The script uses only the standard library. It checks row norms, orthogonality, exact support and quartet signs with integer arithmetic. It verifies that the 72 relabellings of the real matrix have no hit in common. The two complex matrices each have 6 negative real, 7 positive real and 170 nonreal quartets on the 183 supported rectangles. Their disjoint hit sets leave 36 candidate pairs. The paper's dimension argument proves that those pairs suffice for every realization. Sampling examples alone could not establish that implication.

The supplied data and checker concern just this example. There is no claim here that seven is minimal, that these results are new, or that a particular experiment has occurred. The new hand proof has not been formalized in Lean.

## Provenance

Benjamin A. Soldate initiated and directed the underlying graph investigation. OpenAI ChatGPT and Codex developed the selection problem, mathematical arguments and witnesses. Codex prepared this note, the new real example and the checker. The complex witness comes from the earlier project. The precursor oscillator work also received proof and writing assistance from Claude. Gemini commentary influenced the broader physical interpretation, which is outside this note. Independent human verification is being sought.

For context see [Severini and Szöllősi on combinatorial orthogonality](https://arxiv.org/abs/0709.3651) and [Larson, Lins and Mitchell on graphs of unitary matrices](https://math1um.github.io/Research/r18.pdf#page=7).
