# Unverified alternative argument

**[Read the unverified Haar argument (PDF)](Unverified-Haar.pdf)** · [Typst source](Unverified-Haar.typ)

This AI-generated draft proposes a second route to [Proposition 3.3](../../Theorem.pdf) and an additional probability statement. It has not been independently reviewed or formally checked. The Lean, Nanoda, Lean4Lean and finite checks in the [audit](../README.md) do not verify this text.

Start at a fixed exact realization. Apply independent Haar-distributed unitaries to the bottom rows and core columns, keeping the top-tail block fixed. The proposal claims the resulting matrix retains exact support and has only the forced hits almost surely under **this particular sampling law**. The formal result on relative openness and density does not establish that claim.

## Questions for a reviewer

1. For each unwanted rectangle that can hit on a given orbit, is its imaginary part nonzero somewhere on that same orbit, including at exceptional choices of the fixed block?
2. Can the analytic zero-set argument use the full group product before restricting to exact support?
3. Does transposition and relabelling cover every two-tail case without imposing transitivity on the space of completions?

The PDF was built with Typst 0.14 using IBM Plex Sans and Libertinus Serif. Run `typst compile Unverified-Haar.typ` in this directory. A file checksum covers its bytes only.
