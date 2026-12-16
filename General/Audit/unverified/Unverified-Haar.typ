#import "style.typ": *
#show: body => journal(body,title:"Unverified Haar argument for Proposition 3.3",short:"UNVERIFIED DRAFT",foot:"UNVERIFIED   /   AI-generated argument   /   No formal or human validation")
#set text(size:12pt)
#set par(leading:0.59em)
= A Haar argument for Proposition 3.3
#call[*Unverified proof proposal.* Neither Lean nor Nanoda has checked this argument or the almost-sure claim. It uses the paper’s forced hits and symmetry, replacing the local minor calculation with a global change of orthonormal basis. Human review is pending.]
== Setup and claim
Use the #link(full)[paper’s notation and exact pattern (1.1)]. A hit is a strictly negative real quartet, with zero imaginary part. Here $d=2k-1>=3$. Write a realization with tail columns first, in blocks
$ U = mat(T,C;D,E), quad V(L,R) = mat(1,0;0,L) U mat(1,0;0,R), quad L,R in "U"(d). $
Here each $1$ denotes the identity of order $2k$. The top-tail block $T$ is fixed, so its defect determinants fix $I$. Fix one exact realization $U$. For independently Haar-distributed $L,R$, the claim is that $V$ almost surely has exact support and its only negative real quartets are the forced groups $cal(G)_g$ for $g in I$. The law here is a pushforward from two unitary groups, with $U$ held fixed.
== Why a single nonreal value suffices
The parameter space $"U"(d) times "U"(d)$ is a connected real-analytic manifold. Each required entry’s squared modulus is analytic and nonzero at the identity. All required entries therefore survive almost surely. The prescribed zeros lie in $T$ and never change.

Fix a supported rectangle outside the prescribed groups. If it never hits at an exact realization on this orbit, we are done for this rectangle. Otherwise start at such a hit, absorbing the two basis changes into $U$ by group translation. It suffices to exhibit *one* basis change for which its quartet is nonreal. Then $op("Im") W$ is a nontrivial real-analytic function on the full group product, so its zero set has Haar measure zero. The example showing nontriviality may have other entries equal to zero. Analyticity is used on the full parameter space, before restricting to exact support.

This step uses the #link("https://arxiv.org/abs/1512.07276")[analytic zero-set theorem] in coordinate charts. Connectedness gives analytic continuation. Haar measure has smooth positive density in charts, as one sees by translating a volume form on each compact group.
== Two core columns
Write $x,y$ for the rows restricted to the core, viewed as complex-linear forms on column vectors. If the rows are proportional there, the quartet on two core columns is positive at exact support. Thus at the chosen negative hit the two forms must be independent.

Choose a unit column $v$ outside the span of $x^*, y^*$ and outside both kernels. Such a choice exists since the union is finite and all three subspaces are proper. On $v^perp$ the restrictions of $x,y$ remain independent. A nontrivial vanishing combination would give a nonzero linear combination of $x^*,y^*$ parallel to $v$.
#pagebreak()
= Completing the argument
For the two-core case on page 1, the map $w arrow.r (x(w),y(w))$ from $v^perp$ onto $CC^2$ is surjective. Choose $w$ in that subspace with
$ x(w)= x(v), quad y(w) = upright(i) y(v). $
Use $v,frac(w,norm(w))$ as the two selected columns of $R$ and complete them to a unitary. The quartet now equals
$ W = -upright(i) frac(abs(x(v) y(v))^2,norm(w)^2) != 0. $

== One core column
With column $j$ in the tail held fixed, put $C_0 = U_(r j) overline(U_(s j)) != 0$. For independent core forms $x,y$ choose $v$ with $x(v)=1$ and $y(v)=upright(i)/C_0$. After normalization, using this as the chosen column of $R$ makes the quartet $frac(upright(i),norm(v)^2)$. Independence remains to be checked.
- *Two top rows.* Sharing a tail column requires the pair $a_g,b_g$ and $j=p_g$. Dependence would put the rectangle in a prescribed group.
- *One top and one bottom.* If the two core restrictions were proportional, choose $f!=g$. The core row of $a_f$ is orthogonal to the selected top core row, hence also to the bottom core row. Full-row orthogonality then gives $overline(alpha_f) U_(c_ell p_f)=0$, impossible at exact support.
- *Two bottom rows.* Transpose and relabel as below. The dual square has two core columns, already treated.

== Symmetry and two tail columns
Transposition with $a_g arrow.l.r q_g$, $b_g arrow.l.r p_g$ and $c_ell arrow.l.r ell$ preserves the pattern and the hit test. It exchanges the marked halves, fixes $I$, and exchanges the two allowed unitary actions up to transpose. In formulas, $(V(L,R))^or = "diag"(1,R^upright(T)) U^or "diag"(1,L^upright(T))$, because relabelling within the top and tail blocks commutes with the displayed free actions. With two tail columns at least one row is a bottom row. The dual rectangle therefore has at least one core column. If the dual has exactly one core column its rows are both top rows, so there is no circular case.

== From the orbit to density
Take the finite union of the exceptional sets. Outside it, the paper’s Lemma 2.1 supplies every forced hit and no extra hit remains. Every neighborhood of the identity has positive Haar measure. Continuity therefore gives an exact realization with just those hits arbitrarily near the original $U$, retaining $T$. Repeat at each starting point for density. Relative openness follows because the negative real ray is closed in $CC without {0}$ and the support is exact.
#note[No transitivity of the group action is required. The probability argument uses this particular sampling law. It supplies no lower bound on distance from the negative ray or on measurement precision.]
