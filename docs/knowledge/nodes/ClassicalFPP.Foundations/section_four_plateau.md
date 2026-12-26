---
id: classical_fpp.section_four_plateau
title: Plateau normal form for the original split symplectic compact weight
kind: lemma
status: proved
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: Section 4, Lemma 4.6
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourPlateauSites
  - ClassicalFPP.SectionFourPlateauSelection
  - ClassicalFPP.SectionFourPlateauDecomposition
  - ClassicalFPP.SectionFourPlateauExterior
  - ClassicalFPP.SectionFourPlateau
  - ClassicalFPP.SectionFourPlateauBlocks
  declarations:
  - ClassicalFPP.SectionFour.exists_upperPlateau
  - ClassicalFPP.SectionFour.absoluteSites_plateau_decomposition
  - ClassicalFPP.SectionFour.plateauExteriorSites_near_boundary
  - ClassicalFPP.SectionFour.plateau_pair_contents
  - ClassicalFPP.SectionFour.plateau_unmatched_enumeration
  - ClassicalFPP.SectionFour.plateau_complete_content_blocks
  - ClassicalFPP.SectionFour.plateau_normal_form
  - ClassicalFPP.SectionFour.exists_plateau_normal_form
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  verdict: The plateau, its partners, the absolute-site decomposition, endpoint multiplicities, content formulas, and complete-block assertion are deduced from the original dominant integral weight. Empty plateaux and empty exterior tails are included.
---

# Plateau normal form

Let $\mu=(\mu_0,\ldots,\mu_{n-1})$ be a dominant integral $U(n)$-weight. Put
$$
y_i=\mu_i+n-1-2i,\qquad
c_i=\operatorname{sgn}(y_i)g(|y_i|),
$$
where $g$ is the absolute-site content function of [Lemma 4.1](../../paper/04.md#result-4-1). Define
$$
P=\#\{i:c_i>1/2\},\qquad Q=\#\{i:c_i<-1/2\},\qquad
n_0=n-P-Q,\qquad \kappa=P-Q.
$$
A content block means an equivalence class of coordinate positions under the relation $i\sim j$ if $|c_i|=|c_j|$.

The upper plateau has length $p$ if $0\leq p\leq P$, the entries in positions $P-p,\ldots,P-1$ are $\kappa+1$, and every earlier entry is at least $\kappa+2$. This definition permits $p=0$. Put $T=n_0+2p$. Retain the original central interval, this upper plateau, and the negative exterior sites at most $T+1$. Write the latter sites in increasing order as $X_1<\cdots<X_q$.

**Lemma.** The upper plateau exists. For every upper plateau, $q\leq p$ and there are integers
$$
1\leq r_1<\cdots<r_q\leq p,\qquad \epsilon_i\in\{0,1\},
\qquad X_i=n_0+2r_i+\epsilon_i.
$$
The retained positions are unions of entire content blocks. The sites $n_0+2r_i$ and $X_i$ have the common content
$$
\gamma_i=r_i-i+\frac{1+\epsilon_i}{2}.
$$
In increasing order of their positions, the unmatched positive plateau sites have contents $1,\ldots,p-q$.

**Proof.** The upper exterior inequality of [Lemma 4.4](../../paper/04.md#result-4-4) implies that every positive exterior entry is at least $\kappa+1$. Dominance therefore divides the positive exterior interval into an initial segment with entries at least $\kappa+2$ and a final segment with entries $\kappa+1$. This gives the upper plateau, including the empty case.

Its positive absolute sites are $n_0+2u$ for $1\leq u\leq p$. Every negative exterior site is at least $n_0+2$, and successive negative sites differ by at least two. Euclidean division of $X_i-n_0$ by two gives the displayed values of $r_i$ and $\epsilon_i$. The negative-row spacing makes the $r_i$ strictly increasing, and $X_i\leq T+1$ gives $r_i\leq p$. Consequently $q\leq p$.

The original absolute-site multiset is the sum of the central sites, the positive plateau sites, the retained negative sites, and the two excluded exterior intervals. Counting smaller sites in this decomposition, including a possible tie at $\epsilon_i=0$, gives the common value $\gamma_i$. At an unmatched positive position $u$ the same count gives
$$
g(n_0+2u)=u-\#\{i:r_i<u\}.
$$
As $u$ runs through the unmatched positions in increasing order, the right hand side runs through $1,\ldots,p-q$.

Every excluded positive site is at least $T+3$. Every excluded negative site is at least $T+2$. If the first excluded site is $T+2$, it belongs only to the negative row, has multiplicity one, and satisfies
$$
X_i+2(q-i+1)\leq T+2\qquad(1\leq i\leq q).
$$
At all other first excluded sites the multiplicity is at most two and the site is at least $T+3$. Substitution in the content formula shows that every excluded content is strictly larger than every $\gamma_i$ and than $p-q$. It is also larger than $1/2$: for a nonempty plateau, use a paired content $\gamma_i\geq1/2$ or a positive unmatched content; for an empty plateau, use the original strict exterior cut. Every original central content is at most $1/2$. Thus every retained content is strictly smaller than every excluded content. Equality of absolute contents cannot cross the retention threshold, proving the complete-block assertion. $\square$

**Scope.** This is the content assertion of [Lemma 4.6](../../paper/04.md#result-4-6) for the original dominant integral weight. The theorem does not assert the subsequent representation-theoretic identification of the enlarged inducing datum or the conclusions of [Lemma 4.7](../../paper/04.md#result-4-7) and [Proposition 4.10](../../paper/04.md#result-4-10).

[Lean statement and proof](../../../../lean/ClassicalFPP/SectionFourPlateauBlocks.lean).
