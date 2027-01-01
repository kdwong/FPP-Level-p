---
id: classical_fpp.section_three_local_factors
title: Local branching and complementary injectivity
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.image_core
- classical_fpp.parameter_affine
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 19, Theorem 3.12
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeLocalFactors
  declarations:
  - ClassicalFPP.SectionThree.multiplicityFactorProduct_injective
  - ClassicalFPP.SectionThree.branching_intertwiner_mem
  - ClassicalFPP.SectionThree.compactMultiplicityEvaluation
  - ClassicalFPP.SectionThree.LocalCompactFactor
  - ClassicalFPP.SectionThree.LocalCompactFactor.multiplicity_injective
  - ClassicalFPP.SectionThree.LocalBranchingFactorization
  - ClassicalFPP.SectionThree.LocalBranchingFactorization.injective
  - ClassicalFPP.SectionThree.LocalBranchingFactorization.injOn
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

**Theorem.** Let $K$ be a compact Lie group, let $i:C\to K$ be a homomorphism from a compact group, and let $\tau$ be a finite-dimensional smooth representation of $K$. For a representation $E$ of $C$, let $I_C^K(E)$ be the smooth, $K$-finite compact coinduction: its vectors are functions $f:K\to E$ satisfying $f(i(c)k)=c\cdot f(k)$ whose $K$-orbit spans a finite-dimensional space and whose orbit map into that space is smooth. Put

```math
\mathcal M_\tau(V)=\mathrm{Hom}_K(\tau,V).
```

Suppose that $j_b:\beta_b\to\tau|_C$ are homomorphisms from finitely many irreducible representations of $C$, with images spanning $\tau|_C$. For a representation $E$ of $C$, write $E[\beta_b]$ for its full $\beta_b$-isotypic space. Let $S\subseteq E$ be a $C$-subrepresentation containing every $E[\beta_b]$, and let $F:S\to E'$ be a $C$-homomorphism injective on every full isotypic space $S[\beta_b]$.

Let

```math
T:\mathcal M_\tau(I_C^K(E))\longrightarrow\mathcal M_\tau(I_C^K(E'))
```

be linear. Under compact Frobenius reciprocity,

```math
\Phi_E:\mathcal M_\tau(I_C^K(E))\xrightarrow{\sim}
\,\mathrm{Hom}_C(\tau|_C,E),\qquad
\Phi_E(f)(u)=f(u)(1),
```

suppose that

```math
\Phi_{E'}(Tf)(u)=F\bigl(\Phi_E(f)(u)\bigr).
```

The right-hand side is well defined because $\Phi_E(f)$ takes values in $S$. Then $T$ is injective. The same assertion holds under specified compact equivariant realizations of the two induced representations.

**Proof.** Let $a:\tau|_C\to E$ be a $C$-homomorphism. For every $b$, the image of $a j_b$ lies in $E[\beta_b]\subseteq S$. Since the images of the $j_b$ span $\tau|_C$, the image of $a$ lies in $S$.

Suppose $Tf=0$. Regard $a=\Phi_E(f)$ as a map into $S$. The displayed identity gives $F a=0$. For every $b$, the image of $a j_b$ lies in $S[\beta_b]$, so injectivity of $F$ on this full isotypic space gives $a j_b=0$. The spanning hypothesis gives $a=0$, and the injectivity of $\Phi_E$ gives $f=0$. Compact equivariant changes of realization induce linear equivalences of multiplicity spaces, which preserve injectivity. $\square$

**Proposition.** Let $A_0,\ldots,A_m$ be detecting multiplicity spaces and let $T_i:A_{i-1}\to A_i$ be local factor maps satisfying the preceding theorem. Suppose the complementary map is identified with

```math
C=\Psi_{\mathrm{out}}\,T_m\cdots T_1\,\Psi_{\mathrm{in}},
```

where $\Psi_{\mathrm{in}}$ and $\Psi_{\mathrm{out}}$ are the specified linear equivalences of compact multiplicity spaces. Then $C$ is injective. In particular, $C$ is injective on the range of every intermediate map $B_0$, and

```math
\mathrm{rank}(CB_0)=\mathrm{rank}\,B_0
```

whenever the domain of $B_0$ is finite dimensional.

**Proof.** Every $T_i$ is injective by the theorem. A finite composition of injective maps is injective; the empty composition is the identity. The two equivalences preserve injectivity. Restriction gives injectivity on $\mathrm{im}\,B_0$, and $C$ identifies $\mathrm{im}\,B_0$ with $\mathrm{im}(CB_0)$. This proves the rank identity. $\square$

**Application to [Theorem 3.12](../../../paper/03.md#L142).** The assembled normalized deformation theorem now takes this local factorization as its hypothesis. It derives the injectivity on $\mathrm{im}\,B_0$ used in the constant-rank argument. Each factor and its local coefficient map are specified only where they act on the contributing types.

**Scope.** The local maps must be identified with the chosen meromorphic factors at their regular values, and the Frobenius diagrams and branching decompositions must be supplied in each selected parabolic application. Values or regularity on unrelated compact types are not required.
