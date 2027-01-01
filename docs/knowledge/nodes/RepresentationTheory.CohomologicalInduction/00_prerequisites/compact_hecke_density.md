---
id: classical_fpp.compact_hecke_density
title: Identification of algebraic densities with the compact Hecke algebra
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_algebra
- classical_fpp.compact_hecke_integral
source:
  spans:
  - artifact: proof-classicalfpp-compactheckedensity
    locator: line 289, ClassicalFPP.CompactHecke.normalizedDensityEquiv_apply
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactHeckeDensity
  declarations:
  - ClassicalFPP.CompactHecke.densityPairing_ker
  - ClassicalFPP.CompactHecke.multiplyCoefficient_convolution
  - ClassicalFPP.CompactHecke.exists_density_of_finiteSupport
  - ClassicalFPP.CompactHecke.normalizedDensityEquiv
  - ClassicalFPP.CompactHecke.normalizedDensityEquiv_apply
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Identification of algebraic densities with the compact Hecke algebra

**Statement.** Let $C$ be a commutative Hopf algebra over $\mathbb C$, written as an internal direct sum of finite-dimensional subcoalgebras $C_i$ with one summand equal to $\mathbb C1$. Let $\lambda$ be the normalized integral obtained from that summand. Let $\mathcal H(C)\subseteq C^*$ be the convolution algebra of linear functionals vanishing on all but finitely many $C_i$. The map
```math
\mathcal D:C\longrightarrow\mathcal H(C),\qquad
\mathcal D(a)(x)=\lambda(ax),
```
is a linear isomorphism. If $\mathscr S$ is the antipode and $\Delta(a)=\sum a_{(1)}\otimes a_{(2)}$ denotes the comultiplication, then for every $f\in C^*$,
```math
\mathcal D(a)*f
  =\mathcal D\!\left(\sum f(\mathscr S(a_{(2)}))a_{(1)}\right).
```

**Proof plan.**

1. For $g\in C^*$ set $T_g(x)=\sum g(x_{(1)})x_{(2)}$. The integral identity gives $T_\lambda(x)=\lambda(x)1$. The antipode identity then gives $T_{\mathcal D(a)}(x)=\sum\lambda(a_{(1)}x)\mathscr S(a_{(2)})$. Applying $f$ proves the convolution formula.
2. If $\mathcal D(a)=0$, the tensor $\sum\mathcal D(a_{(1)})\otimes\mathscr S(a_{(2)})$ vanishes by separation by linear functionals. Contracting this tensor by evaluation gives $\varepsilon(a)=0$, where $\varepsilon$ is the counit. Since the antipode is involutive, each right contraction of $\Delta(a)$ also lies in the kernel of $\mathcal D$. Applying the counit to these contractions shows that every linear functional vanishes on $a$.
3. If $a\in C_i$, then $T_{\mathcal D(\mathscr S(a))}$ has image in $C_i$, since the antipode reverses the two factors of comultiplication. The same operator preserves each subcoalgebra, so it vanishes on $C_j$ for $j\ne i$. Thus $a\mapsto \mathcal D(\mathscr S(a))|_{C_i}$ is injective by the preceding step. Its domain and codomain have the same finite dimension, so each functional on $C_i$ has a density of this form. Summing over finite support proves surjectivity. $\square$

**Scope.** The isomorphism and convolution formula are algebraic. [Januszewski, Proposition 2.1](https://arxiv.org/pdf/1604.04253)
