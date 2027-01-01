---
id: classical_fpp.zuckerman_resolution_independence
title: Independence of choices in algebraic cohomological induction
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.abelian_pair_modules
- classical_fpp.algebraic_injective_resolutions
- classical_fpp.rational_right_adjoints
- classical_fpp.zuckerman_complex
source:
  spans:
  - artifact: proof-classicalfpp-normalizedinductionunique
    locator: line 99, ClassicalFPP.ProperThetaStableParabolic.equiv_of_isCohomologicallyInduced
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairComplex
  - ClassicalFPP.ZuckermanHomotopy
  - ClassicalFPP.NormalizedInductionUnique
  declarations:
  - ClassicalFPP.Representations.InjectiveResolution.toCategorical
  - ClassicalFPP.Representations.Cochain.nonempty_iso_of_isCohomology
  - ClassicalFPP.Representations.zuckermanFunctor
  - ClassicalFPP.Representations.Cochain.isoMapZuckerman
  - ClassicalFPP.Representations.equiv_of_isDerivedZuckerman_of_iso
  - ClassicalFPP.ProperThetaStableParabolic.equiv_of_isCohomologicallyInduced
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Independence of the injective resolution

**Theorem.** Let $M\subset K$ be the complexified compact Levi subgroup of a proper $\theta$-stable parabolic $\mathfrak q=\mathfrak l\oplus\mathfrak u$ in $\mathfrak g$. Let $\Gamma_M^K$ be the right adjoint of restriction from algebraic $(\mathfrak g,K)$-modules to algebraic $(\mathfrak g,M)$-modules. Let $a:A\xrightarrow{\sim}A'$ be an isomorphism of $(\mathfrak g,M)$-modules, and let $A\to I^\bullet$ and $A'\to J^\bullet$ be injective resolutions in that category. For every $n\ge0$ there exists an isomorphism of $(\mathfrak g,K)$-modules
```math
E_n:H^n(\Gamma_M^K I^\bullet)\xrightarrow{\ \sim\ }H^n(\Gamma_M^K J^\bullet).
```
In particular, fix an algebraic $(\mathfrak l,M)$-module $Z$ and put $Z^\#=Z\otimes\bigwedge^{\dim\mathfrak u}\mathfrak u$, with trivial $\mathfrak u$-action. For any two realizations $C_i$ of rational coinduction of $Z^\#$ from $(\mathfrak q,M)$ to $(\mathfrak g,M)$ and any injective resolutions $C_i\to I_i^\bullet$,
```math
H^n(\Gamma_M^K I_1^\bullet)\ \cong_{(\mathfrak g,K)}
\ H^n(\Gamma_M^K I_2^\bullet)\qquad(n\ge0).
```

**Proof.** The comparison theorem for injective resolutions lifts $a$ and $a^{-1}$ to cochain maps $f:I^\bullet\to J^\bullet$ and $g:J^\bullet\to I^\bullet$ satisfying
```math
gf\simeq 1_{I^\bullet},\qquad fg\simeq 1_{J^\bullet}.
```
The additive functor $\Gamma_M^K$ preserves these homotopies. Hence $H^n(\Gamma_M^K f)$ and $H^n(\Gamma_M^K g)$ are inverse morphisms of $(\mathfrak g,K)$-modules. For the last assertion, the coinduction adjunction identifies $C_1$ and $C_2$ through their counits to $Z^\#$. Apply the first assertion to this isomorphism. $\square$

**Scope.** The isomorphism intertwines the Lie action and the rational $K$-action.
