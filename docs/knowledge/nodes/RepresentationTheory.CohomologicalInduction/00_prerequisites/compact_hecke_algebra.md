---
id: classical_fpp.compact_hecke_algebra
title: The algebraic compact Hecke algebra and its action
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.algebraic_cohomology_def
- classical_fpp.rational_enveloping_projection
source:
  spans:
  - artifact: proof-classicalfpp-compactheckecoefficients
    locator: line 204, ClassicalFPP.CompactHecke.multiplyCoefficient_mul
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactHecke
  - ClassicalFPP.CompactHeckeAction
  - ClassicalFPP.CompactHeckeCross
  - ClassicalFPP.CompactHeckeCoefficients
  declarations:
  - ClassicalFPP.CompactHecke.algebra
  - ClassicalFPP.CompactHecke.localUnit_spec
  - ClassicalFPP.CompactHecke.localUnit_idempotent
  - ClassicalFPP.CompactHecke.localUnit_comm
  - ClassicalFPP.CompactHecke.exists_localUnit_action
  - ClassicalFPP.CompactHecke.rightMul_pullback_comp
  - ClassicalFPP.CompactHecke.envelopingAction_cross
  - ClassicalFPP.CompactHecke.mem_algebra_iff_finiteTranslate
  - ClassicalFPP.CompactHecke.algebra_eq_of_decomposition
  - ClassicalFPP.CompactHecke.multiplyCoefficient_mem
  - ClassicalFPP.CompactHecke.multiplyCoefficient_mul
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The algebraic compact Hecke algebra and its action

**Statement.** Let $C$ be a complex coordinate Hopf algebra, with an internal direct sum decomposition $C=\bigoplus_i D_i$ by finite-dimensional subcoalgebras. The linear functionals vanishing on all but finitely many summands form a possibly nonunital algebra under convolution $(f*g)(x)=(f\otimes g)(\Delta x)$. The counit on a finite set of summands, extended by zero on the other summands, is a local identity and is central in the full convolution algebra. Every vector in a right $C$-comodule is fixed by such an identity. For $a\in C$, the operation $(af)(b)=f(ab)$ preserves this convolution algebra and acts on convolution products by comultiplication of $a$. The convolution algebra is independent of the chosen decomposition.

**Proof plan.**

1. Since $\Delta D_i$ lies in $D_i\otimes D_i$, convolution restricts independently to every summand. The counit on the selected summands is therefore an idempotent and a two-sided identity on the functionals supported there. It commutes with every functional because convolution with the counit is the identity on either side and convolution with zero vanishes on either side.
2. Contract a right coaction with a functional to obtain the action of the convolution algebra. Each coaction value is a finite sum of pure tensors, so its coefficients lie in finitely many summands. Precomposition along a coalgebra map respects convolution and acts on the finite-support algebra by multiplication.
3. For a functional $f$, consider the linear map $x\mapsto(f\otimes\mathrm{id})\Delta x$. If $f$ has finite support, the image lies in the finite sum of summands supporting $f$. Conversely, if the image is finite-dimensional, a local identity fixing the image shows that $f$ vanishes on all remaining summands. This proves independence of the decomposition. The antipode identity and multiplicativity of comultiplication express the corresponding map for $af$ as a finite sum of translates of this map followed by multiplication in $C$. Its image is finite-dimensional. A local identity on that image forces $af$ to vanish on every remaining summand.
4. Apply comultiplication to $ab$ to compute $a(f*g)$. Rational covariance gives the relation between the convolution action and the enveloping-algebra action. The pair-module differential identifies the action of a compact Lie algebra element with the convolution action of its tangent functional.

**Scope.** The existence of a decomposition of the coordinate coalgebra is a hypothesis. The result supplies the compact convolution algebra and its compatibility with the enveloping algebra for the construction of the Hecke algebra of a pair. [Knapp–Vogan, Introduction §6](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf) [Januszewski, §§1.2–1.4](https://arxiv.org/pdf/1604.04253)
