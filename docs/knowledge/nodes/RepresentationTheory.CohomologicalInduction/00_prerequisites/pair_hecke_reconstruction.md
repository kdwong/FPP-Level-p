---
id: classical_fpp.pair_hecke_reconstruction
title: Reconstruction of algebraic pair modules from Hecke modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.pair_hecke_algebra
- classical_fpp.compact_hecke_comodule
- classical_fpp.pair_hecke_enveloping
- classical_fpp.pair_hecke_multipliers
source:
  spans:
  - artifact: proof-classicalfpp-pairheckeequivariant
    locator: line 42, ClassicalFPP.PairHecke.action_intertwines_iff
lean:
  repository: fpp
  modules:
  - SharedGK.HeckeAlgebras.HeckeRecovery
  - ClassicalFPP.PairHeckeModule
  - ClassicalFPP.PairHeckeLieRestriction
  - ClassicalFPP.PairHeckeEquivariant
  declarations:
  - ClassicalFPP.PairHecke.quotient_mul_tmul
  - ClassicalFPP.PairHecke.reconstructed_covariance
  - ClassicalFPP.PairHecke.recoverGKModule
  - ClassicalFPP.PairHecke.recoverGKModule_intertwines
  - ClassicalFPP.PairHecke.recoverGKModule_intertwines_lieInclusion
  - ClassicalFPP.PairHecke.recoverGKModule_action
  - ClassicalFPP.PairHecke.action_intertwines_iff
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Reconstruction of algebraic pair modules from Hecke modules

**Statement.** Let $(\mathfrak g,K)$ be an algebraic pair satisfying the hypotheses of the ordered Hecke construction. Let $V$ be a left module over its Hecke algebra with the property that each vector is fixed by all sufficiently large compact local identities. The recovered enveloping action and compact coaction make $V$ an algebraic $(\mathfrak g,K)$-module. Its Hecke action agrees with the original action. A complex-linear map between algebraic pair modules intertwines their pair actions if and only if it intertwines their Hecke actions.

**Proof plan.**

1. Write the adjoint coaction as $\delta(u)=\sum_i u_i\otimes c_i$. If $e$ is a compact local identity for $v$, evaluate the ordered product $[1\otimes f][u\otimes e]$ on $v$. The resulting sum is $\sum_i[u_i\otimes(c_i f)]v$, where $(c_i f)(b)=f(c_i b)$. Indeed, the last factor $[1\otimes e]$ acts as the identity on $v$.
2. The two sides of the enveloping covariance identity have these same contractions with every finitely supported functional $f$. Since the compact functionals separate tensors, the two sides are equal. Restriction to Lie generators gives equivariance of $\mathfrak g\otimes V\to V$. The compact differential relation supplies the other axiom of an algebraic pair module.
3. Recovery preserves the original action on each ordered tensor by the formulas for compact and enveloping actions. Conversely, a Hecke intertwiner commutes with the Lie action by evaluating each generator against a local identity for the vector. Its compact equivariance follows by contracting the coactions against all compact functionals. $\square$

**Scope.** The statements apply to pair modules without admissibility or finite generation assumptions. [Januszewski, §1.3](https://arxiv.org/pdf/1604.04253)

**Lemma.** Let $j\colon\mathfrak h\to\mathfrak g$ be an equivariant Lie homomorphism at fixed $K$, compatible with the compact tangent inclusions. A linear map intertwining the locally unital Hecke actions along the induced homomorphism $\mathcal R(\mathfrak h,K)\to\mathcal R(\mathfrak g,K)$ intertwines the recovered pair actions after restriction along $j$.

**Proof.** A compact local identity fixing a vector also fixes its image under the given linear map, because the Hecke homomorphism preserves the compact generators. Evaluate each enveloping Lie generator using that local identity. The Hecke homomorphism sends the resulting tensor to the tensor with Lie generator $j(x)$ and the same local identity, so the linear map intertwines the Lie actions. For the compact action, contraction with each compact functional commutes with the linear map because the corresponding compact generators are preserved. The determination of the rational coaction by these contractions gives compact equivariance. $\square$
