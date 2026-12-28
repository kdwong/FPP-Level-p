---
id: classical_fpp.balanced_tensor
title: Balanced tensor products over a nonunital algebra
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses: []
source:
  spans:
  - artifact: proof-classicalfpp-balancedtensor
    locator: line 87, ClassicalFPP.BalancedTensor.leftAction_mk
lean:
  repository: fpp
  modules:
  - ClassicalFPP.BalancedTensor
  declarations:
  - ClassicalFPP.BalancedTensor.Carrier
  - ClassicalFPP.BalancedTensor.mk_balance
  - ClassicalFPP.BalancedTensor.lift
  - ClassicalFPP.BalancedTensor.lift_mk
  - ClassicalFPP.BalancedTensor.hom_ext
  - ClassicalFPP.BalancedTensor.leftAction
  - ClassicalFPP.BalancedTensor.exists_localUnit_leftAction
  - ClassicalFPP.BalancedTensor.mapRight_mk
  - ClassicalFPP.BalancedTensor.mapRight_id
  - ClassicalFPP.BalancedTensor.mapRight_comp
  - ClassicalFPP.BalancedTensor.mapRight_leftAction
  - ClassicalFPP.BalancedTensor.leftAction_mk
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Balanced tensor products over a nonunital algebra

**Statement.** Let $R$ be a possibly nonunital complex algebra, with a right module $M$ and a left module $N$. The quotient of $M\otimes_{\mathbb C}N$ by the span of $(mr)\otimes n-m\otimes(rn)$, for $m\in M$, $r\in R$ and $n\in N$, represents the complex bilinear maps $b$ satisfying $b(mr,n)=b(m,rn)$. If a possibly nonunital algebra $A$ acts on the left on $M$ and commutes with the right $R$-action, then $A$ acts on this quotient by $a[m\otimes n]=[(am)\otimes n]$. If each finite set of vectors in $M$ is fixed by all sufficiently large members of a directed family of left identities, the same property holds on the quotient. A linear map intertwining the actions on the second factors induces a map of the tensor quotients. This preserves identities and compositions and intertwines the commuting left actions.

**Proof plan.**

1. The linear map corresponding to $b$ on $M\otimes_{\mathbb C}N$ vanishes on every generating relation. It therefore descends to the quotient. Its descent is unique because the classes of pure tensors span the quotient. 
2. For each $a\in A$, left multiplication by $a$ on $M$ takes each generating relation to the relation with $m$ replaced by $am$. Thus $a$ induces an endomorphism on the quotient. Linearity and multiplicativity follow by evaluating on the classes of pure tensors.
3. Each element of the quotient is a finite sum of classes of pure tensors. An identity simultaneously fixing their first factors fixes the sum. The directedness also gives this for finitely many sums.
4. A map of the second factors takes each generating balancing relation to the corresponding relation in the target. The assertions about identities, composition, and the left action follow by evaluation on pure tensors. $\square$

**Scope.** The degree-zero Bernstein functor is a balanced tensor product whose first factor is the Hecke algebra of the larger pair. Its right action by the Hecke algebra of the smaller pair must be supplied to apply this lemma. [Januszewski, §1.4.2](https://arxiv.org/pdf/1604.04253)
