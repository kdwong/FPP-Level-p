---
id: classical_fpp.parabolic_levi_reductive
title: The center and derived ideal of the parabolic Levi
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.weakly_good_def
- classical_fpp.parabolic_deformation_direction
- classical_fpp.opposite_enveloping_comparison
source:
  spans:
  - artifact: proof-classicalfpp-centralfactorevaluation
    locator: line 100, ClassicalFPP.lift_eq_comp_specializeCentralFactor
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ParabolicLeviReductive
  - ClassicalFPP.ParabolicLeviDerivedCartan
  - ClassicalFPP.CentralFactorEvaluation
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.mem_levi_iff_grading_lie_eq_zero
  - ClassicalFPP.ProperThetaStableParabolic.levi_hasCentralRadical
  - ClassicalFPP.ProperThetaStableParabolic.leviCartanEquiv
  - ClassicalFPP.ProperThetaStableParabolic.leviCartan_isCartan
  - ClassicalFPP.ProperThetaStableParabolic.leviCenterDerivedEquiv
  - ClassicalFPP.ProperThetaStableParabolic.leviCenterDerivedEquiv_apply
  - ClassicalFPP.ProperThetaStableParabolic.leviDerivedCartan_isCartan
  - ClassicalFPP.ProperThetaStableParabolic.leviDerived_isKilling
  - ClassicalFPP.ProperThetaStableParabolic.leviDerivedCartanProjection
  - ClassicalFPP.ProperThetaStableParabolic.leviDerivedPositiveCartan
  - ClassicalFPP.ProperThetaStableParabolic.leviDerivedRootEquiv
  - ClassicalFPP.ProperThetaStableParabolic.leviDerivedRootEquiv_weight
  - ClassicalFPP.ProperThetaStableParabolic.rhoL_eq_leviDerivedRho_comp
  - ClassicalFPP.specializeCentralFactor
  - ClassicalFPP.specializeCentralFactor_ι
  - ClassicalFPP.specializeCentralFactor_comp_inr
  - ClassicalFPP.specializeCentralFactorOnCenter
  - ClassicalFPP.includeSecondFactorOnCenter
  - ClassicalFPP.specializeCentralFactorOnCenter_includeSecondFactorOnCenter
  - ClassicalFPP.lift_eq_comp_specializeCentralFactor
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The center and derived ideal of the parabolic Levi

**Statement.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be a proper $\theta$-stable parabolic in a complex semisimple Lie algebra $\mathfrak g$, presented by a grading element $H$ in its specified Cartan subalgebra $\mathfrak h$. Then $\mathfrak l$ is the centralizer of $H$ and its solvable radical is its center $\mathfrak z$. Addition induces a Lie algebra isomorphism $\mathfrak z\times[\mathfrak l,\mathfrak l]\simeq\mathfrak l$. The derived ideal has nondegenerate Killing form, and $\mathfrak h_{\mathrm d}=\mathfrak h\cap[\mathfrak l,\mathfrak l]$ is a Cartan subalgebra of that ideal.

Let $\pi_{\mathrm d}\colon\mathfrak h\to\mathfrak h_{\mathrm d}$ be the projection along the Levi center. The map $\beta\mapsto\beta\circ\pi_{\mathrm d}$ is a bijection from the roots of $\mathfrak h_{\mathrm d}$ in $[\mathfrak l,\mathfrak l]$ to the ambient roots $\alpha$ with $\alpha(H)=0$. If $H_+$ is the regular element specifying the ambient positive system, the projected element $\pi_{\mathrm d}(H_+)$ specifies the corresponding derived Levi positive system. If $\rho_{\mathrm d}$ is the half-sum of the derived Levi positive roots and $\rho_{\mathfrak l}$ is the half-sum of the ambient positive roots of grade zero, then $\rho_{\mathfrak l}=\rho_{\mathrm d}\circ\pi_{\mathrm d}$.

For any abelian complex Lie algebra $\mathfrak a$, complex Lie algebra $\mathfrak s$, and linear functional $\eta\in\mathfrak a^*$, the assignment sending the generator $(a,x)$ to $x+\eta(a)1$ gives a surjective algebra homomorphism $U(\mathfrak a\times\mathfrak s)\to U(\mathfrak s)$. This homomorphism maps the enveloping center into the enveloping center and computes the enveloping action on every module on which $\mathfrak a$ acts by $\eta$. The inclusion of the second factor induces a homomorphism of enveloping centers, and specialization is its left inverse.

**Proof plan.**

1. The root space description of $\mathfrak l$ identifies it with the zero eigenspace of $\operatorname{ad}(H)$. The radical of $\mathfrak l$ is stable under $\mathfrak h$ and decomposes into its intersections with the ambient Cartan and the nonzero root spaces. Suppose it contains a nonzero vector of root $\alpha$. Then $\alpha(H)=0$, so the opposite root space also lies in $\mathfrak l$. The one-dimensionality of the root spaces and the relations of the corresponding $\mathfrak{sl}_2$ triple force the entire triple to lie in the radical. Those relations then place the triple in every term of the derived series, contradicting solvability.
2. Thus the radical is contained in $\mathfrak h$. For $x$ in the radical and $y\in\mathfrak l$, the bracket $[y,x]$ lies in the radical and hence in $\mathfrak h$. Invariance of the ambient Killing form gives $B([y,x],z)=B(y,[x,z])=0$ for every $z\in\mathfrak h$. Nondegeneracy on $\mathfrak h$ gives $[y,x]=0$. It follows that the radical is the center. The characteristic-zero structure theorem for a Lie algebra with central radical gives the direct product decomposition and the nondegeneracy of the Killing form on the derived ideal. The ambient Cartan is self-normalizing in $\mathfrak g$ and hence in $\mathfrak l$. The direct product decomposition identifies its intersection with the derived ideal as a Cartan subalgebra of that ideal.
3. The Levi center acts trivially on the derived ideal, so a derived root vector has ambient weight $\beta\circ\pi_{\mathrm d}$. Its ambient weight vanishes on $H$ because the vector lies in the Levi. Conversely, every nonzero vector of an ambient root of grade zero lies in the Levi. It lies in the derived ideal because it is a nonzero scalar multiple of its bracket with $H_+$. Its derived weight restricts from the ambient weight and pulls back to it. Injectivity follows from surjectivity of $\pi_{\mathrm d}$. The corresponding weights have the same evaluation on the respective positive elements. Taking half-sums gives the asserted equality.
4. The assignment on $(a,x)$ respects Lie brackets because $\mathfrak a$ is abelian and the scalar terms are central. It is the identity on the generators of the second factor. Consequently every element of $U(\mathfrak s)$ lifts, so the image of a central element commutes with every element of the target. For a module with the stated central action, the action of $(a,x)$ is the action of $x$ plus the scalar $\eta(a)$. The two actions on the enveloping algebra agree by the universal property. Central elements from the second factor commute with generators from each factor, so they are central in the product enveloping algebra. Specialization fixes the second factor. $\square$

**Scope.** The Levi decomposition, the positive root correspondence, the half-sum identity, and the specialization and inclusion of enveloping centers are verified. The comparison of Cartan projections is recorded in the subsequent Levi specialization theorem.
