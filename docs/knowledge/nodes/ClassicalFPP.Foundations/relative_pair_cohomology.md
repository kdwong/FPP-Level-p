---
id: classical_fpp.relative_pair_cohomology
title: Relative cohomology with algebraic pair coefficients
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.relative_pair_resolution
- classical_fpp.relative_lie_cohomology
- classical_fpp.relative_projected_boundary
- classical_fpp.rational_induced_projectivity
- classical_fpp.abelian_pair_modules
source:
  spans:
  - artifact: proof-classicalfpp-relativepaircohomology
    locator: line 201, ClassicalFPP.LieCochain.relativePairCohomologyIsoDerivedExt
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalInductionLift
  - ClassicalFPP.RelativePairComplex
  - ClassicalFPP.RelativePairCohomology
  - ClassicalFPP.RelativePairCochainFiltration
  - ClassicalFPP.TransverseCochainKernel
  - ClassicalFPP.RelativePairCochainKernel
  - ClassicalFPP.MixedQuotientLieCochain
  - ClassicalFPP.MixedCochainExtension
  - ClassicalFPP.TransverseCochainGradeIso
  - ClassicalFPP.RationalCochainAction
  - ClassicalFPP.HorizontalCochainDescent
  - ClassicalFPP.RelativePairCochainDescent
  - ClassicalFPP.RationalCochainFiltration
  - ClassicalFPP.RationalMixedRestriction
  - ClassicalFPP.InvariantMixedExtension
  - ClassicalFPP.CompactRelativeMixedExtension
  - ClassicalFPP.RelativePairCochainReindex
  declarations:
  - ClassicalFPP.RationalInduction.pairInducedHomEquiv
  - ClassicalFPP.LieCochain.relativePairCochain_boundary
  - ClassicalFPP.LieCochain.relativePairCochains
  - ClassicalFPP.LieCochain.relativePairCochainHomEquiv
  - ClassicalFPP.LieCochain.relativePairCochain_ext_of_section
  - ClassicalFPP.LieCochain.relativePairCochain_projected_differential
  - ClassicalFPP.LieCochain.relativePairCochainComplexIso
  - ClassicalFPP.LieCochain.relativePairCohomologyIsoExt
  - ClassicalFPP.LieCochain.relativePairCohomologyIsoDerivedExt
  - ClassicalFPP.LieCochain.relativePairCochain_horizontal
  - ClassicalFPP.LieCochain.transverseCochainGradeRestriction_injective
  - ClassicalFPP.LieCochain.relativePairCochain_mem_next_filtration_iff
  - ClassicalFPP.LieCochain.mixedCochainRestriction_extension
  - ClassicalFPP.LieCochain.mixedCochainExtension_mem_filtration
  - ClassicalFPP.LieCochain.mixedCochainExtension_horizontal
  - ClassicalFPP.LieCochain.transverseCochainGradeRestriction_bijective
  - ClassicalFPP.LieCochain.cochainComodule_invariant_iff
  - ClassicalFPP.LieCochain.mem_relativePairCochains_of_horizontal_invariant
  - ClassicalFPP.LieCochain.relativePairCochain_invariant
  - ClassicalFPP.LieCochain.mixedCochainRestriction_colinear_on_subcomodule
  - ClassicalFPP.LieCochain.exists_invariant_horizontal_mixed_extension
  - ClassicalFPP.LieCochain.mixedCochainRestriction_invariant
  - ClassicalFPP.LieCochain.relativePairCochainReindex_mem_filtration
  - ClassicalFPP.LieCochain.relativePairCochainDifferential_comp_zero
  - ClassicalFPP.ProperThetaStableParabolic.exists_compactRelativeCochain_mixed_extension
  - ClassicalFPP.ProperThetaStableParabolic.compactRelativeCochain_mixed_invariant
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Relative cohomology with algebraic pair coefficients

**Statement.** Let $(\mathfrak a,H)$ be an algebraic pair with finite-dimensional Lie algebra and with complex points separating the coordinate algebra of $H$. Write $\mathfrak h$ for the image of $\operatorname{Lie}(H)$ in $\mathfrak a$, and assume the restricted adjoint action is compatible with this inclusion. For every $(\mathfrak a,H)$-module $V$, the cochain complex obtained by applying $\operatorname{Hom}_{(\mathfrak a,H)}(-,V)$ to the standard relative complex is isomorphic to the Chevalley–Eilenberg cochain complex
$$
C^n(\mathfrak a,H;V)=\operatorname{Hom}_{H}\!\left(\bigwedge^n(\mathfrak a/\mathfrak h),V\right).
$$
Here $\operatorname{Hom}_H$ denotes the linear maps commuting with the rational $H$-actions. For any linear section $s$ of the quotient map $p$, the differential on arguments lifted along $s$ is computed with bracket $[x,y]_s=p[sx,sy]$ and coefficient action $x\mapsto\rho(sx)$. If $H$ is linearly reductive and the category of algebraic pair modules has enough projectives, the resulting cohomology is $\operatorname{Ext}^n_{(\mathfrak a,H)}(\mathbb C,V)$.

**Proof plan.**

1. Frobenius reciprocity identifies each equivariant map from a standard relative term with its restriction to the exterior generators. Equivariance for the full Lie algebra of $H$ follows by differentiating the rational action.
2. Precomposition with the relative boundary and evaluation at $1\in U(\mathfrak a)$ give the Chevalley–Eilenberg differential on $V$-valued cochains. In the action terms, multiplication by a Lie generator on the inducing generator becomes the action of that element on $V$. On arguments lifted through $s$, the bracket terms project to $p[sx,sy]$, since each relative cochain depends only on the quotient of each argument.
3. The degreewise isomorphisms therefore respect the differentials. Under the stated projectivity hypotheses, the standard relative complex is a projective resolution of the trivial module, and its equivariant Hom complex computes Ext. $\square$

**Scope.** The cochain comparison uses only algebraic pair actions. The Ext comparison uses a projective resolution in the category of all modules for the pair. The comparison with Ext in the derived category uses only the given projective resolution and the existence of the Ext groups. [Januszewski, §1.4.4](https://arxiv.org/pdf/1604.04253)

For a Lie subalgebra $\mathfrak b\subseteq\mathfrak a$, the transverse filtration consists of cochains vanishing on tuples with fewer than $p$ entries outside $\mathfrak b$. The relative coboundary preserves this filtration. Relative cochains vanish if any argument lies in $\mathfrak h$. When $\mathfrak b=\mathfrak h\oplus\mathfrak n$, mixed restriction along $\mathfrak n$ and a section of $\mathfrak a/\mathfrak b$ has kernel exactly the next filtration term. Complementary projections give an alternating extension by exterior products. This extension belongs to the required filtration term and is horizontal for every subspace killed by both projections. For ordinary cochains, mixed restriction therefore identifies each successive transverse quotient with the corresponding mixed cochains. When the subalgebras are rationally stable and their inclusions are equivariant, mixed restriction is colinear even for a nonequivariant quotient section. If the coordinate Hopf algebra has a normalized left integral, invariant mixed cochains have invariant horizontal extensions in the prescribed filtration term. Every horizontal invariant cochain belongs to the actual relative cochain space. For the specified compact parabolic, the radical projection gives the required complementary maps. Invariant mixed cochains therefore extend to actual compact relative cochains, and mixed restriction of every filtered relative cochain is invariant. These results give the cocycle corrections in the proved relative vanishing theorem for compact-nilradical-free coefficients.
