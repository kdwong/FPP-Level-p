---
id: classical_fpp.roots
title: The classical root inequalities
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.real_parameter_def
- classical_fpp.classical_coroot_coordinates
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, the table of simple-coroot inequalities in Section 2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalFirstLevel
  - ClassicalFPP.ClassicalRootTable
  declarations:
  - ClassicalFPP.PositiveCartan.DominantRealParameter.InFPP
  - ClassicalFPP.PositiveCartan.DominantRealParameter.OutsideFPP
  - ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeD_table_coordinates
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# The classical root inequalities

**Statement.** For the full complex root system with simple roots $\Pi$, put $\Lambda\in\mathrm{FPP}$ if $\langle\Lambda,\alpha^\vee\rangle\le 1$ for every $\alpha\in\Pi$. In type $A$ the bounds use consecutive signed coordinates. In types $B$ and $C$ they use consecutive nonnegative coordinates and the terminal bounds $2a_n\le 1$ and $a_n\le1$, respectively. In type $D$, put $a_i=|x_i|$ for the signed dominant coordinates $x_i$. The bounds are $a_i-a_{i+1}\le1$ for $i<n-1$ and $a_{n-1}+a_n\le1$.

**Proof plan.**

1. Order the roots by their classical Cartan matrix. Reconstruct the coordinates from the simple-coroot values. Their nonnegativity gives the required ordering. In type $D$ it gives $x_{n-1}\ge |x_n|$, and the maximum of the two fork values is $a_{n-1}+a_n$.

**Scope.** The table is verified for a supplied classical Cartan labelling. Identifications of the individual Cartans in the real-form calculations, including the two factors for a complex group regarded as real, remain to be verified.
