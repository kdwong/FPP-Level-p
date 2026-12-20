---
id: classical_fpp.classical_coroot_coordinates
title: Simple-coroot coordinates in types A, B, C and D
kind: lemma
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.real_parameter_def
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, the table of simple-coroot inequalities in Section 2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ClassicalCorootInequalities
  - ClassicalFPP.ClassicalRootTable
  declarations:
  - ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeA_coroot_coordinates
  - ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeB_coroot_coordinates
  - ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeC_coroot_coordinates
  - ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeD_coroot_coordinates
  - ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeA_table_coordinates
  - ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeB_table_coordinates
  - ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeC_table_coordinates
  - ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeD_table_coordinates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simple-coroot coordinates in types A, B, C and D

**Statement.** Let $\Lambda$ be a dominant real weight in a classical root system and put $b_i=\langle\Lambda,\alpha_i^\vee\rangle$ for the simple roots in the usual order. In classical weight coordinates $x_i$ their list is
$$
\begin{array}{c|l}
 A_{n-1}&(x_i-x_{i+1})_{1\le i<n}\\
 B_n&((x_i-x_{i+1})_{1\le i<n},\,2x_n)\\
 C_n&((x_i-x_{i+1})_{1\le i<n},\,x_n)\\
 D_n&((x_i-x_{i+1})_{1\le i<n},\,x_{n-1}+x_n).
\end{array}
$$
Thus $\Lambda\notin\mathrm{FPP}$ if and only if $b_i>1$ for some $i$.

**Proof plan.**

1. Order the simple roots by the supplied Cartan type. Recover the coordinates by summing the successive differences backwards from the terminal coordinate. In type $D$, first solve the two terminal linear equations. Transfer the inequality through the resulting equality of pairings.

**Scope.** The Cartan type is supplied as a hypothesis. Lean also verifies the ordering of the coordinates and the absolute-coordinate table used in the paper. Identifications of the Cartans in individual real-form calculations remain to be established.
