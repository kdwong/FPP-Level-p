---
id: classical_fpp.spin_compact_transition
title: The complete compact half-spin transition
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.compact_section_evaluation
- classical_fpp.spin_residual
- classical_fpp.spin_end_algebra
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 46, Lemma 7.1
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinCompactTransition
  - ClassicalFPP.SpinCompactRealization
  declarations:
  - ClassicalFPP.SpinClifford.evaluationFibreEquiv
  - ClassicalFPP.SpinClifford.evaluationFibreEquiv_apply
  - ClassicalFPP.SpinClifford.endFibreMap_toLinearMap
  - ClassicalFPP.SpinClifford.endSectionMap_leftSection
  - ClassicalFPP.SpinClifford.endSectionMap_eq
  - ClassicalFPP.SpinClifford.endMultiplicity_finrank
  - ClassicalFPP.SpinClifford.eq_endSectionMap_of_evaluation
  - ClassicalFPP.SpinClifford.endSectionMap_ne_zero
  - ClassicalFPP.SpinClifford.endSectionMapOn_eq
  - ClassicalFPP.SpinClifford.endSectionMapOn_ne_zero
  - ClassicalFPP.SpinClifford.endSectionMapOn_intertwiner_neg
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The complete compact half-spin transition

**Statement.** Let $K=\operatorname{Spin}(E)$ for a positive even-dimensional Euclidean space $E$, fix a unit vector $e_0$, and put $M=\operatorname{Spin}(e_0^\perp)$. Let $\Delta^{\pm\varepsilon}$ be the half-spin spaces for the fixed normalized volume, where $\varepsilon^2=1$, and write $\mu_\varepsilon$ for the $K$-action on $\Delta^\varepsilon$. Let $c(v)$ denote Clifford multiplication, with $c(v)^2=-\langle v,v\rangle$. Fix an $M$-isomorphism $\phi:\Delta^{-\varepsilon}|_M\simeq\sigma$. The calculated Clifford end expression lifts to the complete compact map

$$T_x(v)(k)=x\phi\bigl(c(e_0)\mu_\varepsilon(k^{-1})v\bigr),\qquad T_x=xT_1.$$

The map $T_x$ is nonzero for $x\ne0$. In finite dimension, $\dim\operatorname{Hom}_K(\Delta^\varepsilon,\operatorname{Coind}_M^K\sigma)=1$. Every compact intertwiner with the calculated evaluation at $1$ equals $T_x$. An irreducible $\sigma$ and a nonzero occurrence of $\Delta^{-\varepsilon}$ supply $\phi$ by evaluation. For compact subrepresentations $W,W'$ containing the image of $T_1$, denote the corresponding corestrictions by $T_x^W,T_x^{W'}$. If $J:W\to W'$ satisfies $JT_x^W=T_{-x}^{W'}$ for one $x\ne0$, then $JT_1^W=-T_1^{W'}$.

**Proof plan.**

1. Compose the residual Clifford isomorphism with $\phi$ and apply Frobenius reciprocity. Use the proved end-expression identity and the one-dimensional residual intertwiner space. Restrict the image to $W$; cancel the nonzero scalar $x$ in the stated relation. $\square$

**Scope.** The last implication assumes the opposite-parameter relation for $J$. Its identification with the actual normalized principal-series intertwiner, the fixed Weyl identification, and all spectator and branching copies remain necessary for [[node:classical_fpp.result_7_1|Lemma 7.1]].
