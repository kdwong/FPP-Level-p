---
id: classical_fpp.result_4_10
title: Proposition 4.10 — Detection when all moving lines are trivial
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.result_3_8
- classical_fpp.result_3_10
- classical_fpp.result_3_12
- classical_fpp.result_4_3
- classical_fpp.result_4_6
- classical_fpp.result_4_7
- classical_fpp.result_4_8
- classical_fpp.result_4_9
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 16, Proposition 4.10
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The initial representation is an irreducible quotient of the enlarged standard module in dominant
    order with the specified lowest compact type. Such a quotient exists when the type is lowest in the standard
    module. The same quotient family admits the prescribed normalized operators for every compatible order
    on the closed ray. Multiplicity one determines each quotient up to unique isomorphism over its standard
    module. Transfer to the ambient module uses the stated product and bottom-layer identifications.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourProposition410Proof
  - ClassicalFPP.SectionFourTrivialFirstLevel
  declarations:
  - ClassicalFPP.SectionFour.original_proposition410
  - ClassicalFPP.SectionFour.proposition410_prescribed_family
  - ClassicalFPP.SectionFour.exists_proposition410_on_lowest
  - ClassicalFPP.SectionFour.proposition410_trivialLine_first_level
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# Detection when all moving lines are trivial

**Statement.** Let $G=\mathrm{Sp}(2n,\mathbb R)$ and $K=U(n)$. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. Normalize the invariant form to be positive on $X_{\leq\mathfrak p}$. Choose an absolute spectral gap $(\ell,h)$ with $0\leq\ell<h-1$, $h$ an absolute spectral coordinate, and no absolute spectral coordinate strictly between $\ell$ and $h$. Write $c_i$ for the signed contents of [[node:classical_fpp.result_4_1|Lemma 4.1]], $P=\#\{i:c_i>1/2\}$, $Q=\#\{i:c_i<-1/2\}$, $n_0=n-P-Q$, and $\kappa_0=P-Q$. In the central datum of [[node:classical_fpp.result_4_4|Lemma 4.4]] the lowest weight is $\mu^0=(1^{s+j},0^b,(-1)^s)$, with $s$ discrete series planes of lowest circle degree two, $j$ sign lines and $b$ trivial lines. Assume all moving lines of this datum have trivial character. Retain the maximal upper plateau of $p$ entries $\kappa_0+1$ ending at $P$ (take $p=0$ if absent). Retain also its $q$ negative exterior absolute sites $X_i=n_0+2r_i+\epsilon_i\leq n_0+2p+1$, in increasing order, with $\epsilon_i\in\{0,1\}$. Put $m=p-q$, $A=m+1$, $R=s+q$. Let $k_1\leq\cdots\leq k_R$ be the plane degrees, two on the original planes and $2\gamma_i+1$ on each pair of [[node:classical_fpp.result_4_6|Lemma 4.6]]. Set $N=m+2R+j+b$ and $\eta=(A^{m+R+j},(A-1)^b,A-k_1,\ldots,A-k_R)$. The other inducing factors are $j$ lines of parity $A$, $b$ lines of parity $A-1$, and the holomorphic discrete series $H_m$ of $\mathrm{Sp}(2m,\mathbb R)$ of lowest type $\det^A$ (with $H_0=1$). Move the nonempty set of central lines with $x_i\geq h$. Some constituent $V_\tau$ of $V_\eta\otimes\operatorname{Sym}^2\mathbb C^N$ with $\tau_1\leq A+1$ satisfies [[node:classical_fpp.result_3_12|Theorem 3.12]] and (3.3).

**Proof.**

1. Order the dominant representatives of the real exponents. The separating inequalities preserve the zero Levi for $v\geq 0$. At zero choose the irreducible quotient with lowest type $V_\eta$. The same tempered summand gives its continuation by the positive image theorem.
2. Multiplicity one determines the quotient up to a unique isomorphism commuting with the quotient maps. Reordering equal exponents crosses only roots of parameter zero, so the normalized comparisons in the two directions are inverse to one another.
3. Project to this summand before the first comparison. Twist the initial relative operator by the common determinant character, normalize the successive wall operators on their least compact types and use induction in stages. The long product has the kernel of the selected quotient map.
4. Use the single possible change of fiber to bound all local types. For moving exponents verify $x>A$, $x\pm t_i>(k_i+1)/2$, and $x\pm y>1$ on fixed lines.
5. Subtract the Cartan-component eigenvalue from the tensor Casimir and evaluate on the square of a moving line. Its parity gives a nonzero result.
6. Check that restoring the exterior shift preserves both dominance and horizontal-strip occurrence. $\square$

**Scope.** The initial representation is an irreducible quotient of the enlarged standard module in dominant order with the specified lowest compact type. Such a quotient exists when the type is lowest in the standard module. The same quotient family admits the prescribed normalized operators for every compatible order on the closed ray. Multiplicity one determines each quotient up to unique isomorphism over its standard module. Transfer to the ambient module uses the stated product and bottom-layer identifications.

**Existing declarations.** `ClassicalFPP.SectionFour.OrderedPlateauFlag.descending`, `ClassicalFPP.SectionFour.prescribed_twisted_initial`, `ClassicalFPP.SectionFour.prescribed_enlarged_normalization`, `ClassicalFPP.SectionFour.prescribed_long_selected_projection`, `ClassicalFPP.SectionFour.enlarged_initial_quotient`, `ClassicalFPP.SectionFour.enlarged_prescribed_intertwiners`, `ClassicalFPP.SectionFour.enlarged_langlands_family`, `ClassicalFPP.SectionFour.ordered_standard_equivalence`, `ClassicalFPP.SectionFour.enlarged_all_ordered_intertwiners`, `ClassicalFPP.SectionFour.moving_trivial_line_bounds`, `ClassicalFPP.SectionFour.moving_line_sum_gt_one`, `ClassicalFPP.SectionFour.transition_scalar_regular_ne_zero`, `ClassicalFPP.SectionFour.trivial_line_detection_coefficient_ne_zero`, `ClassicalFPP.SectionFour.exists_detected_summand`, `ClassicalFPP.splitSymplectic_local_line_degrees`, `ClassicalFPP.splitSymplectic_local_plane_line_spread`, `ClassicalFPP.splitSymplectic_local_end_interlacing`.

**Direct dependencies.** [[node:classical_fpp.result_3_8|Remark 3.8]], [[node:classical_fpp.result_3_10|Lemma 3.10]], [[node:classical_fpp.result_3_12|Theorem 3.12]], [[node:classical_fpp.result_4_3|Proposition 4.3]], [[node:classical_fpp.result_4_6|Lemma 4.6]], [[node:classical_fpp.result_4_7|Lemma 4.7]], [[node:classical_fpp.result_4_8|Lemma 4.8]], [[node:classical_fpp.result_4_9|Lemma 4.9]], [[node:classical_fpp.section_four_proofs|Signed contents, central weights and local constants in Section 4]].

[Paper, p. 16](../../../../paper/FPP_Classical_Revised.pdf#page=16) · [TeX source, line 837](../../../../paper/FPP_Classical_Revised.tex#L837).
