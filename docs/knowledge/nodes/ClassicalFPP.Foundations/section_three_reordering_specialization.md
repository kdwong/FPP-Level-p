---
id: classical_fpp.section_three_reordering_specialization
title: Specialization of normalized sorting on generating sections
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.parameter_affine
source:
  spans:
  - artifact: classical-fpp-revised
    locator: Section 3, Lemma 3.11 and the polynomial Gram identity
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeReordering
  - ClassicalFPP.SectionThreeFormUniqueness
  - ClassicalFPP.SectionThreeMultiplicityReordering
  - ClassicalFPP.SectionThreeGramSpecialization
  - ClassicalFPP.DeformationGramIdentity
  declarations:
  - ClassicalFPP.SectionThree.form_congruence_at_closure_of_regular_parameters
  - ClassicalFPP.SectionThree.selected_quotient_indices_at_regular_limit
  - ClassicalFPP.SectionThree.NormalizedSortingComparison
  - ClassicalFPP.SectionThree.NormalizedSortingComparison.regular_congruence
  - ClassicalFPP.SectionThree.NormalizedSortingComparison.selected_quotient_indices_at_equality
  - ClassicalFPP.SectionThree.selected_quotient_indices_of_equal_spanning_gram
  - ClassicalFPP.SectionThree.selected_quotient_indices_of_spanning_gram_limit
  - ClassicalFPP.SectionThree.gram_coefficients_continuous_of_polynomial
  - ClassicalFPP.SectionThree.NormalizedSortingComparison.selected_quotient_indices_of_generating_sections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

**Definition.** Let $A$ be a unital associative complex algebra, with a specified map $a\mapsto a^\dagger$. Let $U,V,V'$ be complex vector spaces. For a parameter $t$, let $\pi_t$ and $\pi'_t$ be actions of $A$ on $V$ and $V'$. Fix maps $j:U\to V$, $j':U\to V'$, $P:V\to U$ and $P':V'\to U$ satisfying $Pj=P'j'=1_U$, and a sesquilinear form $b$ on $U$.

A normalized comparison consists of sesquilinear forms $h_t,h'_t$ and a complex linear map $R_t:V'\to V$ satisfying
$$
\begin{gathered}
h_t(\pi_t(a)x,y)=h_t(x,\pi_t(a^\dagger)y),\qquad
h'_t(\pi'_t(a)x,y)=h'_t(x,\pi'_t(a^\dagger)y),\\
h_t(jPx,y)=h_t(x,jPy),\qquad h'_t(j'P'x,y)=h'_t(x,j'P'y),\\
h_t(ju,jv)=h'_t(j'u,j'v)=b(u,v),\\
R_t\pi'_t(a)=\pi_t(a)R_t,\qquad R_tj'=j,\qquad PR_t=P'.
\end{gathered}
$$
The first argument of every sesquilinear form is conjugate linear.

**Proposition.** Suppose $V'=\operatorname{span}_{\mathbb C}\{\pi'_t(a)j'u:a\in A,\ u\in U\}$. Then
$$h'_t(x,y)=h_t(R_tx,R_ty)\qquad(x,y\in V').$$
Invertibility of $R_t$ is not required.

**Proof.** Orthogonality of the projections and normalization give $h_t(ju,y)=b(u,Py)$ and $h'_t(j'u,y)=b(u,P'y)$. Consequently the two forms $h'_t$ and $(x,y)\mapsto h_t(R_tx,R_ty)$ agree on $j'U\times V'$. Their adjoint identities imply agreement on $\pi'_t(A)j'U\times V'$. The spanning hypothesis gives equality on $V'\times V'$. $\square$

**Theorem.** Let $T$ be a topological space, $\Sigma\subseteq T$ and $t_0\in\overline\Sigma$. Let $J,J'$ be complex vector spaces with nondegenerate sesquilinear forms $H,H'$. Suppose $(f_i)_{i\in I}$ and $(f'_i)_{i\in I}$ span $J$ and $J'$. For each $i,j\in I$, suppose the functions $G_{ij},G'_{ij}:T\to\mathbb C$ are continuous at $t_0$ and satisfy
$$
G_{ij}(t_0)=H(f_i,f_j),\qquad G'_{ij}(t_0)=H'(f'_i,f'_j),\qquad
G'_{ij}(t)=G_{ij}(t)\quad(t\in\Sigma).
$$
Then there exists a complex linear isomorphism $e:J'\to J$ such that
$$e(f'_i)=f_i,\qquad H'(x,y)=H(ex,ey).$$
Thus $\dim_{\mathbb C}J'=\dim_{\mathbb C}J$. For Hermitian forms, the real quadratic forms $x\mapsto\operatorname{Re}H'(x,x)$ and $x\mapsto\operatorname{Re}H(x,x)$ have equal positive and negative indices.

**Proof.** Continuity and $t_0\in\overline\Sigma$ imply equality of the Gram coefficients at $t_0$. Let $F=\mathbb C^{(I)}$ be the vector space of finitely supported families, and define the surjections $q:F\to J$ and $q':F\to J'$ by $q(c)=\sum_i c_if_i$ and $q'(c)=\sum_i c_if'_i$. Equality of Gram coefficients gives $H(qc,qd)=H'(q'c,q'd)$ for all $c,d\in F$. Surjectivity and nondegeneracy imply $\ker q=\ker q'$. The resulting quotient isomorphism has the required values and preserves the forms. The assertions about dimensions and indices follow. $\square$

**Application to Lemma 3.11.** On regular parameters, the preceding proposition gives equality of Gram coefficients for corresponding enveloping generating sections. The existing polynomial Gram identity gives continuity of these coefficients along a continuous parameter line. The theorem therefore applies to the selected quotients at an equality of exponents. This argument does not assume that the ambient form is regular on the entire compact isotypic space at that equality. When the full compact matrix coefficients are regular, the separate specialization theorem requires invertibility only on the specified compact space at $t_0$.

**Scope.** The comparison specifies the generic actions, normalized forms, compact embeddings and sorting maps independently of the congruence conclusion. The selected parabolic families must supply these data, the generating sections and the accumulation of regular parameters at the chosen equality. No theorem asserting those representation-theoretic identifications is added here.
