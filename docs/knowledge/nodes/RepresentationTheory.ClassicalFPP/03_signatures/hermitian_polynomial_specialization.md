---
id: classical_fpp.hermitian_polynomial_specialization
title: Positivity under polynomial Hermitian specialization
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.orthogonal_hermitian_restriction
source:
  spans:
  - artifact: proof-classicalfpp-hermitianhomologysignature
    locator: line 35, ClassicalFPP.homologyHermitianForm_inertia
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HermitianPolynomialSpecialization
  - ClassicalFPP.PolynomialCycleSpecialization
  - ClassicalFPP.PolynomialCycleRank
  - ClassicalFPP.HermitianHomologySpecialization
  - ClassicalFPP.HomologySignatureIndex
  - ClassicalFPP.HermitianHomologySignature
  declarations:
  - ClassicalFPP.polynomial_eval_zero_nonnegative
  - ClassicalFPP.positive_of_polynomial_specialization
  - ClassicalFPP.exists_polynomial_cycle_of_minor
  - ClassicalFPP.polynomial_cycle_pairing_nonnegative_of_rank_le
  - ClassicalFPP.differentialRanks_eq_of_exact_off_degree
  - ClassicalFPP.homologyHermitianForm_apply_class
  - ClassicalFPP.homologyHermitianForm_nondegenerate_iff
  - ClassicalFPP.homologyHermitianForm_nondegenerate_of_perfect
  - ClassicalFPP.homologyHermitianForm_positive_of_polynomial_cycles
  - ClassicalFPP.signature_indices_of_isotropic_reduction
  - ClassicalFPP.homologyHermitianForm_inertia
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Positivity under polynomial Hermitian specialization

**Statement.** Let $b$ be a nondegenerate Hermitian form on a complex vector space $V$. Suppose that for every $v\in V$ there is a real polynomial $p_v$ with $p_v(0)=b(v,v)$ such that for every $\varepsilon>0$ there is a $t\in(0,\varepsilon)$ with $p_v(t)\geq 0$. Then $b$ is positive definite.

Let $M(T)$ and $A(T)$ be real polynomial matrices of sizes $m\times n$ and $n\times n$, respectively. Suppose that for every $\varepsilon>0$ there exists $t\in(0,\varepsilon)$ such that $\operatorname{rank}M(t)\leq \operatorname{rank}M(0)$ and $x^{\mathsf T}A(t)x\geq0$ for all $x\in\ker M(t)$. Then $x^{\mathsf T}A(0)x\geq0$ for all $x\in\ker M(0)$.

For two finite cochain complexes on the same terms $V^0,\ldots,V^N$, assume that each is exact in every degree except possibly $S$, where $0\leq S\leq N$. Then the corresponding differentials have equal ranks.

Let $U\xrightarrow{f}V\xrightarrow{g}W$ be a short complex of complex vector spaces. Suppose a Hermitian form $b$ on $V$ and a sesquilinear pairing $e$ on $U\times W$ satisfy $b(fu,v)=e(u,gv)$ for all $u\in U$ and $v\in V$. Then $b$ induces a Hermitian form on $\ker(g)/\operatorname{im}(f)$. This form is nondegenerate precisely when the radical of $b|_{\ker(g)\times\ker(g)}$ equals $\operatorname{im}(f)$. In particular it is nondegenerate if $b$ is left-separating and the map $u\mapsto e(u,-)$ onto the full linear dual $W^*$ is surjective. If the form is nondegenerate and for every $z\in\ker(g)$ there exists $x\in\ker M(0)$ satisfying $b(z,z)=x^{\mathsf T}A(0)x$ for matrices satisfying the foregoing hypotheses, the induced form is positive definite.

Let $B$ be a totally isotropic subspace of a finite-dimensional vector space $V$ with a nondegenerate symmetric bilinear form over an ordered field. The positive and negative inertia indices of the induced form on $B^\perp/B$ are each the corresponding index on $V$ minus $\dim B$. In the finite-dimensional short complex above, under the same separating and surjectivity hypotheses, the real inertia indices on homology are therefore the respective indices of $\operatorname{Re} b$ minus $\dim_{\mathbb R}\operatorname{im} f$.

**Proof plan.**

1. Let $p$ be a real polynomial with nonnegative values at arbitrarily small positive arguments. Write $p(T)=p(0)+Tq(T)$. The sum of the absolute values of the coefficients of $q$ bounds $|q(t)|$ for $0\leq t\leq 1$.
2. Suppose that $p(0)<0$, and let $M$ be this bound. For $0<t<\min(1,-p(0)/(M+1))$ one has $tq(t)\leq tM<-p(0)$. Thus $p(t)<0$ throughout that interval, contrary to the hypothesis. Applying the conclusion to each $p_v$ proves that $b(v,v)\geq0$ for all $v$.
3. A nonnegative Hermitian form has radical equal to its null space. Nondegeneracy therefore gives strict positivity on each nonzero vector.
4. Let $r=\operatorname{rank}M(0)$. Choose constant matrices $P$ and $Q$ with $QM(0)P=I_r$. Put $D(T)=QM(T)P$ and $\delta(T)=\det D(T)$. For $x\in\ker M(0)$ the polynomial vector
   $w(T)=\delta(0)^{-1}\bigl(\delta(T)x-P\operatorname{adj}(D(T))QM(T)x\bigr)$
   satisfies $w(0)=x$ and $QM(T)w(T)=0$. The determinant remains nonzero at sufficiently small positive $t$ by the polynomial estimate in step 1. At each such $t$ where the rank hypothesis holds, the equality $\operatorname{rank}(QM(t))=\operatorname{rank}M(t)=r$ implies $\ker(QM(t))=\ker M(t)$. Thus $w(t)^{\mathsf T}A(t)w(t)$ is nonnegative for arbitrarily small positive $t$. Step 1 gives the required inequality.
5. The adjointness identity makes each boundary orthogonal to every cycle. Hermitian symmetry gives orthogonality in the other argument as well. Hence the form passes to the quotient by the boundaries, and its radical is the quotient of the radical on cycles by the boundaries. For the nondegeneracy assertion, a cycle in the radical defines a linear functional vanishing on $\ker(g)$. Write it as $\varphi\circ g$ and choose $u$ with $e(u,-)=\varphi$. Adjointness and the separating property of $b$ identify the cycle with $fu$. Step 4 gives nonnegativity on the cycle representatives. Step 3 then gives positive definiteness on homology.
6. Let $P$ be a subspace of maximal positive dimension for the form on $V$. The subspace $P\cap B^\perp$ maps injectively into $B^\perp/B$, with positive definite image, and has dimension at least $\dim P-\dim B$. The analogous argument applies to a subspace of maximal negative dimension. The two bounds are equalities because the quotient form is nondegenerate and $\dim(B^\perp/B)=\dim V-2\dim B$.
7. In the short complex, vanishing of $\operatorname{Re}b(v,-)$ on the cycles implies vanishing of $b(v,-)$ there by evaluation at $iz$ as well as at $z$. The factorization through $g$ used in step 5 then identifies the real orthogonal complement of the cycles with the boundaries. Thus the real part of the Hermitian form on homology is the form obtained by the isotropic reduction in step 6.
8. Exactness in degree $j$ gives $\operatorname{rank}d_{j-1}+\operatorname{rank}d_j=\dim V^j$. This identity determines the ranks below $S$ by ascending induction from degree $0$, and it determines the ranks from $S$ upward by descending induction from the zero outgoing differential in degree $N$. $\square$

**Scope.** Application to cohomological induction requires polynomial coordinates for the relative multiplicity complexes and nondegeneracy of the resulting form. Exactness away from the middle degree at the parameters under comparison supplies the differential rank bound.
