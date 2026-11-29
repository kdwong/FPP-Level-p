# Appendix A. Spherical and real-rank-one refinements in type B

[Paper contents](../topics.md) · [Proof obligations](admissions.md)

<a id="result-a-1"></a>

## Corollary A.1 — Spherical orthogonal modules in type B

**Statement.** For $q\ge1$ and $m\ge0$, let $J$ be a spherical irreducible module for $\mathrm{SO}_0(q+2m+1,q)$ with real infinitesimal character outside the fundamental parallelepiped. Its invariant form, positive on the fixed line, has a negative vector on a constituent of $\mathfrak p$. The assertion also applies to modules admitting a proper weakly good realization.

**Proof plan.**

1. The residual group is the whole group, $U=\mathbf1$, $d=2m+1$, and the coordinates are $x_1\ge\cdots\ge x_q\ge0$ together with $1/2,3/2,\ldots,m-1/2$. For an ordinary gap the fixed string is low. Each high line has $x_i>m+1/2$, every moving–fixed difference exceeds one, and moving sums exceed one.
2. At a terminal violation the fixed string is empty and all $x_i>1/2$. Apply 8.4 with every line moving in this case and with just the high lines moving in the ordinary-gap case.

**Verification required.** Check $q=1$ and $m=0$, and identify the negative local type with a constituent of the actual ambient isotropy representation.

**Direct dependencies.** [Lemma 8.3](08.md#result-8-3), [Proposition 8.4](08.md#result-8-4), [Lemma 2.1](02.md#result-2-1), [The classical root inequalities](../staged/ClassicalFPP.Foundations/roots.md).

### Lean verification


Proposed declaration · `ClassicalFPP.sphericalTypeBNegativeOnIsotropy`. The Lean proof is outstanding.

Manuscript pp. 39. Full entry in the [dependency graph source](../staged/ClassicalFPP.AppendixA/result_a_1.md).

<a id="result-a-2"></a>

## Theorem A.2 — Nonunitarity in even-dimensional real hyperbolic rank one

**Statement.** For $n\ge1$, every nonunitarizable irreducible Hermitian module with real infinitesimal character for $\operatorname{Spin}_0(2n,1)$ or $\mathrm{SO}_0(2n,1)$ has opposite signs on a lowest compact type $V_\mu$ and on an occurring constituent of $V_\mu\otimes\mathfrak p$.

**Proof plan.**

1. Normalize the form on $V_\mu$, equip the full Clifford spinor $S$ with its positive compact form, and apply the symmetric Dirac operator $D$ to $v\in V_\gamma\subset V_\mu\otimes S$. Then $(Dv,Dv)=(\|\gamma+\rho_K\|^2-\|\Lambda\|^2)(v,v)$ and $Dv\in(\mathfrak p V_\mu)\otimes S$.
2. A nonunitary module is nontempered and has real exponent $\nu>0$. For $n\ge2$ let $b=(b_1,\ldots,b_{n-1})$ be its dominant compact inducing weight. If $b$ is integral with $j$ positive entries, set $t=n-j-1/2$. Rank-one complementary-series unitarity and endpoint unitarity imply $\nu>t$. Use $\mu=(b,0)$ and $\gamma=(b_1-1/2,\ldots,b_j-1/2,(1/2)^{n-j})$, which gives $t^2-\nu^2<0$.
3. For half-integral $b$ take $\mu=(b,1/2)$ and $\gamma=(b_1-1/2,\ldots,b_{n-1}-1/2,0)$, giving $-\nu^2<0$. Prove occurrence by orthogonal branching and minuscule tensoring. In rank $n=1$ the circle weights give $1/4-\nu^2$ in the integral series and $-\nu^2$ in the genuine series. A negative vector in $(\mathfrak pV_\mu)\otimes S$ gives one in an occurring compact isotypic component of $\mathfrak pV_\mu$.

**Verification required.** Use the diagonal spin cover for the Dirac module, prove that the chosen lowest types survive in the Langlands quotient, and invoke endpoint unitarity only for the integral series.

**Direct dependencies.** [Parthasarathy's Dirac square](../staged/ClassicalFPP.Foundations/dirac.md), [Rank-one unitarity at the endpoint](../staged/ClassicalFPP.Foundations/endpoint.md), [Normalized induced modules in the compact picture](../staged/ClassicalFPP.Foundations/standard.md), [Finite-dimensional compact tensor and branching rules](../staged/ClassicalFPP.Foundations/branching.md), [Invariant Hermitian forms and their restrictions](../staged/ClassicalFPP.Foundations/forms.md), [All lowest types and their first noncompact level](../staged/ClassicalFPP.Foundations/level.md).

### Lean verification


Proposed declaration · `ClassicalFPP.evenHyperbolicNonunitaryFirstLevel`. The Lean proof is outstanding.

Manuscript pp. 39–40. Full entry in the [dependency graph source](../staged/ClassicalFPP.AppendixA/result_a_2.md).
