---
id: classical_fpp.result_2_8
title: Theorem 2.8 — Residual deformation and a negative first-level type
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.result_2_2
- classical_fpp.result_2_7
- classical_fpp.bottom
- classical_fpp.compact
- classical_fpp.forms
- classical_fpp.image
- classical_fpp.matrix
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 5–6, Theorem 2.8
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: For each family prove (D1)–(D5) on the entire ray. In particular the rank identity concerns the irreducible
    constituent at reducibility parameters. Polynomial dependence, the invariant positive compact metric used for
    $M_z$, and the normalization on $U$ are required for the sign argument.
---

# Residual deformation and a negative first-level type

**Statement.** Let $Z=Z_{\rm res}\boxtimes Z_u$ correspond to $X$ on a $\theta$-stable Levi up to a finite central isogeny. Put $S(v)=I_P(\sigma,\nu_0+vz)$ on the residual group for $v\ge0$. Assume **(D1)** a fixed lowest type $U$ has multiplicity one in $S(v)$, its irreducible Langlands constituent is $J(v)$, and $J(0)=Z_{\rm res}$. **(D2)** the long operator factors as $A(v)=C(v)B(v)$, with the first part taken inside a Levi $L_0$ containing the moving general linear block and the fixed factors, $z|_{[\mathfrak l_0,\mathfrak l_0]}=0$, equal exponents grouped on each face, and every reordering satisfying [[node:classical_fpp.result_2_7|Lemma 2.7]] on the selected summand. **(D3)** $J(v)$ has a nondegenerate invariant Hermitian form for every $v$. **(D4)** for some $\tau\subset U\otimes\mathfrak p_{\rm res}$ the map $\Phi_z(Y\otimes w)=z(Y_a)\phi(w)$ is nonzero on the $\tau$-isotypic component. **(D5)** each rank-one factor of $C(v)$ is regular and injective on every local compact type that can contribute to $\tau$. The form on $J(0)$ normalized positively on $U$ has a negative vector of type $\tau$. If $\mu$ is the corresponding ambient lowest weight and $\Delta=\operatorname{hw}(\tau)-\operatorname{hw}(U)$, then $K$-dominance of $\mu+\Delta$ and $V_{\mu+\Delta}\subset V_\mu\otimes\mathfrak p$ give opposite signs on $V_\mu$ and $X[\mu+\Delta]$.

**Proof plan.**

1. Identify the compact-picture matrix of the internal factor $B(v)$ with one fixed matrix $B$. By (D5) and induction in stages $C(v)$ is injective on $(\operatorname{im}B)[\tau]$. Apply the Langlands image theorem and [[node:classical_fpp.result_2_7|Lemma 2.7]] to obtain $[J(v):\tau]=\operatorname{rank}A_\tau(v)=\operatorname{rank}B_\tau$ for all $v$, including singular faces.
2. Write $J(v)=N/M$ as a subquotient of $S(v)$. Multiplicity one puts $U$ in $N$ and excludes it from $M$. Thus $T(v)=U(\mathfrak l_{\rm res})U$ maps onto $J(v)$. Pull the normalized form back to $T(v)$.
3. At $v_0$ choose a basis of the quotient isotypic space among $w_i(v_0)=P_\tau\pi_{v_0}(D_i)u_i$. Its Gram entries nearby are $\langle u_i,P_U\pi_v(D_i^\dagger)P_\tau\pi_v(D_j)u_j\rangle$, polynomial in $v$. Their determinant remains nonzero in a neighborhood of $v_0$; the rank equality makes these vectors a basis there. Local constancy of inertia gives constancy on the ray.
4. Write $\pi_v(Y)=\pi_0(Y)+vM_z(Y)$ for real $Y$. Real multiplication is self-adjoint in the fixed positive compact metric. For $w=P_\tau\pi_v(Y)u$ the norm for the pulled-back form is $-v^2\|P_\tau M_z(Y)u\|^2+O(v)$. [[node:classical_fpp.result_2_2|Lemma 2.2]] and (D4) give a strictly negative leading coefficient for some $Y,u$. Transfer the resulting negative index to $v=0$.
5. Tensor with the same nonisotropic lowest-type vector in $Z_u$ and apply bottom-layer signature transfer. The two ambient dominance and tensor-occurrence conditions identify an actual first-level type.

**Verification required.** For each family prove (D1)–(D5) on the entire ray. In particular the rank identity concerns the irreducible constituent at reducibility parameters. Polynomial dependence, the invariant positive compact metric used for $M_z$, and the normalization on $U$ are required for the sign argument.

**Direct dependencies.** [[node:classical_fpp.result_2_2|Lemma 2.2]], [[node:classical_fpp.result_2_7|Lemma 2.7]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]], [[node:classical_fpp.image|The image of the normalized long intertwiner]], [[node:classical_fpp.matrix|Constant rank and Hermitian inertia]].

Proposed declaration · `ClassicalFPP.negative_first_level_of_residual_deformation`. The Lean proof is outstanding.

Manuscript pp. 5–6. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/02.md#result-2-8).
