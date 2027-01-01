---
id: classical_fpp.section_four_plane
title: Highest-weight component, normalized action, and derived plane vanishing
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 29, Lemma 4.9
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourPlaneCasimir
  - ClassicalFPP.SectionFourPlaneHighestWeight
  - ClassicalFPP.SectionFourPlaneSource
  - ClassicalFPP.SectionFourPlaneDetection
  - ClassicalFPP.SectionFourPlaneIrreducible
  - ClassicalFPP.SectionFourPlaneWeights
  - ClassicalFPP.SectionFourPlaneTransition
  - ClassicalFPP.SectionFourPlaneNormalization
  - ClassicalFPP.SectionFourPlaneParabolic
  - ClassicalFPP.SectionFourPlaneFiberSpectrum
  - ClassicalFPP.SectionFourPlaneLevi
  - ClassicalFPP.SectionFourPlaneFiberEvaluation
  - ClassicalFPP.SectionFourPlaneDerived
  - ClassicalFPP.SectionFourPlaneOpposite
  - ClassicalFPP.SectionFourPlaneOppositeEvaluation
  - ClassicalFPP.SectionFourPlaneMultiplicity
  - ClassicalFPP.SectionFourPlaneCompactMultiplicity
  - ClassicalFPP.SectionFourPlaneCompactIntegration
  - ClassicalFPP.SectionFourPlaneCompactTransition
  declarations:
  - ClassicalFPP.SectionFour.RealPlane.sourceCasimir_eq_six
  - ClassicalFPP.SectionFour.RealPlane.compact_sl2
  - ClassicalFPP.SectionFour.RealPlane.compact_sl2_spans
  - ClassicalFPP.SectionFour.RealPlane.compactCasimir_eq_degree
  - ClassicalFPP.SectionFour.RealPlane.sourceHighest_primitive
  - ClassicalFPP.SectionFour.RealPlane.activeCoordinate_second_lowering
  - ClassicalFPP.SectionFour.RealPlane.targetHighest_lowering_evaluation
  - ClassicalFPP.SectionFour.RealPlane.targetHighest_primitive
  - ClassicalFPP.SectionFour.RealPlane.eigenline_in_lieSpan
  - ClassicalFPP.SectionFour.RealPlane.generated_highest_irreducible
  - ClassicalFPP.SectionFour.RealPlane.cyclic_weight_eigenspace_eq_span
  - ClassicalFPP.SectionFour.RealPlane.cyclic_weight_finrank_eq_one
  - ClassicalFPP.SectionFour.RealPlane.targetSubmodule_irreducible
  - ClassicalFPP.SectionFour.RealPlane.targetSubmodule_fiber_weight_dimensions
  - ClassicalFPP.SectionFour.RealPlane.targetSubmodule_planeDerived_weights_vanish
  - ClassicalFPP.SectionFour.RealPlane.targetSubmodule_crossCasimir
  - ClassicalFPP.SectionFour.RealPlane.normalizedPlaneEvaluation_on_target
  - ClassicalFPP.SectionFour.RealPlane.normalizedPlaneEvaluation_nonzero_on_target
  - ClassicalFPP.SectionFour.RealPlane.nilradical_halfTrace
  - ClassicalFPP.SectionFour.RealPlane.normalized_plane_line_parameters
  - ClassicalFPP.SectionFour.RealPlane.planeNilradicalAdjoint_intertwines
  - ClassicalFPP.SectionFour.RealPlane.normalizedPlaneInducingAction_part
  - ClassicalFPP.SectionFour.RealPlane.middle_eigenvector_in_extremal_span
  - ClassicalFPP.SectionFour.RealPlane.plane_sl2
  - ClassicalFPP.SectionFour.RealPlane.plane_sl2_spans
  - ClassicalFPP.SectionFour.RealPlane.planeSymmetricPart_eq_roots
  - ClassicalFPP.SectionFour.RealPlane.planeSymmetricPart_cartan
  - ClassicalFPP.SectionFour.RealPlane.planeEvaluation_range_extremal
  - ClassicalFPP.SectionFour.RealPlane.detectionEvaluation_cartan
  - ClassicalFPP.SectionFour.RealPlane.derivedPlaneEvaluation_cartan
  - ClassicalFPP.SectionFour.RealPlane.derivedPlaneEvaluation_vanishes_on_target
  - ClassicalFPP.SectionFour.RealPlane.fullPlaneInducingEvaluation_tmul
  - ClassicalFPP.SectionFour.RealPlane.fullPlaneInducingEvaluation_on_target
  - ClassicalFPP.SectionFour.RealPlane.oppositePlaneParabolicPart_halfTrace
  - ClassicalFPP.SectionFour.RealPlane.normalizedOppositePlaneInducingAction_part
  - ClassicalFPP.SectionFour.RealPlane.oppositePlaneInducingEvaluation_tmul
  - ClassicalFPP.SectionFour.RealPlane.oppositePlaneInducingEvaluation_on_target
  - ClassicalFPP.SectionFour.RealPlane.realPlane_inducing_evaluations
  - ClassicalFPP.SectionFour.RealPlane.plane_fiber_positive_eigenline
  - ClassicalFPP.SectionFour.RealPlane.targetMap_zero_off_overlap
  - ClassicalFPP.SectionFour.RealPlane.jointTargetMap_zero_of_positive_zero
  - ClassicalFPP.SectionFour.RealPlane.jointTargetMap_scalar
  - ClassicalFPP.SectionFour.RealPlane.jointTargetMap_finrank_one
  - ClassicalFPP.SectionFour.RealPlane.plane_compactIntertwiner_cartan
  - ClassicalFPP.SectionFour.RealPlane.plane_group_reflection_reverses_cartan
  - ClassicalFPP.SectionFour.RealPlane.plane_compactIntertwiner_scalar
  - ClassicalFPP.SectionFour.RealPlane.plane_compactIntertwiner_finrank_one
  - ClassicalFPP.SectionFour.RealPlane.actualCompactLieSubmodule_invariant
  - ClassicalFPP.SectionFour.RealPlane.actualCompactLieSubmodule_has_smooth_subrepresentation
  - ClassicalFPP.SectionFour.RealPlane.actualCompactLieHom_intertwines
  - ClassicalFPP.SectionFour.RealPlane.plane_normalized_action_intertwines
  - ClassicalFPP.SectionFour.RealPlane.plane_section_actions_of_inducing_evaluations
  - ClassicalFPP.SectionFour.RealPlane.plane_compactSection_transition
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  verdict: The target component, its evaluation, irreducibility, weights, Casimir scalar, and both parabolic normalizations are proved. The two inducing evaluations, full group-intertwiner multiplicity, integration from actual orbit differentials, and transition on sections are proved under the explicit generation, differential, reflection and evaluation hypotheses. For the discrete series plane the two orientations are proved separately under the stated existence and normalization hypothesis for the intertwining family.
---

# The real-plane component

Let $M=\mathrm{Mat}_{3\times3}(\mathbb C)$, with indices $0,1,2$, and let $E_{ab}$ denote the standard matrix units. Put
```math
\mathfrak g=\mathfrak{so}_3(\mathbb C),\qquad
S=\{Y\in M:Y^{\mathsf T}=Y,\ \mathrm{tr}(Y)=0\}.
```
The action of $\mathfrak g$ on $S$ is $X\cdot Y=XY-YX$. Write
```math
A=E_{01}-E_{10},\quad B=E_{02}-E_{20},\quad C=E_{12}-E_{21},
\qquad H=-2iA,\quad E=B+iC,\quad F=-B+iC.
```
The compact weight normalization in the manuscript uses $-iA=H/2$; those weights are therefore one half of the $H$-weights below.
For a $\mathfrak g$-representation $U$, a highest vector of weight $\mu\in\mathbb C$ means a vector $v\ne0$ satisfying $Hv=\mu v$ and $Ev=0$. Let $L(v)$ denote the $\mathfrak g$-subrepresentation generated by $v$.

**Lemma.** The elements $H,E,F$ satisfy $[H,E]=2E$, $[H,F]=-2F$, $[E,F]=H$ and span $\mathfrak g$.

**Proof.** Matrix multiplication gives $[A,B]=-C$, $[A,C]=B$ and $[B,C]=-A$. Substitution proves the three bracket identities. Every $X\in\mathfrak g$ is $X_{01}A+X_{02}B+X_{12}C$, and
```math
A=\frac{i}{2}H,\qquad B=\frac{E-F}{2},\qquad C=-\frac{i}{2}(E+F).
```
Thus $H,E,F$ span $\mathfrak g$. $\square$

**Lemma.** If $v$ is a highest vector of weight $\mu$, then, for every integer $n\geq0$,
```math
\{w\in L(v):Hw=(\mu-2n)w\}=\mathbb C F^n v.
```
If $U$ is finite-dimensional and $\mu=N$ is a nonnegative integer, then $L(v)$ is irreducible. Its weights are exactly $N-2n$, for $0\leq n\leq N$, each with multiplicity one.

**Proof.** The $\mathfrak{sl}_2$ relations imply
```math
HF^n v=(\mu-2n)F^n v,\qquad
EF^{n+1}v=(n+1)(\mu-n)F^n v.
```
Consequently, the span of the vectors $F^n v$ is stable under $H,E,F$, and hence equals $L(v)$. The eigenvalues $\mu-2n$ are pairwise distinct. The directness of the sum of distinct eigenspaces therefore proves the displayed equality.

For $\mu=N\geq0$, the standard finite-dimensional $\mathfrak{sl}_2$ string identities give $F^n v\ne0$ for $0\leq n\leq N$ and $F^{N+1}v=0$. Thus these are exactly the weights, and each weight space is one-dimensional.

The operator
```math
\mathcal C=\frac14H^2+\frac12(EF+FE)
```
acts on every $F^n v$ by $N(N+2)/4$. Let $T$ be a nonzero invariant subspace of $L(v)$. The finite-dimensional $\mathfrak{sl}_2$ highest-vector theorem gives a highest vector $w\in T$ of a nonnegative integral weight $m$. Applying $\mathcal C$ to $w$ gives
```math
m(m+2)=N(N+2),\qquad (m-N)(m+N+2)=0.
```
Since $m+N+2>0$, it follows that $m=N$. The first assertion implies $w\in\mathbb C v$, so $v\in T$ and $T=L(v)$. This proves irreducibility. $\square$

Fix a positive integer $k$, a finite-dimensional irreducible $\mathfrak g$-representation $W$ with highest vector $v$ of weight $2k$, a complex vector space $D$, and a linear map $\phi:W\to D$ such that $\phi(v)\ne0$. Put
```math
v_2=\begin{pmatrix}1&i&0\\ i&-1&0\\0&0&0\end{pmatrix}\in S,
\qquad
\Phi_0(Y\otimes w)=Y_{22}\phi(w),
```
and give $S\otimes W$ the diagonal action. Define
```math
q=k(Fv_2\otimes v)-2(v_2\otimes Fv),\qquad T=L(q).
```

**Proposition.** The vector $q$ is a nonzero highest vector of weight $2(k+1)$, and
```math
\Phi_0(Fq)=8k\phi(v)\ne0.
```
The representation $T$ is irreducible. Its weights $2k$ and $-2k$ each have multiplicity one, and its weight spaces of weights $2(k+2)$ and $-2(k+2)$ are zero.

**Proof.** Direct matrix multiplication gives
```math
Hv_2=4v_2,\qquad Ev_2=0,
```
```math
Fv_2=\begin{pmatrix}0&0&2\\0&0&2i\\2&2i&0\end{pmatrix},\qquad
F^2v_2=\begin{pmatrix}-4&0&0\\0&-4&0\\0&0&8\end{pmatrix}.
```
In particular, the active coordinates of $v_2,Fv_2,F^2v_2$ are $0,0,8$, respectively. Applying the diagonal action to $q$ therefore gives $\Phi_0(Fq)=8k\phi(v)$. This proves $q\ne0$.

The highest-vector identities give
```math
Hq=2(k+1)q,\qquad Eq=4k(v_2\otimes v)-4k(v_2\otimes v)=0.
```
The preceding lemma proves irreducibility. The two weights $2k$ and $-2k$ occur at lowering indices $1$ and $2k+1$, respectively; both indices lie between $0$ and $2k+2$. Each therefore has multiplicity one. The remaining two specified weights lie outside the interval $[-2k-2,2k+2]$. Their weight spaces are zero. $\square$

For every $\mathfrak g$-representation $U$, write $\rho_U:\mathfrak g\to\mathrm{End}_{\mathbb C}(U)$ for its action and define its orthogonal Casimir by
```math
C_U=-\bigl(\rho_U(A)^2+\rho_U(B)^2+\rho_U(C)^2\bigr).
```
On $S\otimes W$, define
```math
\Omega=\rho_S(A)\otimes\rho_W(A)+
\rho_S(B)\otimes\rho_W(B)+\rho_S(C)\otimes\rho_W(C).
```

**Proposition.** The Casimir operators on $S,W,T$ are the scalars $6,k(k+1),(k+1)(k+2)$, respectively. Consequently,
```math
\Omega|_T=2-k.
```
For every $u\in\mathbb C$, the linear map
```math
D_u=\left(u+\frac32\right)\Phi_0-\frac12\Phi_0\Omega
```
satisfies
```math
D_u|_T=\left(u+\frac{k+1}{2}\right)\Phi_0|_T.
```
If $u+(k+1)/2\ne0$, then $D_u|_T\ne0$.

**Proof.** Substitution of $H,E,F$ gives $C_U=H^2/4+(EF+FE)/2$. The string identities in the first lemma yield the scalar $N(N+2)/4$ on a representation generated by a highest vector of weight $N$. This proves the assertions for $W$ and $T$. Direct calculation on traceless symmetric matrices gives $C_S=6$.

Expanding the diagonal action gives
```math
C_{S\otimes W}=C_S\otimes1+1\otimes C_W-2\Omega.
```
Restriction to $T$ proves
```math
\Omega|_T=\frac{6+k(k+1)-(k+1)(k+2)}2=2-k.
```
Substitution in the definition of $D_u$ gives the stated formula. The preceding proposition supplies a vector of $T$ on which $\Phi_0$ is nonzero, so the last assertion follows. $\square$

Define the parabolic Lie algebra and its nilradical by
```math
\mathfrak p=\{X\in M:X_{02}=X_{12}=0\},\qquad
\mathfrak n=\mathbb C E_{20}+\mathbb C E_{21}.
```
For $X\in\mathfrak p$, let $A_X$ be its upper left $2\times2$ block and put $c_X=X_{22}$. Given a Lie algebra representation $\sigma:\mathfrak{gl}_2(\mathbb C)\to\mathrm{End}_{\mathbb C}(D)$ and $x,t\in\mathbb C$, define the normalized inflated action by
```math
\delta_{x,t}(X)=\sigma(A_X)+
\left(t\,\mathrm{tr}(A_X)+xc_X+
\frac12\,\mathrm{tr}(\mathrm{ad}(X)|_{\mathfrak n})\right)1_D.
```
For $Y\in S$, put $W_Y=-Y_{02}B-Y_{12}C$ and $a_Y=Y+W_Y\in\mathfrak p$.

**Lemma.** The map $\delta_{x,t}$ is a Lie algebra representation. For every $Y\in S$,
```math
\frac12\,\mathrm{tr}(\mathrm{ad}(a_Y)|_{\mathfrak n})=\frac32Y_{22},
```
```math
\delta_{x,t}(a_Y)=\sigma\!\begin{pmatrix}Y_{00}&Y_{01}\\ Y_{10}&Y_{11}\end{pmatrix}
+\left(x-t+\frac32\right)Y_{22}\,1_D.
```
Replacing $t$ by $-t$ gives the relative parameter $x+t$.

**Proof.** In the ordered basis $E_{20},E_{21}$ of $\mathfrak n$, the adjoint action of $X$ is $c_X1-A_X^{\mathsf T}$. Its trace is $2c_X-\mathrm{tr}(A_X)$. The block projection and this adjoint action preserve brackets. The three scalar functionals in the definition of $\delta_{x,t}$ vanish on commutators; hence $\delta_{x,t}$ preserves brackets.

The upper left block of $a_Y$ equals that of $Y$, its last diagonal entry is $Y_{22}$, and tracelessness gives $\mathrm{tr}(A_{a_Y})=-Y_{22}$. Thus the adjoint trace is $3Y_{22}$. Substitution gives the formula. $\square$

Suppose, in addition, that $D$ is a representation $\rho_D$ of $\mathfrak{sl}_2(\mathbb C)$. Define
```math
h=\begin{pmatrix}0&-i\\ i&0\end{pmatrix},\qquad
e=\frac12\begin{pmatrix}1&i\\ i&-1\end{pmatrix},\qquad
f=\frac12\begin{pmatrix}1&-i\\-i&-1\end{pmatrix},
```
and write $hd,ed,fd$ for their actions on $d\in D$. Assume that $D$ is generated as a Lie algebra representation by nonzero vectors $d_+,d_-$ satisfying
```math
hd_+=kd_+,\quad fd_+=0,\qquad
hd_-=-kd_-,\quad ed_-=0.
```
Assume also that the original evaluation satisfies the Cartan identity
```math
\phi(Hw)=2h\phi(w)\qquad\text{for every }w\in W.
```
For $Y\in S$, define
```math
\Delta(Y)=\begin{pmatrix}
(Y_{00}-Y_{11})/2&Y_{01}\\ Y_{10}&(Y_{11}-Y_{00})/2
\end{pmatrix}\in\mathfrak{sl}_2(\mathbb C),
```
and define the linear map $B:S\otimes W\to D$ by
```math
B(Y\otimes w)=\rho_D(\Delta(Y))\phi(w).
```

**Lemma.** The matrices $h,e,f$ form a spanning $\mathfrak{sl}_2$-triple. For every $Y\in S$,
```math
\Delta(Y)=\left(\frac{Y_{00}-Y_{11}}2-iY_{01}\right)e+
\left(\frac{Y_{00}-Y_{11}}2+iY_{01}\right)f,
```
```math
\Delta([H,Y])=2[h,\Delta(Y)].
```

**Proof.** Matrix multiplication gives $[h,e]=2e$, $[h,f]=-2f$, and $[e,f]=h$. Every traceless matrix $X$ is $ae+bf+ch$, where
```math
a=X_{00}-\frac i2(X_{01}+X_{10}),\quad
b=X_{00}+\frac i2(X_{01}+X_{10}),\quad
c=\frac i2(X_{01}-X_{10}).
```
This proves spanning. Substitution proves the first formula for $\Delta$, using $Y_{10}=Y_{01}$. The upper left block of $H$ is $2h$, and its remaining row and column are zero. Taking the traceless part of the upper left block of $[H,Y]$ therefore gives $2[h,\Delta(Y)]$. $\square$

**Lemma.** The image of $\phi$ is contained in $\mathbb C d_++\mathbb C d_-$.

**Proof.** The defining relations imply
```math
he^n d_+=(k+2n)e^n d_+,\qquad
hf^n d_-=(-k-2n)f^n d_-
```
for every integer $n\geq0$. The spans of the two strings are invariant under $h,e,f$: the remaining root actions are
```math
fe^{n+1}d_+=-(n+1)(k+n)e^n d_+,\qquad
ef^{n+1}d_-=-(n+1)(k+n)f^n d_-.
```
The generation assumption therefore implies that the two strings span $D$. Since $k>0$, all the displayed eigenvalues are pairwise distinct. An eigenvector of $h$ with eigenvalue $\xi$ satisfying $-k\leq\mathrm{Re}\,\xi\leq k$ consequently belongs to $\mathbb C d_++\mathbb C d_-$; only the two initial string positions can contribute.

The vectors $F^n v$, for $0\leq n\leq2k$, span $W$. The Cartan identity gives
```math
h\phi(F^n v)=(k-n)\phi(F^n v).
```
Each number $k-n$ lies in $[-k,k]$. The preceding eigenspace assertion and linearity prove the result. $\square$

**Proposition.** The derived plane contribution vanishes on the constructed target:
```math
B|_T=0.
```

**Proof.** The preceding two lemmas and the annihilation identities $fd_+=0$, $ed_-=0$ give
```math
B(S\otimes W)\subseteq\mathbb C(ed_+)+\mathbb C(fd_-).
```
The two spanning vectors on the right satisfy
```math
h(ed_+)=(k+2)ed_+,\qquad h(fd_-)=-(k+2)fd_-.
```
The Cartan identity for $\phi$, the identity for $\Delta([H,Y])$, and the Lie module identity $h(Xd)=[h,X]d+X(hd)$ imply
```math
B(Hz)=2hB(z)\qquad\text{for every }z\in S\otimes W.
```
Every $H$-weight of $T$ belongs to $[-2k-2,2k+2]$. Thus, for every $H$-weight vector $z\in T$, the vector $B(z)$ is an $h$-weight vector with weight in $[-k-1,k+1]$. Distinct eigenspaces have linearly independent sums, and neither $k+2$ nor $-k-2$ belongs to this interval. It follows that $B(z)=0$. The $H$-weight vectors span $T$, so $B|_T=0$. $\square$

Extend $\rho_D$ to the plane algebra with zero infinitesimal central character by
```math
\sigma(X)=\rho_D\!\left(X-\frac12\,\mathrm{tr}(X)1_2\right)
\qquad\bigl(X\in\mathfrak{gl}_2(\mathbb C)\bigr).
```
Define the full normalized inducing evaluation $\mathcal E_{x,t}:S\otimes W\to D$ by
```math
\mathcal E_{x,t}(Y\otimes w)=\delta_{x,t}(a_Y)\phi(w)-\phi(W_Yw).
```

**Corollary.** For every $x,t\in\mathbb C$,
```math
\mathcal E_{x,t}|_T=
\left(x-t+\frac{k+1}{2}\right)\Phi_0|_T.
```

**Proof.** The normalized parabolic formula and the definition of $\sigma$ give
```math
\mathcal E_{x,t}=B+D_{x-t}.
```
The preceding proposition gives $B|_T=0$, and the earlier Casimir computation gives $D_{x-t}|_T=(x-t+(k+1)/2)\Phi_0|_T$. This proves the assertion. Replacing $t$ by $-t$ gives the coefficient $x+t+(k+1)/2$. $\square$

Define the opposite parabolic and its nilradical by
```math
\overline{\mathfrak p}=\{X\in M:X_{20}=X_{21}=0\},\qquad
\overline{\mathfrak n}=\mathbb C E_{02}+\mathbb C E_{12}.
```
For $Y\in S$, put $\overline a_Y=Y-W_Y$. Let $\overline\delta_{x,t}$ be the normalized inflated action defined as above, with $\overline{\mathfrak n}$ in place of $\mathfrak n$ and the same plane representation $\sigma$ and scalar character. Define
```math
\overline{\mathcal E}_{x,t}(Y\otimes w)
=\overline\delta_{x,t}(\overline a_Y)\phi(w)-\phi(-W_Yw).
```

**Lemma.** For every $Y\in S$,
```math
\frac12\,\mathrm{tr}(\mathrm{ad}(\overline a_Y)|_{\overline{\mathfrak n}})
=-\frac32Y_{22}.
```
Under the preceding generation and Cartan hypotheses,
```math
\overline{\mathcal E}_{x,t}|_T
=\left(x-t-\frac{k+1}{2}\right)\Phi_0|_T.
```

**Proof.** In the basis $E_{02},E_{12}$, the adjoint action of $X\in\overline{\mathfrak p}$ is $A_X-c_X1_2$. Its trace is $\mathrm{tr}(A_X)-2c_X$. At $\overline a_Y$, the upper block equals that of $Y$, while $c_{\overline a_Y}=Y_{22}$ and $\mathrm{tr}(A_{\overline a_Y})=-Y_{22}$. This proves the half-trace formula. The opposite compact contribution is $-W_Y$, so the same tensor Casimir identity gives
```math
\overline{\mathcal E}_{x,t}
=B+\left(x-t-\frac32\right)\Phi_0+\frac12\Phi_0\Omega.
```
Restriction to $T$, followed by $B|_T=0$ and $\Omega|_T=2-k$, gives the result. Both parabolic formulas therefore use the same relative parameter $u=x-t$. $\square$

Let $U$ be a finite-dimensional irreducible $\mathfrak g$-representation with a highest vector $z$ of weight $2(k+1)$. Let $R_U:U\to U$ and $R_D:D\to D$ be complex-linear automorphisms such that
```math
R_U(Hu)=-H R_U(u)\qquad(u\in U).
```
Define $\mathcal J$ to be the vector space of complex-linear maps $f:U\to D$ satisfying
```math
f(Hu)=2hf(u),\qquad f(R_Uu)=R_Df(u)\qquad(u\in U).
```

**Lemma.** If $\psi\in\mathcal J$ and $\psi(Fz)\ne0$, then $\mathcal J=\mathbb C\psi$. In particular, $\dim_{\mathbb C}\mathcal J=1$.

**Proof.** For $0\leq n\leq2k+2$, the Cartan identity gives
```math
hf(F^nz)=(k+1-n)f(F^nz).
```
The two extremal strings span $D$ and have weights $k+2m$ and $-k-2m$, where $m\geq0$. Comparing these weights with $k+1-n$ shows that $f(F^nz)=0$ unless $n=1$ or $n=2k+1$. Indeed, the positive-string equality gives $n=1-2m$, and the negative-string equality gives $n=2k+1+2m$; the stated bounds force $m=0$ in each case.

The vector $Fz$ is nonzero and has $H$-weight $2k$. Thus $R_U(Fz)$ is a nonzero vector of weight $-2k$. The corresponding weight space of $U$ is $\mathbb C F^{2k+1}z$, so
```math
R_U(Fz)=aF^{2k+1}z\qquad\text{for some }a\ne0.
```
Consequently, if $f(Fz)=0$, reflection equivariance gives $a f(F^{2k+1}z)=0$. All lowering vectors then map to zero, and these vectors span $U$. Hence $f=0$.

The $h$-eigenspace in $D$ of weight $k$ is the line $\mathbb C d_+$. Therefore, for every $f\in\mathcal J$, there is a scalar $c$ such that $f(Fz)=c\psi(Fz)$. The map $f-c\psi$ belongs to $\mathcal J$ and vanishes on $Fz$, so the preceding argument gives $f=c\psi$. Since $\psi\ne0$, the dimension is one. $\square$

Let $K$ be a connected finite-dimensional real Lie group, let $\rho$ be a smooth representation of $K$ on a finite-dimensional complex vector space $V$, and identify $\mathrm{Lie}(K)\otimes_{\mathbb R}\mathbb C$ with $\mathfrak g$ by a Lie algebra isomorphism. Regard $V$ as a $\mathfrak g$-representation through the complexified orbit differential of $\rho$.

**Lemma.** Every $\mathfrak g$-invariant subspace of $V$ is invariant under the original action of $K$, and the restricted representation is smooth. Every complex-linear map between two such representations that intertwines the complexified orbit differentials also intertwines the original group actions.

**Proof.** Let $N\subseteq V$ be $\mathfrak g$-invariant. Then $d\rho(X)N\subseteq N$ for every $X\in\mathrm{Lie}(K)$. Since $N$ is finite-dimensional, $N$ is closed. The exponential series therefore gives
```math
\exp(d\rho(X))N\subseteq N.
```
The identity $\rho(\exp X)=\exp(d\rho(X))$ and the fact that a connected Lie group is generated by its exponentials imply that $N$ is $K$-invariant. Smoothness of the restricted representation follows by expressing its orbit maps in coordinates on $N$ and composing with a linear projection from $V$ onto $N$.

For the assertion about a map $f:V\to V'$, its graph is invariant under the orbit differential of the direct-sum representation. The first assertion implies invariance of the graph under $K$, which is precisely $f\rho(k)=\rho'(k)f$ for every $k\in K$. $\square$

Suppose now that $C$ is a Lie group, that $\tau$ is a smooth representation of $C$ on $U$, and that $\rho$ is a representation of $C$ on $D$ for which every vector belongs to a finite-dimensional smooth $C$-invariant subspace. Write $d\tau$ and $d\rho$ for their orbit differentials; the latter is defined on each such finite-dimensional invariant subspace. Suppose that $Z\in\mathrm{Lie}(C)$ and $r\in C$ satisfy
```math
d\tau(Z)=\frac{i}{2}H,\qquad d\rho(Z)=ih,\qquad
\mathrm{Ad}(r)Z=-Z.
```
Here $H$ and $h$ act on $U$ and $D$, respectively, by the representations already fixed.

**Proposition.** If $\mathrm{Hom}_C(U,D)$ contains a nonzero map $\psi$, then
```math
\mathrm{Hom}_C(U,D)=\mathbb C\psi,
\qquad \dim_{\mathbb C}\,\mathrm{Hom}_C(U,D)=1.
```

**Proof.** Differentiating the equivariance of any $f\in\mathrm{Hom}_C(U,D)$ at $Z$ gives $fH=2hf$. Put $R_U=\tau(r)$ and $R_D=\rho(r)$. The adjoint identity and differentiation of conjugation give $R_UH=-HR_U$, while group equivariance gives $fR_U=R_Df$. Hence every group intertwiner belongs to the joint space $\mathcal J$ of the preceding lemma.

The proof of that lemma shows that a member of $\mathcal J$ vanishing on $Fz$ is zero. Thus $\psi\ne0$ implies $\psi(Fz)\ne0$. The lemma now gives $f\in\mathbb C\psi$ for every group intertwiner $f$. Conversely, every scalar multiple of $\psi$ is a group intertwiner. This proves both assertions. $\square$

Let $K$ and $C$ be groups, let $\iota:C\to K$ be a homomorphism, and let $\rho$ be a complex representation of $C$ on $D$. Define the induced section space
```math
\mathcal I=\{f:K\to D:f(\iota(c)g)=\rho(c)f(g)\text{ for all }c\in C,\ g\in K\},
```
with $K$-action $(k\cdot f)(g)=f(gk)$. Suppose that $T$ carries a representation $\tau$ of $K$.

**Proposition.** Put $u=x-t$ and $\kappa=(k+1)/2$. Let $j,D_+,D_-:T\to\mathcal I$ be $K$-equivariant complex-linear maps satisfying, for every $z\in T$,
```math
j(z)(1)=\Phi_0(z),\qquad D_+(z)(1)=\mathcal E_{x,t}(z),\qquad
D_-(z)(1)=\overline{\mathcal E}_{x,t}(z).
```
Under the preceding generation and Cartan hypotheses,
```math
D_+=(u+\kappa)j,\qquad D_-=(u-\kappa)j.
```
If $A:\mathcal I\to\mathcal I$ is complex-linear, $A\circ D_+=D_-$, and $u+\kappa\ne0$, then
```math
A\circ j=\frac{u-\kappa}{u+\kappa}\,j.
```

**Proof.** For every equivariant map $L:T\to\mathcal I$, every $z\in T$, and every $g\in K$,
```math
L(z)(g)=L(\tau(g)z)(1).
```
Thus evaluation at $1$ determines $L$. The two computed inducing evaluations give the asserted formulas for $D_+$ and $D_-$ at $1$, hence everywhere on $K$. Substitution in $A\circ D_+=D_-$ gives
```math
(u+\kappa)(A\circ j)=(u-\kappa)j.
```
Division by the nonzero scalar $u+\kappa$ proves the conclusion. $\square$

The projected intertwining identity in this proposition follows from the usual normalization whenever the following action identities hold. Suppose that $T_0:W\to\mathcal I$ is complex-linear and that $\Gamma_+,\Gamma_-:S\to\mathrm{End}_{\mathbb C}(\mathcal I)$ are complex-linear maps satisfying
```math
A\Gamma_+(Y)=\Gamma_-(Y)A\quad(Y\in S),\qquad AT_0=T_0.
```
Let $L_\pm:S\otimes W\to\mathcal I$ be the linear maps determined by
```math
L_\pm(Y\otimes w)=\Gamma_\pm(Y)T_0(w).
```

**Lemma.** Under these hypotheses, $AL_+=L_-$. Consequently, $A\circ D_+=D_-$ whenever $D_\pm=L_\pm|_T$.

**Proof.** For every $Y\in S$ and $w\in W$,
```math
AL_+(Y\otimes w)=A\Gamma_+(Y)T_0(w)
=\Gamma_-(Y)AT_0(w)=\Gamma_-(Y)T_0(w)=L_-(Y\otimes w).
```
Pure tensors span $S\otimes W$, so linearity gives the first assertion. Restriction to $T$ gives the second. $\square$

For $k\geq2$, let $D_k$ denote the discrete-series representation of $GL(2,\mathbb R)$ with zero infinitesimal central character and minimal positive $SO(2)$-weight $k$, as in the manuscript.

**Scope.** The preceding calculations establish both normalized inducing evaluations, multiplicity one under the stated differential and reflection hypotheses, and the transition on induced sections. For the discrete series plane $D_k$ with $k\geq2$, [Lemma 4.9](../../../paper/04.md#L111) is proved for the parameters [$x-t$](../../../../../lean/ClassicalFPP/SectionFourPlaneOriginalKnappStein.lean#L31) and [$x+t$](../../../../../lean/ClassicalFPP/SectionFourPlaneReflectedKnappStein.lean#L23). Both use the [existence of the normalized operator near zero](../../../../../lean/ClassicalFPP/SectionFourPlaneKnappSteinTransition.lean#L39). The scalar on the target is deduced on the stated regular set.

[Lean statements and proofs](../../../../../lean/ClassicalFPP/SectionFourPlaneTransition.lean).
