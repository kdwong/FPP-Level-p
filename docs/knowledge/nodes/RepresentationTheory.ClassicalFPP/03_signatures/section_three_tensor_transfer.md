---
id: classical_fpp.section_three_tensor_transfer
title: Tensor bottom-layer comparison with a nonisotropic lowest-type vector
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.deformation_negative_witness
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 19, Theorem 3.12
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeTensorTransfer
  - ClassicalFPP.SectionThreeDeformation
  declarations:
  - ClassicalFPP.SectionThree.exists_nonisotropic_in_subspace
  - ClassicalFPP.SectionThree.exists_tensor_bottom_layer_slice
  - ClassicalFPP.SectionThree.indefiniteOn_of_tensor_bottom_layer_comparison
  - ClassicalFPP.SectionThree.indefiniteOn_of_scaled_witnesses
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

**Theorem.** Let $J,Z,X$ be complex vector spaces, let $b$ be a sesquilinear form on $J$, and let $s$ be a Hermitian form on $Z$. Let $Z_0\subseteq Z$ be a nonzero subspace such that $s|_{Z_0}$ is nondegenerate. Fix subspaces $U,T\subseteq J$ and $S\subseteq X$, a sesquilinear form $H$ on $X$, a linear map $\beta:J\otimes_{\mathbb C}Z\to X$, and $c\in\mathbb R\setminus\{0\}$. Suppose that, for every $x\in U\cup T$ and $w\in Z_0$,
```math
\beta(x\otimes w)\in S,\qquad
\mathrm{Re}\,H(\beta(x\otimes w),\beta(x\otimes w))
=c\,\mathrm{Re}\bigl(b(x,x)s(w,w)\bigr).
```
Then there exist $w\in Z_0$ with $s(w,w)\ne0$, a linear map $f:J\to X$, and $r\in\mathbb R\setminus\{0\}$ such that
```math
f(x)=\beta(x\otimes w),\qquad
f(U\cup T)\subseteq S,\qquad
\mathrm{Re}\,H(f(x),f(x))=r\,\mathrm{Re}\,b(x,x)
\quad(x\in U\cup T).
```
Consequently, if $b(u,u)$ has positive real part for some $u\in U$ and $b(v,v)$ has negative real part for some $v\in T$, then $H|_S$ has both signs.

**Proof.** If $s(w,w)=0$ for every $w\in Z_0$, polarization gives $s|_{Z_0}=0$. Nondegeneracy would imply $Z_0=0$, a contradiction. Choose $w\in Z_0$ with $s(w,w)\ne0$. Since $s$ is Hermitian, $s(w,w)$ is a nonzero real number. Define $f(x)=\beta(x\otimes w)$ and $r=c\,s(w,w)$. The asserted identities follow from the hypotheses. If $r>0$, the vectors $f(u),f(v)$ have positive and negative values, respectively. If $r<0$, the signs are reversed. Thus $H|_S$ has both signs in either case. $\square$

**Scope.** The vector $w$ belongs to the specified lowest-type subspace. Positivity of the spectator form is unnecessary. No assumption on an ambient Lie algebra is used. The actual bottom-layer form comparison remains the external input of [Theorem 2.3](../../../paper/02.md#L35).
