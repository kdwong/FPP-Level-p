---
id: classical_fpp.langlands_image_algebra
title: Multiplicities and first-level signs in the selected image
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.image
- classical_fpp.image_core
- classical_fpp.first_level_core
- classical_fpp.matrix
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 7–8, Theorem 3.12, the selected image and its compact multiplicity in (3.4)
lean:
  repository: fpp
  modules:
  - ClassicalFPP.IntertwinerImageForm
  - ClassicalFPP.LanglandsImageMultiplicity
  - ClassicalFPP.LanglandsImageSigns
  - ClassicalFPP.LanglandsIntertwinerForms
  declarations:
  - ClassicalFPP.intertwiningForm_ker
  - ClassicalFPP.intertwinerImageForm_nondegenerate
  - ClassicalFPP.selectedImageMultiplicityEquiv
  - ClassicalFPP.selectedImageMultiplicity_of_factorization
  - ClassicalFPP.selectedImageProjection_form
  - ClassicalFPP.occurs_source_of_selectedImage
  - ClassicalFPP.lowest_selectedImage_of_nonzero_diagonal
  - ClassicalFPP.selectedImageForm_invariant
  - ClassicalFPP.selectedImage_firstLevel_indefinite
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Multiplicities and first-level signs in the selected image

**Theorem.** Let $K$ be a group, let $S,S',J$ be complex $K$-modules, and let $A:S\to S'$ intertwine their actions. Suppose that an equivariant isomorphism

$$e:\operatorname{im}A\xrightarrow{\sim}J$$

is supplied, with $J$ defined independently of $A$. Put $q(v)=e(Av)$. For a compact type $\tau$, write $M_\tau(X)=\operatorname{Hom}_K(\tau,X)$, and let $X[\tau]$ be the sum of the images of all maps in $M_\tau(X)$.

If $S$ is completely reducible as a $K$-module, then

$$M_\tau(J)\simeq\operatorname{im}M_\tau(A).$$

Suppose also that $A=CB$, that $M_\tau(S)$ is finite-dimensional, and that $M_\tau(C)$ is injective on the entire image of $M_\tau(B)$. Then

$$[J:\tau]=\operatorname{rank}M_\tau(A)=\operatorname{rank}M_\tau(B).$$

Let $b:S'\times S\to\mathbb C$ be conjugate-linear in the first variable, linear in the second, and separating in the first variable: $b(x,S)=0$ implies $x=0$. Suppose that $H(v,w)=b(Av,w)$ is Hermitian. Then

$$\operatorname{rad}H=\ker A,$$

and $H$ descends to a nondegenerate Hermitian form $H_J$ on the original space $J$, satisfying

$$H_J(qv,qw)=H(v,w).$$

The map $q$ preserves full compact isotypic spaces. Thus $H(v,v)\ne0$ implies $qv\ne0$, with the same sign of the real diagonal value. If $H$ is invariant under $K$ and a real Lie algebra $\mathfrak g_0$, and $q$ intertwines the original Lie algebra actions, then $H_J$ is invariant under both actions. Invariance of $H$ itself follows from equivariance of $A$ and the corresponding mixed invariance identities for $b$.

Fix a family of compact types $(\tau_i)_{i\in I}$ and a cost function $c:I\to\mathbb R$. Call $\tau_i$ lowest if it occurs and $c(i)\le c(j)$ for every $j\in I$ such that $\tau_j$ occurs. Define the first noncompact level to be the sum of the full isotypic spaces of lowest types and of types occurring in $\tau_i\otimes P$ for a lowest $\tau_i$, where $P$ is the specified noncompact tangent representation. Assume that $S$ is completely reducible over $K$. Let $\tau_i$ be lowest in $S$ and suppose that $\tau_j$ occurs in $\tau_i\otimes P$. If

$$v\in S[\tau_i],\quad w\in S[\tau_j],\qquad \operatorname{Re}H(v,v)>0,\quad \operatorname{Re}H(w,w)<0,$$

then $\tau_i$ remains lowest in $J$. The form $H_J$ has opposite signs on $qv\in J[\tau_i]$ and $qw\in J[\tau_j]$, hence is indefinite on the full first noncompact level of $J$ for this type family and cost.

**Proof.** Compose the supplied isomorphism with the existing equivariant lifting equivalence for compact multiplicities. This identifies $M_\tau(J)$ with the image of postcomposition by $A$. Postcomposition respects $A=CB$, and injectivity on $\operatorname{im}M_\tau(B)$ preserves its rank.

The equality $H(v,S)=0$ is equivalent to $b(Av,S)=0$, hence to $Av=0$. Hermitian symmetry permits descent in both variables to $S/\ker A$. The first isomorphism theorem transports this form to $\operatorname{im}A$, and $e$ transports it to $J$. Separation proves nondegeneracy. The displayed pullback identity preserves each nonzero signed value. Surjectivity of $q$ transfers both invariance identities.

An intertwiner maps every image of a compact type into an image of the same type. Complete reducibility of $S$ lifts compact occurrences in $J$ back to $S$. A nonzero diagonal value on $S[\tau_i]$ proves that $\tau_i$ survives in $J$; every type occurring in $J$ therefore has cost at least $c(i)$. The two signed images lie in the indicated full first level. $\square$

**Scope.** The Langlands image theorem and ABPTV factorization are supplied as the explicitly accepted external inputs. Neither is claimed as proved here. The new statements retain the actual original maps, the independently specified quotient, and every compact multiplicity. No finite-dimensionality of $S$ or $J$ is required; finite multiplicity is used for the numerical rank identity. The opposite-parameter compact Haar pairing is now constructed for arbitrary algebraic Levi fibres under the stated geometric hypotheses, with mixed infinitesimal invariance and separation when the inducing form is positive. Identification with the actual long intertwiner target, Hermitian normalization, regular specialization of the factors, and the required restricted injectivity remain to be established in the concrete applications.
