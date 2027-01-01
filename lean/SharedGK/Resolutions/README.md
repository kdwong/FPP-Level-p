# Injectives, projectives and resolutions

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

Let $H=(\mathfrak g,K)$ be an algebraic Harish–Chandra pair in the first
universe. An injective presentation of a module is a monomorphism into
an injective object. A projective presentation here means an epimorphism
from a projective object. Injective presentations are available for arbitrary
module universes. The projective construction uses the first universe.

**Proposition (resolutions).** The category $\mathrm{GK}(H)$ has enough injectives and enough projectives in the universes specified above.

**Proof.** In the [construction with functions on words](../LieInduction/RightAdjoint.lean#L86), omit the two restriction identities and take the target to be a vector space $V$. The resulting object is right adjoint to passage to the underlying vector space. It is injective since linear maps extend across injections of vector spaces. With $V=X$, the coefficient map associated to the identity of $X$ is monic, since evaluation at $1$ is its linear left inverse.

Let $\mathfrak k$ be the image in $\mathfrak g$ of the Lie algebra of $K$. Every object for $(\mathfrak k,K)$ is projective. Indeed, complete reducibility of rational $K$-representations gives an equivariant section of every epimorphism, and differentiating this section shows that it intertwines $\mathfrak k$. The left adjoint to restriction is
```math
Z\longmapsto U(\mathfrak g)\otimes_{U(\mathfrak k)}Z
```
with its diagonal compact action. Its adjunction follows by evaluation at $1\otimes z$ and extension by the enveloping algebra action. Since restriction preserves epimorphisms, the induced object is projective. For $Z=\mathrm{Res}\,X$ the counit is surjective, since $1\otimes x$ maps to $x$. This supplies a projective presentation of $X$. $\square$

The two resolutions are [`injectiveResolution`](Injectives.lean#L71) and [`projectiveResolution`](Projectives.lean#L87). Their terms need not satisfy either Harish–Chandra finiteness condition.

## Lean sources

To import the first file, use `import SharedGK.Resolutions.Injectives`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [Injectives](Injectives.lean) | Injectivity of the cofree object and the canonical monomorphism into it | [`cofree_injective`](Injectives.lean#L33) |
| [Projectives](Projectives.lean) | Projective presentations by induction from the compact Lie algebra | [`inducedPresentation`](Projectives.lean#L66) |
| [Resolutions](Resolutions.lean) | The two resolutions in the ambient abelian category | Joint import |

## Lemmas and theorems

<details>
<summary>All 8 public lemmas and theorems in this folder</summary>

- **Injectives** — [`cofreeLift_apply`](Injectives.lean#L28), [`cofree_injective`](Injectives.lean#L33), [`cofreeLift_mono`](Injectives.lean#L43), [`enoughInjectives`](Injectives.lean#L55)
- **Projectives** — [`intertwines_differential`](Projectives.lean#L18), [`projective_of_surjective_embedding`](Projectives.lean#L32), [`compactSubalgebra`](Projectives.lean#L52), [`compactEmbeddingSurjective`](Projectives.lean#L59)

</details>
