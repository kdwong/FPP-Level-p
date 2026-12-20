# Lemma 4.4: statement

**Lemma 4.4.** Let $\mu=(\mu_1,\ldots,\mu_n)$ be a dominant integral compact weight for $\operatorname{Sp}(2n,\mathbb R)$, and let $c_i$ be its signed contents, as defined in Lemma 4.1. Put
$$
P=\#\{i:c_i>1/2\},\qquad Q=\#\{i:c_i<-1/2\},\qquad
n_0=n-P-Q,\qquad \kappa_0=P-Q,
$$
and define
$$
\mu^0=(\mu_{P+1},\ldots,\mu_{n-Q})-\kappa_0.
$$
There exist nonnegative integers $s,j,b$, with $2s+j+b=n_0$, such that one of $\mu^0$ and its contragredient weight is
$$
\eta=(1^{s+j},0^b,(-1)^s).
$$
Moreover,
$$
\mu_P\geq\kappa_0+1\quad(P>0),\qquad
\mu_{n-Q+1}\leq\kappa_0-1\quad(Q>0).
$$

For this same choice of $s,j,b$ and $\eta$, let $Y$ be any prescribed irreducible Harish--Chandra module for $\operatorname{Sp}(2n_0,\mathbb R)$ with real infinitesimal character and a lowest $U(n_0)$-type of highest weight $\eta$. There exist an ordinary real parabolic with Levi subgroup
$$
MA\simeq\operatorname{GL}(2,\mathbb R)^s\times
\operatorname{GL}(1,\mathbb R)^{j+b},
$$
a set $S$ of exactly $j$ of the $j+b$ line factors, and a real continuous parameter $\nu$ in the closed positive chamber for this parabolic, such that there is a surjective homomorphism
$$
\operatorname{Ind}_{MAN}^{\operatorname{Sp}(2n_0,\mathbb R)}
\left(\left(D_2^{\boxtimes s}\boxtimes\chi_S\right)\otimes e^\nu\right)
\twoheadrightarrow Y.
$$
Here induction is normalized, $\chi_S((a_q)_q)=\prod_{q\in S}\operatorname{sgn}(a_q)$ on the line factors, and $D_2$ is the real discrete plane representation with lowest circle weights $2$ and $-2$, extended trivially over the connected split center before the twist by $e^\nu$. Thus there are precisely $s$ discrete planes, $j$ sign lines and $b$ trivial lines. The assertion retains the full compact action, including all disconnected components. It also includes $s=0$, $n_0=0$ and parameters on the walls of the chamber.

The quantification over every such prescribed $Y$ applies, in particular, to the selected central representation. It does not permit replacing that representation by another representation with the same infinitesimal character or lowest compact weight.

**Lean declaration.** `ClassicalFPP.SectionFour.Lemma44Statement`, in [SectionFourLemma44Statement.lean](../../lean/ClassicalFPP/SectionFourLemma44Statement.lean). The definitions `CentralNormalInductionStatement` and `CentralPlaneInducingDatum` in the same file specify the inducing assertion using the existing actual parabolics, normalized induction and full rational compact representations.

**Theorem.** The complete proposition is proved by `ClassicalFPP.SectionFour.original_lemma44`, in [SectionFourLemma44Theorem.lean](../../lean/ClassicalFPP/SectionFourLemma44Theorem.lean). Its explicit hypotheses are the existing Theorem 2.3 interface and the authorized SR–V/Langlands classification assertions, collected in `ClassicalFPP.OrdinaryInduction.SRV.SymplecticClassificationStatements`. These reusable external assertions are defined in [ExternalSymplecticClassification.lean](../../lean/ClassicalFPP/ExternalSymplecticClassification.lean), separately from Lemma 4.4. They are assumptions; their classification proofs are not asserted here.

```lean
import ClassicalFPP.SectionFourLemma44Theorem

-- In namespace ClassicalFPP.SectionFour:
#check original_lemma44
-- (h23 : ∀ n : ℕ, Theorem23Statement (originalSymplecticCartanPair n))
-- (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements) :
-- Lemma44Statement
```

**Verification.** The ordinary build of the theorem and its affected dependencies passed. An independent example proves the unchanged saved `Lemma44Statement` by this declaration. Inspection of the principal theorem finds only `propext`, `Classical.choice` and `Quot.sound`; the displayed classification inputs remain explicit hypotheses. Subsequent propositions may continue to take `h44 : ClassicalFPP.SectionFour.Lemma44Statement` as a hypothesis, or obtain it from `original_lemma44 h23 hSRV`.
