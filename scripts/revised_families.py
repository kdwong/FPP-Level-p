"""Mathematical entries for §§4–10 of the revised classical FPP manuscript.

The six keys ending in .case identify unnumbered family proofs.  A declaration
in reuse supplies only a step of the indicated argument.
"""


def result(key, kind, label, title, statement, uses, *plan, reuse=()):
    return dict(key=key, kind=kind, label=label, title=title, statement=statement,
                uses=uses.split(), plan=list(plan), reuse=list(reuse),
                coverage="not-formalized")


LEVEL = (
    r"Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest "
    r"$K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. "
)
HYP = (
    r"Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal "
    r"character $\Lambda$, admitting no realization by weakly good cohomological induction from "
    r"a proper $\theta$-stable parabolic. "
)
GAP = (
    r"Choose an absolute spectral gap $(\ell,h)$ with $0\leq\ell<h-1$, $h$ an absolute "
    r"spectral coordinate, and no absolute spectral coordinate strictly between $\ell$ and $h$. "
)
POSITIVE = r"Normalize the invariant form to be positive on $X_{\leq\mathfrak p}$. "


def family(key, label, group, uses, *plan, reuse=(), hypotheses=""):
    return result(key, "Family conclusion", label, group, "For " + group
                  + r", assume that $\operatorname{Lie}(G)$ is simple. " + HYP + LEVEL + hypotheses
                  + r"If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root $\alpha$, "
                    r"then the invariant form is indefinite on $X_{\leq\mathfrak p}$.",
                  uses, *plan, reuse=reuse)


COUNTS = r"Here $n_<(B)$ counts smaller sites with multiplicity and $t(B)$ is the multiplicity of $B$ minus one. "
SP = r"Let $G=\mathrm{Sp}(2n,\mathbb R)$ and $K=U(n)$. "
CENTRE = (
    r"Write $c_i$ for the signed contents of Lemma 4.1, $P=\#\{i:c_i>1/2\}$, "
    r"$Q=\#\{i:c_i<-1/2\}$, $n_0=n-P-Q$, and $\kappa_0=P-Q$. "
)
LINES = (
    r"In the central datum of Lemma 4.4 the lowest weight is $\mu^0=(1^{s+j},0^b,(-1)^s)$, "
    r"with $s$ discrete series planes of lowest circle degree two, $j$ sign lines and $b$ trivial lines. "
)
PLATEAU = (
    r"Assume all moving lines of this datum have trivial character. Retain the maximal upper plateau "
    r"of $p$ entries $\kappa_0+1$ ending at $P$ (take $p=0$ if absent). Retain also its $q$ negative "
    r"exterior absolute sites $X_i=n_0+2r_i+\epsilon_i\leq n_0+2p+1$, in increasing order, "
    r"with $\epsilon_i\in\{0,1\}$. Put $m=p-q$, $A=m+1$, $R=s+q$. "
)
ENLARGED = (
    r"Let $k_1\leq\cdots\leq k_R$ be the plane degrees, two on the original planes and "
    r"$2\gamma_i+1$ on each pair of Lemma 4.6. Set $N=m+2R+j+b$ and "
    r"$\eta=(A^{m+R+j},(A-1)^b,A-k_1,\ldots,A-k_R)$. The other inducing factors are "
    r"$j$ lines of parity $A$, $b$ lines of parity $A-1$, and the holomorphic discrete series "
    r"$H_m$ of $\mathrm{Sp}(2m,\mathbb R)$ of lowest type $\det^A$ (with $H_0=1$). "
)

FAMILIES = [
    result("4.1", "Lemma", "projectionlemma", "Projection of the split symplectic sites",
           SP + r"Let $\mu$ be a lowest weight and $y_i=\mu_i+n+1-2i$. Take the sites to be $|y_i|$. "
           + COUNTS + r"Then the $i$th coordinate of $\lambda_a(\mu)$ is "
           r"$c_i=\operatorname{sgn}(y_i)\max(0,|y_i|-1-n_<(|y_i|)-t(|y_i|)/2)$.", "",
           r"Order the absolute sites as $b_1\geq\cdots\geq b_n$ and show $b_i-b_{i+2}\geq2$.",
           r"Project $(b_1-n,\ldots,b_n-1)$ onto the closed chamber by averaging equal-site pairs and truncating negative coordinates, then restore the original signs."),
    result("4.2", "Lemma", "sptransfer", "Unfolding a unitary first-level type",
           SP + r"Let $\mu$ be a lowest weight and $c_i$ its signed contents. A first-level "
           r"signature witness on positive blocks of the folded unitary datum satisfying the outer "
           r"unitary dominance inequalities gives a bottom-layer first-level signature witness for $X$. "
           r"Moreover $\mu_i-\mu_{i+1}\geq c_i-c_{i+1}-1$ for $1\leq i<n$.", "2.3 3.2 4.1",
           r"Compare neighboring contents in each row and check the junction when its compact difference is zero or one.",
           r"Unfold the two changed coordinates and verify that the boxes added or removed form a horizontal strip in the Pieri rule for the symmetric square.",
           reuse=("ClassicalFPP.splitSymplecticContent_junction",)),
    result("4.3", "Proposition", "spzeroreduction", "Reduction to a moving zero-content line",
           SP + HYP + LEVEL + POSITIVE + GAP
           + r"Let $C$ be the chain through zero in the positive contents with successive differences at most one. "
           r"Every positive block of $C$ has absolute spectrum at most $\ell$, and a zero-content line has absolute exponent at least $h$.",
           "2.2 3.3 3.4 4.2",
           r"Transfer the directional witnesses and apply spectral separation to $C$.",
           r"If every zero-content line is low, separate the nonempty high unitary segment in the good range. Its nilradical contains a double root."),
    result("4.4", "Lemma", "centralnormal", "The central split symplectic datum",
           SP + r"Let $\mu$ be a lowest weight. " + CENTRE
           + r"Up to duality, $\mu^0=(\mu_{P+1},\ldots,\mu_{n-Q})-\kappa_0=(1^{s+j},0^b,(-1)^s)$. "
           r"The inducing data have $s$ real discrete series planes of lowest circle weights $\pm2$, $j$ sign lines "
           r"and $b$ trivial lines. Moreover $\mu_P\geq\kappa_0+1$ if $P>0$, and $\mu_{n-Q+1}\leq\kappa_0-1$ if $Q>0$.",
           "2.3 4.1 4.2 4.3",
           r"The signed-content bound on the retained interval gives the compact normal form and both exterior inequalities. Fix the resulting orientation before choosing the prescribed representation $Y$.",
           r"For $s=0$, the exterior-power occurrence identifies the same fine character with a product of exactly $j$ coordinate signs; the authorized Langlands realization gives the prescribed quotient, including rank zero.",
           r"For $s>0$, apply the authorized real SRV/Langlands realization to $Y$. Restrict its same occurring fine character to the residual sign subgroup. The prescribed finite compact tensor decomposition and its exterior-power embedding give a subset of exactly $j$ line factors. The compensating determinant is trivial on this subgroup. The actual linear Levi has compact parameter $\rho_M$; the authorized discrete-series classification therefore identifies its same coefficient with $D_2^{\boxtimes s}$ and these sign lines. The identification respects the full compact action. The prescribed ordinary quotient retains the same real dominant parameter, including chamber walls."),
    result("4.5", "Proposition", "signconclusion", "Detection on a moving sign line",
           SP + HYP + LEVEL + POSITIVE + GAP + LINES
           + r"Move all lines with nonnegative exponent $x_i\geq h$ by the same $v\geq0$. If these include a sign line, "
           r"$\tau_-=(1^{s+j-1},0^b,(-1)^{s+1})$ satisfies the multiplicity, Hermiticity, detection and injectivity "
           r"hypotheses of Theorem 3.12 and its ambient dominance and occurrence condition (3.3).",
           "3.8 3.10 3.12 4.3 4.4",
           r"Group equal signed exponents in a Levi. For both line characters and their products with the degree-two discrete planes, decompose the relative induction at zero using the finite commuting algebra and orthogonal splitting.",
           r"Identify the compact evaluations for associated flags. The crossed coroot inequalities give regularity of the normalized standard operators. Apply the positive image theorem on each tempered summand and use the multiplicity-one compact type to select the quotient.",
           r"On the dual tensor of two exterior powers, wedge the same moving sign axis into each factor. The resulting nonzero summands have distinct axis supports.",
           r"Bound exchange degrees by two and check the end and parity thresholds. Restore the exterior shift and check horizontal-strip removal."),
    result("4.6", "Lemma", "plateau", "Plateau normal form",
           SP + CENTRE + LINES + PLATEAU
           + r"The retained positions are unions of entire blocks. Each new pair has content "
           r"$\gamma_i=r_i-i+(1+\epsilon_i)/2$, and the unmatched contents are $1,\ldots,m$.",
           "4.1", r"Count smaller sites on the plateau and at each paired negative site.",
           r"Check the first exterior site on each side and prove that its content exceeds every retained content."),
    result("4.7", "Lemma", "spbranching", "Restriction of the enlarged lowest type and its neighbors",
           SP + CENTRE + LINES + PLATEAU + ENLARGED
           + r"Let $S$ be the resulting standard module. Then $[S:V_\eta]=1$. For each constituent $V_\tau$ of "
           r"$V_\eta\otimes\operatorname{Sym}^2\mathbb C^N$ with $\tau_1\leq A+1$, each product fiber of the compact "
           r"inducing subgroup contributing to $V_\tau$ has precisely one change from the original fiber, either "
           r"$(A,A-k_i)\mapsto(A+1,A-k_i+1)$ on a plane or $A-1\mapsto A+1$ on a line.",
           "4.4 4.6",
           r"Compact Frobenius reciprocity identifies $[S:V_\eta]$ with the dimension of the space of intertwiners "
           r"from the restricted compact type to the inducing coefficient. Evaluation at the source extremal vector "
           r"embeds this space in the one-dimensional space on which the plane rotations, line signs, and residual "
           r"compact group act by the prescribed character. Averaging a rank-one map over the finite group of plane "
           r"reflections gives an intertwiner with nonzero value on the extremal vector. The distinct conjugate "
           r"characters ensure that the other reflection terms vanish there.",
           r"A nonzero intertwiner on a contributing compact product constituent detects a diagonal weight. Order "
           r"its two coordinates on each plane. The ambient highest-weight bounds, the trace excess of two, and the "
           r"inducing coefficient's character conditions imply one of the two stated changes for this ordered weight. "
           r"A highest-weight vector exists in the constituent by minimizing the sum of the weight coordinates "
           r"weighted by their positions within the blocks. Each strictly upper root decreases that sum. "
           r"The constituent's highest weight has the same trace on each block, and the first coordinate on every "
           r"plane can only increase. The ambient bounds then give the same alternative for the highest weight.",
           r"In rank zero the inducing coefficient is the trivial line and the upper symmetric square is zero."),
    result("4.8", "Lemma", "spend", "The symplectic end transition",
           r"Put $A=m+1$ and take the inducing datum $\operatorname{sgn}^{A-1}|\cdot|^x\boxtimes H_m$ "
           r"on $\mathrm{Sp}(2m+2,\mathbb R)$, where $H_m$ has holomorphic discrete parameter $(m,\ldots,1)$ "
           r"and lowest type $\det^A$, with $H_0=1$. The transition $(A^m,A-1)\to(A+1,A^m)$ has constant "
           r"$\kappa=A$ in the normalization of Lemma 3.7.", "3.6 3.7 3.8",
           r"Project the compact-picture derivative to the horizontal-strip target and exclude the derived-Levi term by interlacing.",
           r"Compute the two tensor Casimir eigenvalues $2A,A-1$ and show that the projection of the active squared line is nonzero. Use the circle formula when $m=0$."),
    result("4.9", "Lemma", "realplane", "Exchange of a real plane and a real line",
           r"For a discrete series plane $D_k|\det|^t$ of lowest circle weights $\pm k$, $k\geq2$, and a real "
           r"character of exponent $x$, the transition from the $\mathrm{SO}(3)$ type $V_k$ to $V_{k+1}$ has "
           r"parameter $u=x\pm t$ and constant $\kappa=(k+1)/2$ in the normalization of Lemma 3.7.",
           "3.6 3.7", r"Evaluate the orthogonal tensor Casimir on $V_{k+1}$, obtaining $2-k$. Plane weights $\pm(k+2)$ are absent.",
           r"Show the multiplication coefficient at circle weight $k$ is nonzero and apply the rank-one transition formula.",
           r"Transport the complete plane datum and normalized operator through the proved inverse-transpose equivalence to obtain the orientation $u=x+t$."),
    result("4.10", "Proposition", "trivialconclusion", "Detection when all moving lines are trivial",
           SP + HYP + LEVEL + POSITIVE + GAP + CENTRE + LINES + PLATEAU + ENLARGED
           + r"Move the nonempty set of central lines with $x_i\geq h$. Some constituent $V_\tau$ of "
           r"$V_\eta\otimes\operatorname{Sym}^2\mathbb C^N$ with $\tau_1\leq A+1$ satisfies Theorem 3.12 and (3.3).",
           "3.8 3.10 3.12 4.3 4.6 4.7 4.8 4.9",
           r"Order the dominant representatives of the real exponents. The separating inequalities preserve the zero Levi for $v\geq 0$. At zero choose the irreducible quotient with lowest type $V_\eta$. The same tempered summand gives its continuation by the positive image theorem.",
           r"Multiplicity one determines the quotient up to a unique isomorphism commuting with the quotient maps. Reordering equal exponents crosses only roots of parameter zero, so the normalized comparisons in the two directions are inverse to one another.",
           r"Project to this summand before the first comparison. Twist the initial relative operator by the common determinant character, normalize the successive wall operators on their least compact types and use induction in stages. The long product has the kernel of the selected quotient map.",
           r"Use the single possible change of fiber to bound all local types. For moving exponents verify $x>A$, $x\pm t_i>(k_i+1)/2$, and $x\pm y>1$ on fixed lines.",
           r"Subtract the Cartan-component eigenvalue from the tensor Casimir and evaluate on the square of a moving line. Its parity gives a nonzero result.",
           r"Check that restoring the exterior shift preserves both dominance and horizontal-strip occurrence."),
    family("4.case", "splitproof", r"$G=\mathrm{Sp}(2n,\mathbb R)$", "4.3 4.5 4.10",
           r"Suppose that the form is semidefinite on $X_{\leq\mathfrak p}$. Normalize it to be positive there. Choose a gap $(\ell,h)$ in the absolute spectral coordinates with $0\leq\ell<h-1$. By Proposition 4.3 and the comparison at the central cut, the ordinary quotient of Proposition 4.5 has a nonempty set $E$ of lines of exponent at least $h$. A sign line in $E$ contradicts positivity by Proposition 4.5.",
           r"Otherwise orient the lowest weight by reflection if necessary. Restrict the fine parameter to the Levi of the selected plateau. Form a second dominant ordinary presentation of the same central factor. Uniqueness of ordinary cuspidal support identifies the line characters before the shift. Each pair of contents $\pm\gamma$ gives a plane of degree $2\gamma+1$. The unpaired contents $1,\ldots,m$ give the scalar holomorphic factor of lowest weight $\det^{m+1}$, trivial for $m=0$. The shift multiplies every line character by $\operatorname{sgn}^{m}$.",
           r"Proposition 4.3 bounds the absolute values of the two coordinates $t\pm\gamma$ of each plane and the unpaired contents by $\ell$. The gap bounds every fixed line by $\ell$. Choose a dominant order in which $E$ remains separated along the ray. Group the equal exponents and select an irreducible tempered summand on which the initial quotient map is nonzero. The corresponding long images retain the lowest type and give the prescribed quotient at the initial point.",
           r"Proposition 4.10 gives opposite signs on the retained factor. For a proper Levi, tensor with the unchanged exterior type and restore the horizontal two-strip. The bottom-layer comparison transfers both signs with one common scalar. Undoing any reflection gives the same contradiction on $X_{\leq\mathfrak p}$.",
           hypotheses=(
               r"Fix an integral lowest $K$-type $\delta$ and the positive system attached to its highest weight. "
               r"Assume that the invariant Hermitian form is nondegenerate. "
               r"Assume the unitary signature statements of Theorems 3.1 and 3.2 and use the cited results on cohomological induction, unitary groups, the fine and ordinary Langlands classifications, discrete series and normalized intertwining operators. "),
           reuse=("ClassicalFPP.SectionFour.selectedMovingLines_of_proposition45",
                  "ClassicalFPP.SectionFour.central_ordinary_presentation",
                  "ClassicalFPP.SectionFour.selectedLines_parameters",
                  "ClassicalFPP.SectionFour.fineParameters_chain_bound",
                  "ClassicalFPP.SectionFour.holomorphic_series",
                  "ClassicalFPP.SectionFour.enlarged_langlands_family",
                  "ClassicalFPP.SectionFour.original_proposition410",
                  "ClassicalFPP.SectionFour.plateau_deformation",
                  "ClassicalFPP.SectionFour.enlarged_induction")),
]

QUAT = (
    r"For $G=\mathrm{Sp}(p,q)$ let $\mu=(\alpha\mid\beta)$ be a lowest compact weight. Its two rows "
    r"of sites are $y_i=\alpha_i+2(p+1-i)$ and $z_j=\beta_j+2(q+1-j)$. "
)
QTAIL = (
    r"Interchange rows so their terminal zero lengths are $a\geq b$. Retain both tails and the $R$ "
    r"additional second-row sites $X_1<\cdots<X_R\leq2a+1$. Set $s=b+R$ and $m=a-s$. "
)
ORTH = (
    r"Write $P=2a+\epsilon$, $Q=2b+\delta$, $\epsilon,\delta\in\{0,1\}$. For a lowest compact "
    r"weight $(\alpha\mid\beta)$ of $\mathrm{SO}_0(P,Q)$ or its spin cover, choose nonnegative even-row "
    r"terminal signs. Put $y_i=\alpha_i+2(a-i)+\epsilon$ and $z_j=\beta_j+2(b-j)+\delta$. "
)
OTAIL = (
    r"For integral rows let $u,v$ be the terminal zero lengths, ordered so that $2u+\epsilon\geq2v+\delta$. "
    r"Retain the first zero string and the $s$ second-row sites at most $2u+\epsilon-1$. "
    r"Put $c=2s+\delta$, $d=2u+\epsilon-c$, and $\sigma=|\epsilon-\delta|$. "
)

FAMILIES += [
    result("5.1", "Lemma", "quattransfer", "Quaternionic symplectic contents and transfer",
           QUAT + COUNTS
           + r"At each site $B$ the projected content is $c(B)=B-1-n_<(B)-t(B)/2\geq1/2$. "
           r"The directional unitary signature witnesses of Theorem 3.2 on contents greater than one "
           r"transfer to level $\mathfrak p$ of the ambient representation.", "2.3 3.2",
           r"Subtract $(p+q,\ldots,1)$ from the decreasing sites, average tied pairs, and compare the folded weight after its common determinant shift.",
           r"Terminal zero coordinates have content $1/2$ or one. Apply the minuscule tensor rule to each compact row."),
    result("5.2", "Proposition", "quatnormal", "The residual quaternionic symplectic datum",
           QUAT + QTAIL
           + r"These are complete blocks defining $\mathrm{Sp}(a,s)$ with zero residual shift. Put "
           r"$\lambda=(k_R,\ldots,k_1,0^b)$, where $X_i=2b+2r_i+\epsilon_i$ with "
           r"$\epsilon_i\in\{0,1\}$ and $k_i=2(r_i-i)+\epsilon_i\in[1,2m+1]$. For the standard module "
           r"$S$ induced from $\boxtimes_{j=1}^s(\operatorname{Sym}^{\lambda_j}\mathbb C^2)"
           r"\operatorname{Nrd}^{x_j}\boxtimes\mathbf1_{\mathrm{Sp}(m)}$, $\operatorname{Nrd}(q)=|q|^2$, "
           r"$U=(0^a\mid\lambda)$ is lowest and $[S:U]=1$.", "2.3 3.10 5.1",
           r"Count the matched contents $(k_i+1)/2$ and the unmatched string $1,\ldots,m$. Separate them from the first exterior site and identify the inducing data.",
           r"Restrict to the diagonal compact factors to obtain a unique extremal line. Compare shifted norms using partial sums of the two compact weights and the integer minimum of $u^2+(t-u)^2+4mu$."),
    result("5.3", "Proposition", "quatdeformation", "The residual quaternionic symplectic deformation",
           r"Take the residual standard module of Proposition 5.2 with nonnegative exponents and $m=a-s\leq\ell$. "
           r"Increase by $v\geq0$ the exponents of a nonempty set of quaternionic lines of compact weights $k=0,1$. "
           r"Assume $y+(l+1)/2\leq\ell$ for each fixed line of weight $l$ and exponent $y$. On each moving line "
           r"assume $x>\ell+3/2$ if $k=0$ and $x>\max(\ell,1/2)$ if $k=1$. Then a first-level type satisfying (3.3) "
           r"meets the hypotheses of Theorem 3.12.", "3.6 3.7 3.9 3.10 3.12 5.2",
           r"Raise the first large-row zero and either lower the last small-row one or raise the first small-row zero. Use contraction or exterior multiplication to prove detection.",
           r"Use $\mathrm{Spin}(5)$ to $\mathrm{Spin}(4)$ interlacing and end branching to enumerate all contributing types. Compute the two exchange constants $(l+4)/2,(l+1)/2$ and the end constants $m+3/2,m$.",
           r"Compare moving differences, sums and ends with their constants, check the compact boundaries, and apply deformation and transfer.",
           reuse=("ClassicalFPP.AbsoluteSpectralGap.quaternionic_weight_zero",
                  "ClassicalFPP.AbsoluteSpectralGap.quaternionic_weight_one",
                  "ClassicalFPP.quaternionic_exchange_bounds")),
    family("5.case", "quaternionicsp", r"$G=\mathrm{Sp}(p,q)$", "2.3 3.1 3.2 3.3 3.4 5.1 5.2 5.3",
           GAP + r"Suppose that the invariant Hermitian form is not indefinite on the first level. Normalize it to be positive there. "
           r"Choose a lowest compact type. On the fine Cartan a pair of content $c$ contributes $c\pm x$ with $x\geq0$. "
           r"The determinant twist on the Siegel Levi translates the centres by $(p+q+1)/2$. "
           r"Theorem 2.3 fixes one real normalization on the entire lowest isotypic space. By Lemma 5.1 no negative direction on the unitary Levi can lower a coordinate of content greater than one.",
           r"Suppose no pair of content at most one reaches $h$. Apply the unitary boundary argument to the consecutive blocks and their contragredients. "
           r"All coordinates of content below $h$ then have absolute value at most $\ell$, and all coordinates of content at least $h$ are at least $h$. "
           r"Induction in stages preserves these coordinates after restoration of the half-sum of the nilradical roots. "
           r"The upper segment is nonempty, and a double root makes the parabolic proper. Lemma 3.4 gives a contradiction.",
           r"Order the rows by their numbers of terminal zeros. For the retained group $\mathrm{Sp}(s+m,s)$ of Proposition 5.2, write "
           r"$\lambda=(\lambda_1,\ldots,\lambda_s)$ for the second row and $x_i\geq0$ for the line exponents. "
           r"Adjoining $0$ to the unmatched coordinates $1,\ldots,m$ gives $m\leq\ell$. Put $I=\{i:x_i+(\lambda_i+1)/2\geq h\}$. "
           r"Every pair of content at most one is retained, so $I$ is nonempty.",
           r"If $\ell<1$, then $m=0$ and $\lambda_i\leq 2m+1=1$. Otherwise the boundary estimates of Theorem 3.2 "
           r"exclude a reaching line of higher weight, since each retained centre is at most $m+1<h$. Hence $x_i+(\lambda_i+1)/2\leq\ell$ for $i\notin I$. "
           r"For $i\in I$ with $\lambda_i=0$, the coordinate $x_i-1/2\geq h-1>\ell$ must be at least $h$, so $x_i>\ell+3/2$. "
           r"If $\lambda_i=1$, then $x_i\geq h-1>\ell$, and $x_i\leq1/2$ would give $\ell<1-x_i<h$.",
           r"Restriction to the retained axes gives the compact weight $(0^{s+m}\mid\lambda)$. The noncompact shift vanishes on those axes. "
           r"For a proper Levi, the tensor product rule identifies the corresponding isotypic space with the exterior compact type held fixed. "
           r"For the whole group, only the ordering of the rows changes. The same restriction computes both possible signed changes of weight.",
           r"The ordinary correspondence and reordering of associated parabolics place the retained constituent in the prescribed induction. "
           r"By Proposition 5.2 the lowest type has multiplicity one, so it selects that constituent at the initial point. "
           r"Proposition 5.3 gives opposite signs on the lowest type and a neighbour. The neighbour raises the first zero of the first row and either lowers the last one or raises the first zero of the second row. "
           r"By Theorem 2.3 for a proper Levi, or by transport of the form for the whole group, both signs occur on the first level of $X$, a contradiction."),
    result("6.1", "Lemma", "orthcontents", "Orthogonal contents and strict compact boundaries",
           ORTH + COUNTS + r"Counting only compact sites, one has "
           r"$c(B)=\max(0,B-(\epsilon+\delta)/2-n_<(B)-t(B)/2)$. The extra real coordinate in odd–odd "
           r"signature has content zero. Each positive interval gives unitary data up to a common twist, "
           r"and any gap of more than one in the contents gives strict compact boundary inequalities.", "",
           r"Project the sorted sites after subtracting the half-sum of positive roots and treat the terminal type $D$ inequalities and the additional odd–odd coordinate.",
           r"Compute the common unitary shift and show that equal consecutive entries of a compact row give content difference at most one."),
    result("6.2", "Proposition", "orthtransfer", "Transfer of the integral orthogonal witnesses",
           ORTH + r"Assume the compact weights are integral. The witnesses of Theorem 3.2 on positive blocks transfer "
           r"to ambient first-level types. At a terminal zero on an odd-dimensional row with positive content, use "
           r"the direction raising that row.", "2.3 3.2 6.1",
           r"Analyze the single site one of content $1/2$ in mixed parity. Identify the inward direction on a balanced block and the allowable extension on a crossing block.",
           r"Check the exterior inequalities at the zero block and apply the orthogonal vector tensor rule, including both allowed signs at an even end."),
    result("6.3", "Lemma", "orthnormal", "The integral orthogonal residual datum",
           ORTH + OTAIL + r"The retained blocks give $\mathrm{SO}_0(c+d,c)$ with zero shift and lowest type "
           r"$U=(0\mid l_1,\ldots,l_r,1^j,0^{s-r-j})$, where $d+1\geq l_1\geq\cdots\geq l_r\geq2$. "
           r"The inducing factors are $D_{l_i}|\det|^{y_i}$ of lowest circle degrees $l_i$, $f=c-2r$ real "
           r"lines of which $j$ are odd, and the trivial representation of $\mathrm{SO}(d)$. The fixed compact "
           r"coordinates run from $\sigma/2$ to $d/2-1$ in unit steps. For $f>0$ the standard module $S$ satisfies $[S:U]=1$.",
           "2.3 6.1", r"Pair the retained sites and identify their plane degrees, the line parities and the unmatched compact string. Check the exterior roots cancel on residual coordinates.",
           r"Prove multiplicity one for the appropriate signed harmonic Schur constituent, including the complementary character at middle column height."),
    result("6.4", "Proposition", "orthdeformation", "Deformation of integral orthogonal residual lines",
           r"Take the standard module in Lemma 6.3 with nonnegative exponents and Hermitian selected quotient. "
           r"Move the exponents $x_i$ of a nonempty set $I$ of real lines by the same $v\geq0$. If $d=0$ and $c$ is odd, "
           r"leave a zero line fixed. Assume $x_i>d/2$ when $d>0$, $x_i+x_{i'}>1$ for distinct $i,i'\in I$, "
           r"$x_i-z>1$ for every fixed line exponent $z$, and $x_i-y_a>(l_a+1)/2$ for every discrete series plane. "
           r"Then Theorem 3.12 applies to an ambient bottom-layer first-level type.", "2.4 3.8 3.12 4.9 6.3",
           r"Contract at a moving odd axis if present, and otherwise wedge at a moving even axis. Check Hodge duality at middle height and the orthogonal vector rule, including the unchanged odd constituent.",
           r"Bound degrees on two real lines, on a line and plane, and at the sphere end; at the end the transition constant is $d/2$. Verify all complementary factors are injective.",
           r"Verify Hermiticity of the selected family, using the fixed axis in odd–odd signature."),
    family("6.case", "realorth", r"$G=\mathrm{SO}_0(P,Q)$ and its inflated nongenuine spin modules",
           "3.3 3.4 3.5 6.1 6.2 6.3 6.4 10.1",
           r"At an ordinary gap, Lemma 3.4 gives proper good-range induction unless a zero-block line moves. For exponents $x_i,x_{i'}$ of distinct moving lines, a fixed line exponent $z$, and a plane of degree $l_a$ and exponent $y_a$, Proposition 6.4 uses $$x_i+x_{i'}>1,\qquad x_i-z>1,\qquad x_i-y_a>(l_a+1)/2.$$ The end requires $x_i>d/2$ if the residual signature difference $d$ is positive.",
           r"At a type $D$ terminal violation, a zero gives an ordinary gap. Otherwise the residual lines all move, or terminal separation applies. At a type $B$ terminal violation, exclude the balanced content-$1/2$ block or reduce to $d=1$ with all lines moving."),
]

SPIN = (
    r"A representation of $\mathrm{Spin}_0(P,Q)$ is genuine if the central kernel of its map to "
    r"$\mathrm{SO}_0(P,Q)$ acts by its nontrivial character. "
)
EXCEPTION = (
    r"In the mixed-parity genuine case left by Proposition 7.2, let $s$ be the length of the terminal "
    r"odd-row string of entries $1/2$. Retain its sites $Y_t=2t-1/2$ ($1\leq t\leq s$) and the even sites "
    r"$X_1<\cdots<X_r\leq2s+1/2$; put $m=s-r$. "
)
FAMILIES += [
    result("7.1", "Lemma", "minimalspin", "A negative type in a genuine minimal principal series",
           SPIN + r"Let $G=\mathrm{Spin}_0(c+d,c)$ with either $d=2a+1\geq1$, $c\geq1$, or $d=0$, $c\geq2$. "
           r"For the two compact defining spaces $E,F$, let $S_E,S_F$ be spin modules, choosing a half-spin in "
           r"even dimension and the nontrivial $\mathrm{Spin}(1)$ character in dimension one. Let $S'_E$ be the target "
           r"of Clifford multiplication $E_{\mathbb C}\otimes S_E\to S'_E$. If $J$ is the constituent of a genuine "
           r"minimal principal series containing $U=S_E\boxtimes S_F$, is Hermitian when $d=0$, and has parameter "
           r"outside the fundamental parallelepiped, some constituent of $S'_E\boxtimes(F_{\mathbb C}\otimes S_F)$ "
           r"has a negative vector in $J$ relative to $U$.", "2.4 3.8 3.9 3.10 3.12",
           r"Compute the character on the group of even subsets of the paired axes, including the full-subset scalar when $d=0$ and $c$ is even. Deduce lowest-type multiplicity one.",
           r"In odd split rank use an ordinary gap and keep all zero exponents fixed. The vanishing roots and their parabolic are constant. The same tempered summand is selected throughout, and uniqueness of its Langlands datum at the Hermitian starting point establishes its invariance under opposition composed with $\theta$.",
           r"Apply Clifford multiplication on the moving axes. Verify exchange threshold one and spin end threshold zero, then apply Theorem 3.12.",
           reuse=("ClassicalFPP.SpinClifford.endTransition_eq", "ClassicalFPP.SpinClifford.endTransition_ne_zero")),
    result("7.2", "Proposition", "spinreduction", "Reduction to the exposed odd half-integral wall",
           SPIN + HYP + LEVEL + POSITIVE
           + r"Suppose $X$ is genuine and $\Lambda$ lies outside the fundamental parallelepiped. After interchanging "
           r"the compact rows if necessary, the only remaining case is $(P,Q)=(2P',2Q'+1)$ with all contents positive, "
           r"$a_i-a_{i+1}\leq1$ for the decreasing absolute coordinates of $\Lambda$, and $1/2<h=a_n\leq1$. "
           r"There is a permitted lowest type ending in $1/2$ on the odd row.",
           "3.2 3.3 3.4 3.5 6.1 7.1",
           r"Determine the zero-content blocks from the terminal half-spin strings. Transfer the minimal residual type from Lemma 7.1 using the complete shorter string.",
           r"Examine the single and double exposed sites $3/2$. Check the permissible unitary directions, including the neighboring balanced block when the odd increase is obstructed.",
           r"Exclude ordinary gaps by spectral separation; treat the terminal inequalities and the forced zero in odd–odd signature."),
    result("7.3", "Lemma", "spinnormal", "The exceptional spin datum and the ambient detecting type",
           EXCEPTION + r"The residual factor is $\mathrm{Spin}_0(2r,2s+1)$ with zero shift and lowest type "
           r"$V_\lambda\boxtimes S$, where $S$ is odd spin, $\lambda_i=l_i-1/2$, and "
           r"$2m+3\geq l_1\geq\cdots\geq l_r\geq2$. Its factors are $D_{l_i}|\det|^{x_i}$, $x_i\geq0$, "
           r"and the spin module of $\mathrm{Spin}(2m+1)$. Under the positivity and exclusion hypotheses of "
           r"Proposition 7.2, $I=\{i:x_i\geq(l_i-1)/2+h\}$ is nonempty. Put $k_0=\min_{i\in I}l_i$ and let $j$ "
           r"be the first index of degree $k_0$. Then $V_{\lambda+e_j}\boxtimes S$ is ambient bottom layer and occurs at level $\mathfrak p$.",
           "2.3 3.1 3.2 6.1 7.2",
           r"Count paired sites and the unmatched contents $1,\ldots,m$, check the exterior shift, and identify the plane degrees.",
           r"Either a retained content-$1/2$ rectangle supplies a moving plane, or a negative endpoint is required by the good-range inequalities. Exclude the possibility that every negative endpoint is exterior.",
           r"An obstruction to increasing the even row forces $X_r=2s-1/2$ or $2s+1/2$. For each endpoint produce the admissible unitary witness on its chain. Apply the minuscule rule and odd Clifford multiplication."),
    result("7.4", "Lemma", "spinlocal", "Plane-exchange and isotropic two-plane end constants",
           r"For two real discrete series planes $D_L|\det|^x,D_K|\det|^y$ of lowest circle degrees "
           r"$L\geq K\geq2$, the transition $(L,K)\to(L+1,K-1)$ has parameter $u=x-y$ and constant "
           r"$\kappa=(L-K+2)/2$. Negate both second coordinates for the opposite orientation. The operators "
           r"normalized on the lowest local type in opposite orders are inverse there for all real $u$. "
           r"For the isotropic two-plane end of $\mathrm{Spin}_0(2,2b+1)$ and $2\leq k\leq2b+1$, the transition "
           r"$(k-1/2,S)\to(k+1/2,S)$, with $S$ odd spin, has parameter $x$ and constant $k/2$.",
           "3.6 3.7 3.9",
           r"On the two-plane Grassmannian, compute the projected multiplier using the two $\mathrm{SU}(2)$ weights and evaluate the compact Casimir difference. Prove the multiplication coefficient is nonzero.",
           r"Establish lowestness and multiplicity one at the end. In the infinitesimal action sum the paired compact rotations, the split plane with half-density, and all residual axes to obtain $x+k/2$.",
           reuse=("ClassicalFPP.SpinClifford.genuine_twoPlane_norm_of_product_occurrence",)),
    result("7.5", "Lemma", "orientation", "Orientation parity under tempered plane permutations",
           r"For $a\geq1$ and $l_i\geq2$, the tempered representation of $\mathrm{GL}(2a,\mathbb R)$ induced from "
           r"$D_{l_1}\boxtimes\cdots\boxtimes D_{l_a}$ restricts to its positive-determinant subgroup as two inequivalent "
           r"irreducible representations. They are indexed by the parity of the number of negatively oriented planes. "
           r"Plane permutations preserve this parity. The assertion holds for products restricted to positive total "
           r"determinant and for the corresponding spin Levi.", "7.4",
           r"Use irreducibility of the full tempered induction and restriction to the index-two subgroup. The two orientation classes are represented in the inducing fiber.",
           r"Show that each plane interchange has determinant one, that the cover splits on the positive general linear subgroup, and that the normalized interchange preserves the chosen summand at equal exponents."),
    family("7.case", "genuinespin", r"genuine representations of $G=\mathrm{Spin}_0(P,Q)$",
           "2.4 3.10 3.11 3.12 7.2 7.3 7.4 7.5",
           r"In the exceptional datum write $l_i$ for the plane degrees, $h$ for the upper endpoint of the gap, and $S$ for the compact spin factor. Lemma 7.3 gives $$I=\{i:x_i\ge(l_i-1)/2+h\},\qquad k_0=\min_{i\in I}l_i,\qquad U=V_\lambda\boxtimes S,\quad V_\tau=V_{\lambda+e_j}\boxtimes S,$$ where $\lambda_i=l_i-\tfrac12$ and $j$ is a moving index of degree $k_0$, placed first among its equals. Prove $[S(v):U]=1$ for the induced family and $\Phi_zP_\tau\ne0$ by odd Clifford multiplication.",
           r"Use partial sums of the plane weights to exclude all additional exchange types except $(L+1,\pm(K-1))$ with $L=k_0$. Compare the local parameters with the constants of Lemma 7.4.",
           r"Prove regularity of sorting in both orders and preservation of the selected orientation through simultaneous equalities; then apply Theorem 3.12."),
    result("8.1", "Lemma", "starresidual", "The residual determinant character for a quaternionic orthogonal group",
           r"Let $d=2r+\delta$, $r\geq1$, $\delta\in\{0,1\}$, and take $\mathrm{SO}^*(2d)$ or its connected "
           r"spin cover. For $t\in\{0,\pm1/2\}$ when $\det^t$ exists on the chosen compact group, let $J_t(x)$ be "
           r"the constituent of minimal induction containing $U_t=\det^t$, with its prescribed compact character and "
           r"reduced-norm exponents $x_1\geq\cdots\geq x_r\geq0$. Put $\mathfrak p^+=\bigwedge^2\mathbb C^d$, "
           r"$\mathfrak p^-=(\mathfrak p^+)^*$. If the parameter lies outside the fundamental parallelepiped, "
           r"then for each $\epsilon=\pm1$ such that $\epsilon t\leq0$, the type $U_t\otimes\mathfrak p^\epsilon$ "
           r"has a negative vector in $J_t(x)$ relative to $U_t$.", "2.4 3.6 3.7 3.12 9.1",
           r"Restrict $U_t$ to the compact centralizer; show it is lowest of multiplicity one. The spectral pairs are $x_i+1/2,|x_i-1/2|$, with the additional coordinate $|t|$ when $\delta=1$.",
           r"Move all high pairs at an ordinary gap and all exponents at a terminal violation. On the compact area forms compute the exchange constant two and end constant $1/2+\delta+\epsilon t$.",
           r"Detect both noncompact directions by multiplication and exclude complementary kernels for the asserted sign."),
    family("8.case", "quaternionicorth", r"$G=\mathrm{SO}^*(2n)$ and its connected spin cover",
           "2.3 3.2 3.3 3.4 3.5 8.1",
           r"Fold the signed compact sites and take the maximal paired or alternating residual interval. In Lemma 8.1 its lowest type is $U_t=\det^t$, $t=0,\pm\tfrac12$. On $\mathrm{SO}^*(2d)$ set $\mathfrak p^+=\bigwedge^2\mathbb C^d$ and $\mathfrak p^-=(\mathfrak p^+)^*$. With the form positive on $U_t$, $$\Lambda(J_t(x))\notin\mathrm{FPP},\quad \epsilon t\le0\quad\Longrightarrow\quad n_-\bigl(J_t(x)[U_t\otimes\mathfrak p^\epsilon]\bigr)>0.$$",
           r"Check that at least one direction with $\epsilon t\leq0$ is bottom layer and occurs by exterior Pieri. Handle the isolated integral zero separately.",
           r"Use the residual bound and spectral separation for an ordinary gap; for a terminal violation apply the residual fork bound or full unitary Levi separation."),
]

W = (
    r"Write $W_{\mathbb F}(s)$ for the complexification of the real space of traceless "
    r"self-adjoint $s$-by-$s$ matrices over $\mathbb F$, with the conjugation action of the maximal compact subgroup. "
)
FAMILIES += [
    result("9.1", "Lemma", "sphericalgl", "The first-level type of a spherical general linear quotient",
           r"Let $\mathbb F=\mathbb R,\mathbb C$ or $\mathbb H$ and $s\geq2$. " + W
           + r"Let $J(\nu)$ be a Hermitian spherical quotient of $\mathrm{GL}(s,\mathbb F)$ with real diagonal "
           r"exponents $\nu_1\geq\cdots\geq\nu_s$. If $\nu_i-\nu_{i+1}>\dim_{\mathbb R}\mathbb F$ for some "
           r"$i<s$, its $W_{\mathbb F}(s)$-isotypic space has a negative vector relative to the spherical vector.",
           "3.6 3.7",
           r"For $\mathbb C$ use the spherical complex-group theorem. For $\mathbb R,\mathbb H$, identify compact multiplicities with the traceless diagonal space. On $e_i-e_{i+1}$ the simple operator has scalar $(d-u)/(d+u)$, with $d=\dim_{\mathbb R}\mathbb F$ and $u=\nu_i-\nu_{i+1}$.",
           r"Choose a nonnegative gap midpoint $h$ and set $z_i=\mathbf1_{\nu_i>h}-\mathbf1_{\nu_i<-h}$, $\nu(t)=\nu+tz$. Factor the long operator normalized on the spherical line into the fixed internal and the invertible complementary operators.",
           r"The limiting complementary reflections send $z$ to $-z$. Constant rank of the self-adjoint operator preserves the negative index to $t=0$, and the image theorem identifies it on the quotient."),
    result("9.2", "Proposition", "gltransfer", "First-level transfer for real and quaternionic general linear groups",
           r"Let $\mathbb F=\mathbb R$ or $\mathbb H$ and $G=\mathrm{GL}(n,\mathbb F)$. " + W + HYP
           + r"Fix a lowest type $V_\mu$ of $X$. If $\Lambda_i-\Lambda_{i+1}>1$ for some adjacent coordinates, "
           r"then some irreducible constituent $V_\tau$ of $V_\mu\otimes W_{\mathbb F}(n)$ has a negative vector "
           r"in $X[\tau]$ relative to $V_\mu$.", "2.3 9.1",
           r"Use the lowest-type correspondence to extract the twisted spherical complex factors and the residual factors. If all satisfy their gap bounds, separate the ambient lists by a compact noncentral element and obtain proper good-range induction.",
           r"For a violating factor transfer its negative index. Verify the extremal compact change over $\mathbb H$ and the horizontal two-strip rule over $\mathbb R$, including the boundary on the lengths of the first two columns."),
    family("9.case", "typea", r"$G=\mathrm{SL}(N,\mathbb R)$ or $\mathrm{SU}^*(2n)$", "2.3 3.1 9.2",
           r"For a spherical inducing factor let $W_{\mathbb F}(s)$ be the complexified traceless self-adjoint matrices. Lemma 9.1, with the form positive on the spherical line, gives $$\nu_i-\nu_{i+1}>\dim_{\mathbb R}\mathbb F\quad\Longrightarrow\quad n_-(J(\nu)[W_{\mathbb F}(s)])>0.$$ Transfer by Proposition 9.2 and extend by positive scalars for $\mathrm{SU}^*(2n)$ and odd $N$. For $N=2$ use $\mathrm{SL}(2,\mathbb R)\simeq\mathrm{SU}(1,1)$.",
           r"For even $N\geq4$, extend to the positive-determinant group and then extend or induce across its two components. Prove that a proper weakly good realization would restrict to one of the original module.",
           r"In the induced case distinguish the two orientations, prove the witness occurs in the prescribed summand, and use the signed orthogonal Pieri rule for the complex-factor witness."),
    result("10.1", "Lemma", "isogeny", "Invariance under finite central coverings",
           r"Let $\pi:G_1\to G_2$ be a finite central covering of connected semisimple groups and $X$ an irreducible "
           r"Hermitian Harish-Chandra module for $G_2$. " + LEVEL
           + r"Inflation along $\pi$ preserves $X_{\leq\mathfrak p}$ and its invariant form. The module $X$ is "
           r"cohomologically induced in the weakly good range from a proper $\theta$-stable parabolic if and only "
           r"if its inflation has such a realization.", "2.1 2.3",
           r"Put $D=\ker\pi$. The kernel acts trivially on each inflated compact type and on $\mathfrak p$. Consequently $$(\pi^*X)_{\leq\mathfrak p}=\pi^*(X_{\leq\mathfrak p}),\qquad \chi_D(R^S_{\mathfrak q}Z)=\chi_D(Z)$$ for every irreducible inducing datum $Z$ with nonzero induced module; the second equality uses the trivial action on the nilradical.",
           r"The Levi upstairs is the inverse image of the Levi downstairs. If the induced module descends, its trivial $D$-character forces $Z$ to descend. Conversely, inflation commutes with induction and preserves the root inequalities.",
           reuse=("ClassicalFPP.centralKernel_descent", "ClassicalFPP.invariant_subspace_inflation_iff",
                  "ClassicalFPP.hermitian_invariance_inflation_iff")),
    result("10.2", "Corollary", "productcor", "Finite central quotients of products",
           r"Let $G=(\prod_{i=1}^tG_i)/Z$, where each $G_i$ is a connected linear group with simple classical "
           r"real Lie algebra and $Z$ is finite and central. " + HYP + LEVEL
           + r"If a simple coroot pairs with $\Lambda$ by more than one, the invariant form is indefinite on $X_{\leq\mathfrak p}$.",
           "1.1 2.1 10.1",
           r"Inflate to the product and factor both the module and its invariant form. A proper weakly good realization of the violating factor would induce one on the product.",
           r"Write $h=c\bigotimes_j h_j$. For opposite-sign first-level vectors $v_\pm$ in factor $i$, choose fixed nonisotropic lowest-type vectors $w_j$ in all other factors. The resulting tensors $u_\pm$ lie in the first level and satisfy $$h(u_\pm,u_\pm)=c\,h_i(v_\pm,v_\pm)\prod_{j\ne i}h_j(w_j,w_j).$$ The common nonzero factor preserves opposition of signs under descent.",
           reuse=("ClassicalFPP.indefinite_firstLevel_of_witnesses",)),
]
