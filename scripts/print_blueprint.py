"""Typeset the mathematical outline of the proof of Theorem 1.1."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
OUTLINE = ROOT / "docs" / "outline"
STEM = "FPP-algebraic-blueprint"

OUTLINE_TEX = r"""\documentclass[11pt,a4paper]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,amssymb,amsthm,microtype}
\usepackage[a4paper,left=23mm,right=23mm,top=18mm,bottom=20mm]{geometry}
\usepackage[hidelinks]{hyperref}
\hypersetup{pdftitle={MANUSCRIPT_TITLE},pdfsubject={Formalization blueprint}}
\setlength{\parindent}{0pt}\setlength{\parskip}{3pt}
\AtBeginDocument{\setlength{\abovedisplayskip}{5pt plus 1pt minus 1pt}%
 \setlength{\belowdisplayskip}{5pt plus 1pt minus 1pt}%
 \setlength{\abovedisplayshortskip}{3pt}\setlength{\belowdisplayshortskip}{4pt}}
\setlength{\jot}{2pt}\raggedbottom
\newcommand{\g}{\mathfrak g}\newcommand{\kfr}{\mathfrak k}
\newcommand{\pfr}{\mathfrak p}\newcommand{\qfr}{\mathfrak q}
\newcommand{\ufr}{\mathfrak u}\newcommand{\lfr}{\mathfrak l}
\newcommand{\R}{\mathbb R}\newcommand{\C}{\mathbb C}\newcommand{\HH}{\mathbb H}
\newcommand{\Hom}{\operatorname{Hom}}\newcommand{\rank}{\operatorname{rank}}
\newcommand{\hw}{\operatorname{hw}}\newcommand{\FPP}{\mathrm{FPP}}
\newcommand{\Sp}{\mathrm{Sp}}\newcommand{\SO}{\mathrm{SO}}\newcommand{\Spin}{\mathrm{Spin}}
\newcommand{\GL}{\mathrm{GL}}\newcommand{\SU}{\mathrm{SU}}
\newcommand{\step}[1]{\par\addvspace{4pt}\textbf{#1.}\enspace\ignorespaces}
\begin{document}
\pdfbookmark[0]{First-level indefiniteness}{first}
{\centering\LARGE\bfseries DISPLAY_TITLE\par}
{\centering\large Formalization blueprint\par}
\medskip

\step{The first noncompact level (Definition 2.1)}
Let $G$ be connected and linear with simple classical real Lie algebra, $K$ a maximal
compact subgroup, and $\g=\kfr\oplus\pfr$ the complexified Cartan decomposition.
For an irreducible Hermitian $(\g,K)$-module $X$ with invariant form $h_X$, put
\[
 M_\tau(X)=\Hom_K(V_\tau,X),\qquad [X:\tau]=\dim M_\tau(X),\qquad
 X[\tau]=\operatorname{im}\bigl(M_\tau(X)\otimes V_\tau\xrightarrow{\rm ev}X\bigr).
\]
Here $V_\tau$ is an irreducible $K$-type and $\mathrm{ev}(f\otimes u)=f(u)$.
If $\rho_c$ is the half-sum of the positive compact roots, then
\[
 \mathcal L(X)=\underset{[X:\mu]>0}{\arg\min}\,\|\mu+2\rho_c\|^2,\qquad
 X_{\leq\pfr}=\sum_{\mu\in\mathcal L(X)}
 \left(X[\mu]+\sum_{V_\tau\subset V_\mu\otimes\pfr}X[\tau]\right).
\]

\step{Theorem 1.1}
Let $\Lambda$ be the dominant real infinitesimal character of $X$ and $\Pi$ the simple roots.
A proper weakly good realization consists of a proper $\theta$-stable
$\qfr=\lfr+\ufr$ and an irreducible Levi module $Z$ of infinitesimal character $\lambda_Z$ such that
\[
 S=\dim_{\C}(\ufr\cap\kfr),\qquad
 X\simeq R^S_{\qfr}(Z)\ne0,\qquad
 \langle\operatorname{Re}(\lambda_Z+\rho(\ufr)),\beta^\vee\rangle\ge0
 \quad(\beta\in\Delta(\ufr)).
\]
Here $\rho(\ufr)$ is the half-sum of the nilradical roots. Suppose $X$ has no such realization. Then
\[
 \underbrace{\exists\alpha\in\Pi:\ \langle\Lambda,\alpha^\vee\rangle>1}_{\Lambda\notin\FPP}
 \quad\Longrightarrow\quad
 \exists x_+,x_-\in X_{\leq\pfr}:\ h_X(x_+,x_+)>0>h_X(x_-,x_-).
\]

Lean checks the statement for specified Cartan and compact weight data. Their
identification for each group and the proof of Theorem 1.1 remain to be formalized.

\step{Bottom layer and separation (Theorem 2.3, Lemmas 3.3--3.5)}
If $h_X|_{X_{\leq\pfr}}$ takes no opposite signs, orthogonality and nondegeneracy give
$ch_X|_{X_{\leq\pfr}}>0$ for some $c\in\R^\times$. For corresponding lowest weights
$\xi$ of $Z$ and $\mu$ of $X$, the compatibly normalized bottom-layer signatures satisfy
\[
 \mu=\xi+2\rho(\ufr\cap\pfr),\quad \mu+\Delta\ \text{$K$-dominant}
 \ \Longrightarrow\ \operatorname{sig}_X(\mu+\Delta)\supseteq\operatorname{sig}_Z(\xi+\Delta).
\]
Apply the unitary signatures of Theorems 3.1--3.2. If the separated initial block $I$
has $\lambda_i\ge h>\ell\ge|\lambda_j|$ for $i\in I$, $j\notin I$, with $h>0$, then
\[
 \lambda_i\pm\lambda_j\ge h-\ell>0,\qquad
 \lambda_i+\lambda_{i'}\ge2h>0\quad(i\ne i'\in I).
\]
The additional pairings are $2\lambda_i>0$ in type $B$ and $\lambda_i>0$ in type $C$.
When $\ufr\ne0$, induction in stages gives the excluded proper realization
$X\simeq R^S_{\qfr}(Z)$. In the residual case the contradiction follows from Theorem 3.12.

\step{Formalized compact multiplicities}
Let $\widehat K$ be the irreducible types of a compact group $K$, possibly disconnected.
For smooth locally finite $K$-modules,
\[
 \begin{gathered}
 0\to X'\to X\to X''\to0
 \ \Longrightarrow\ 0\to M_\tau(X')\to M_\tau(X)\to M_\tau(X'')\to0,\\
 M_\tau(X)\otimes V_\tau\xrightarrow[\rm ev]{\sim}X[\tau],
 \qquad X=\bigoplus_{\tau\in\widehat K}X[\tau].
 \end{gathered}
\]

\step{Cohomological induction: existence and independence}
Write $K_{\C}$ and $M$ for the complexified maximal compact and compact Levi groups.
For an algebraic $(\lfr,M)$-module $Z$, put $Z^\#=Z\otimes\det\ufr$, with trivial
$\ufr$-action. Set $C=\operatorname{Coind}_{(\qfr,M)}^{(\g,M)}Z^\#$.
Let $\Gamma_M^{K_{\C}}$ be the right adjoint of restriction from $(\g,K_{\C})$ to
$(\g,M)$. Every algebraic $(\g,M)$-module admits an injective resolution.
For any two such resolutions $A_j\to I_j^\bullet$ and every $n\ge0$,
\[
 A_1\cong_{(\g,M)} A_2\quad\Longrightarrow\quad
 H^n(\Gamma_M^{K_{\C}}I_1^\bullet)\cong_{(\g,K_{\C})} H^n(\Gamma_M^{K_{\C}}I_2^\bullet).
\]
For $A_1=A_2=C$, this cohomology is $\mathcal R^n_{\qfr}(Z)$.

\newpage
\pdfbookmark[0]{Theorem 3.12: deformation and transfer}{deform}
\section*{Theorem 3.12. Deformation and transfer}
Write the corresponding Levi module as $Z=Z_{\rm res}\boxtimes Z_u$.
On the residual factor take $S(v)=I_P(\sigma,\nu_0+vz)$, $v\ge0$, and fix a lowest
type $U$ of multiplicity one. For the finite tempered decomposition $T=\bigoplus_\eta T_\eta$,
let $I(T_\eta)$ denote the induction with $T_\eta$ in the chosen Levi factor. Lemma 3.10 gives
\[
 1=[S(v):U]=\sum_\eta[I(T_\eta):U]
 \quad\Longrightarrow\quad
 [I(T_\eta):U]=\delta_{\eta,\eta_0}\quad\text{for a unique }\eta_0 .
\]
On this induced summand let $J(v)$ be the irreducible constituent containing $U$.
The hypotheses (D1)--(D5) require
\[
 \begin{gathered}
 J(0)=Z_{\rm res},\qquad J(v)\text{ Hermitian},\qquad
 A(v)=C(v)B(v),\qquad z|_{[\lfr_0,\lfr_0]}=0,\\
 V_\tau\subset U\otimes\pfr_{\rm res},\qquad
 \Phi_z(Y\otimes u)=z(Y_a)\phi(u),\qquad \Phi_z P_\tau\ne0 .
 \end{gathered}
\]
Here $\lfr_0$ is the Levi algebra of the first factor $B$, $\phi$ is compact evaluation at
the identity, $Y_a$ the split component of $Y$, and $P_\tau$ the isotypic projection.
All other data in $B$ are fixed. Each factor of $C(v)$ is regular and injective on every
local type contributing to $\tau$. Each reordering preserves $\eta_0$ and is regular and
invertible on $U,\tau$, also at equal exponents (Lemma 3.11). On the multiplicity-one
local types of Lemma 3.7, the scalar is $(u-\kappa)/(u+\kappa)$ up to a fixed Weyl sign.

Let $n_-$ denote the negative index, and normalize the form to be positive on $U$.
Then $n_-(J(0)[\tau])>0$. Write $\hw$ for highest weight. If $\Delta=\hw(\tau)-\hw(U)$, $\mu+\Delta$ is dominant,
and $V_{\mu+\Delta}\subset V_\mu\otimes\pfr$, then $h_X|_{X_{\leq\pfr}}$ is indefinite.

\step{Proof}
Apply the Langlands image theorem and the meromorphic factorization of the normalized
long intertwiner, the two assumed inputs. The central twist fixes $B_\tau$. Hence
\[
 M_\tau(J(v))\simeq\operatorname{im}A_\tau(v),\qquad
 [J(v):\tau]=\rank\bigl(C_\tau(v)B_\tau\bigr)=\rank B_\tau . \tag{3.4}
\]
Pull back $h_v$ from $J(v)$ to $U(\lfr_{\rm res})U\twoheadrightarrow J(v)$ and fix
$h_v|_U=\langle\, ,\,\rangle_K$. For $D_i\in U(\lfr_{\rm res})$ and $u_i\in U$,
choose $w_i(v)=P_\tau\pi_v(D_i)u_i$ whose images form a basis at $v_0$. Then
\[
 G_{ij}(v)=h_v(w_i(v),w_j(v))
 =\langle u_i,P_U\pi_v(D_i^\dagger)P_\tau\pi_v(D_j)u_j\rangle_K\in\C[v].
\]
The adjoint satisfies $Y^\dagger=-Y$ for real $Y$. Since $\det G(v_0)\ne0$, (3.4)
gives a basis of the same size near $v_0$. Its inertia is locally constant, hence
constant on $[0,\infty)$. By Lemma 3.6 choose real $Y$ and $u\in U$ such that
$P_\tau M_z(Y)u\ne0$, where $\pi_v(Y)=\pi_0(Y)+vM_z(Y)$. For $w_v=P_\tau\pi_v(Y)u$,
\[
 \begin{aligned}
 h_v(w_v,w_v)&=-v^2\|P_\tau M_z(Y)u\|^2+O(v)<0 \quad(v\gg0),\\
 n_-(J(0)[\tau])&=n_-(J(v)[\tau])>0 .
 \end{aligned}
\]
Tensor with fixed nonisotropic lowest-type vectors on the remaining factors.
The bottom-layer inclusion of Theorem 2.3 now gives
\[
 \mu+\Delta\text{ dominant},\quad V_{\mu+\Delta}\subset V_\mu\otimes\pfr
 \quad\Longrightarrow\quad h_X|_{X_{\leq\pfr}}\ \text{indefinite}.\qquad\square
\]

\step{Middle-degree comparison and Hermitian duality}
Write $P_M^{K_{\C}}$ for the left adjoint of restriction. For $H=K_{\C},M$ suppose
that $H(\C)$ separates $\mathcal O(H)$, a direct sum of finite-dimensional
subcoalgebras with $\C\,1$ as a summand. Fix
$\varepsilon:\det(\kfr/\operatorname{Lie}M)^*\simeq\C$.
There is a natural isomorphism of functors from $(\g,M)$- to $(\g,K_{\C})$-modules
\[
 E^\varepsilon:L_S P_M^{K_{\C}}\xrightarrow{\ \sim\ }R^S\Gamma_M^{K_{\C}},
 \qquad S=\dim_{\C}(\ufr\cap\kfr).
\]
For any algebraic Levi module $Z$ set $X=\mathcal R^S_{\qfr}(Z)$ and
$W=U(\kfr)\otimes_{U(\overline{\qfr}\cap\kfr)}Z^\#$ for the opposite parabolic $\overline{\qfr}$.
Point separation for $K_{\C},M$ gives the compact Zuckerman bottom-layer morphism
\[
 \beta_Z:R^S\Gamma_{\kfr,M}^{K_{\C}}(W)\longrightarrow X|_{\kfr}.
\]
If the adjoint action is defined over the given real form and $Z$ is irreducible and
weakly good with finite $M$-multiplicities and a nondegenerate invariant Hermitian form,
then $X\cong_{(\g,K_{\C})}X^h$, where $X^h$ is its rational Hermitian dual.
Theorem 2.3 compares both signature indices on the image of $\beta_Z$ in the selected quotient.

\newpage
\pdfbookmark[0]{Classical families and central descent}{families}
\section*{Classical families and central descent}
In the residual data below, $I$ is the set of moving lines or planes and $e_i$ denotes
a coordinate weight. Repetition of an entry $a$ is denoted by $a^r$.

\step{$\Sp(2n,\R)$ (Propositions 4.5, 4.10)}
With $s$ discrete planes of lowest circle degree two, $j$ sign lines and $b$ trivial lines,
a moving sign line gives the change of residual highest weight
\[
 (1^{s+j},0^b,(-1)^s)\ \longmapsto\ (1^{s+j-1},0^b,(-1)^{s+1}).
\]
If only trivial lines move, let $\eta$ be the enlarged lowest weight for $U(N)$
of Proposition 4.10 and $m$ the residual holomorphic discrete-series rank.
Some $V_\tau\subset V_\eta\otimes\operatorname{Sym}^2\C^N$ has
$\tau_1\le m+2$ and $\Phi_z P_\tau\ne0$.

\step{$\Sp(p,q)$ (Propositions 5.2--5.3)}
Write $U=(0^a\mid\lambda)$, where $R$ is the number of positive entries in $\lambda$.
For the moving lines of compact weights $k_i\in\{0,1\}$ take
\[
 \tau=\begin{cases}
 (1,0^{a-1}\mid\lambda-e_R),& k_i=1\ \text{for some }i\in I,\\
 (1,0^{a-1}\mid\lambda+e_{R+1}),& k_i=0\ \text{for every }i\in I .
 \end{cases}
\]

\step{$\SO_0(P,Q)$, integral modules (Proposition 6.4)}
Let $b_1$ be the first-column height of the residual compact type and $O$ the odd axes.
For the paired compact basis vectors $f_i$, contraction or exterior multiplication gives
\[
 b_1(\tau)=\begin{cases}
 b_1-1,&i\in I\cap O,\quad\iota_{f_i},\\
 b_1+1,&I\cap O=\varnothing,\ i\in I,\quad f_i\wedge(-).
 \end{cases}
\]
Check the terminal bounds $2a_n\le1$ in type $B$ and $a_{n-1}+a_n\le1$ in type $D$,
where $a_i$ are the decreasing absolute spectral coordinates.

\step{$\Spin_0(P,Q)$, genuine modules (Lemmas 7.1, 7.3--7.5)}
Let $l_i$ be the plane degrees in the exceptional datum and $S_0$ its compact spin type.
Place a moving index $j$ of least moving degree first among its equals. For the exchange
of degrees $L\ge K\ge2$ and the end of $\Spin_0(2,2b+1)$ with $2\le k\le2b+1$,
\[
 \begin{gathered}
 \lambda_i=l_i-\tfrac12,\qquad U=V_\lambda\boxtimes S_0,\qquad
 V_\tau=V_{\lambda+e_j}\boxtimes S_0 ,\\
 \kappa_{\rm exchange}(L,K)=(L-K+2)/2,\qquad
 \kappa_{\rm end}(k)=k/2 .
 \end{gathered}
\]
At equal exponents the reordering preserves the selected orientation (Lemma 7.5).

\step{$\SO^*(2n)$ and its spin cover (Lemma 8.1)}
On the residual $\SO^*(2d)$ let $U_t=\det^t$, $t=0,\pm\tfrac12$,
$\pfr^+=\bigwedge^2\C^d$, and $\pfr^-=(\pfr^+)^*$. In the constituent $J_t(x)$
of minimal induction containing $U_t$, normalize the form to be positive on $U_t$. Then
\[
 \Lambda(J_t(x))\notin\FPP,\quad \epsilon t\le0
 \quad\Longrightarrow\quad n_-\bigl(J_t(x)[U_t\otimes\pfr^\epsilon]\bigr)>0 .
\]

\step{$\mathrm{SL}(N,\R)$ and $\SU^*(2n)$ (Lemma 9.1, Proposition 9.2)}
Let $J(\nu)$ be a Hermitian spherical quotient of $\GL(s,\mathbb F)$ with
$\nu_1\ge\cdots\ge\nu_s$ real, $\mathbb F=\R,\C,\HH$, and let $W_{\mathbb F}(s)$ be
the complexified traceless self-adjoint matrices. With the form positive on the spherical line,
\[
 \nu_i-\nu_{i+1}>\dim_\R\mathbb F
 \quad\Longrightarrow\quad n_-(J(\nu)[W_{\mathbb F}(s)])>0 .
\]
Proposition 9.2 transfers this sign. For even $N$ the signed Pieri rule places the
complex-factor witness in the prescribed positive-determinant summand.

\step{Central descent (Section 10)}
Apply Wong to $\SU(p,q)$ by scalar extension and Dong--Wong to the complex groups.
The compact case has a proper good-range Cartan realization. For a finite central cover
$\pi$ with kernel $D$, the first level and the central character satisfy (Lemma 10.1)
\[
 (\pi^*X)_{\leq\pfr}=\pi^*(X_{\leq\pfr}),\qquad
 \chi_D(R^S_{\qfr}Z)=\chi_D(Z).
\]
Here $\chi_D$ denotes the central character and $R^S_{\qfr}Z\ne0$. For a product form
$c\bigotimes_j h_j$, tensoring the two witnesses on factor $i$ with fixed nonisotropic
lowest-type vectors $w_j$ multiplies their squares by the same nonzero scalar
$c\prod_{j\ne i}h_j(w_j,w_j)$ (Corollary 10.2).
\end{document}
"""


def render():
    paper = (ROOT / "paper/FPP_Classical_Revised.tex").read_text(encoding="utf-8")
    title = re.search(r"^\\title(?:\[[^]\n]*\])?\{(.+)\}\s*$", paper, re.M)
    if not title:
        raise ValueError("The paper has no title.")
    return OUTLINE_TEX.replace("MANUSCRIPT_TITLE", re.sub(r"\\\s+", " ", title[1])).replace(
        "DISPLAY_TITLE", re.sub(r"\\\s+", r"\\\\", title[1]))


def build(pdf=True):
    source = OUTLINE / (STEM + ".tex")
    source.write_text(render(), encoding="utf-8", newline="\n")
    if pdf:
        with TemporaryDirectory(prefix="fpp-outline-") as directory:
            args = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                    "-output-directory=" + directory, source.name]
            for _ in range(2):
                run = subprocess.run(args, cwd=OUTLINE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if run.returncode:
                    raise RuntimeError(run.stdout.decode("utf-8", errors="replace")[-3500:])
            log = (Path(directory) / (STEM + ".log")).read_text(encoding="utf-8", errors="replace")
            for warning in re.findall(r"^Overfull .*$", log, re.M):
                print(warning)
            shutil.copyfile(Path(directory) / (STEM + ".pdf"), source.with_suffix(".pdf"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true")
    build(pdf=not parser.parse_args().tex_only)
