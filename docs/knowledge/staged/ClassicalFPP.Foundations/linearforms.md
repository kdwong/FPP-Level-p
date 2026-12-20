---
id: classical_fpp.linearforms
title: Passage from maximal linear forms to all connected linear forms
kind: proposition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.classical
- classical_fpp.covering
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 30, proof of Theorem 1.1 for compact groups and connected linear forms
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Use this group-level classification only to select the algebraic Harish–Chandra pair and its compact lattice.
---

# Passage from maximal linear forms to all connected linear forms

**Statement.** Let $\mathfrak g_0$ be a simple classical real Lie algebra, and let $G_{\max}$ be its maximal connected linear form. For every connected linear group $G$ with Lie algebra $\mathfrak g_0$ there is an exact sequence
$$
1\longrightarrow D\longrightarrow G_{\max}\xrightarrow{\ \pi\ }G\longrightarrow1,
\qquad D\subseteq Z(G_{\max}),\quad |D|<\infty .
$$

**Proof plan.**

1. Lift a faithful finite-dimensional representation to the simply connected real cover. Its complexified differential integrates on the simply connected complex group; uniqueness on the real cover forces its kernel to contain the kernel defining the maximal linear real form. Use finiteness of the center of a linear semisimple group. In the orthogonal families use the indicated maximal linear spin forms.

**Verification required.** Use this group-level classification only to select the algebraic Harish–Chandra pair and its compact lattice.

**Direct dependencies.** [[node:classical_fpp.classical|Classical pairs, compact contents and inducing parameters]], [[node:classical_fpp.covering|Descent of modules under a finite central covering]].

Proposed declaration · `ClassicalFPP.classical_finiteCentralQuotient`. The Lean proof is outstanding.
