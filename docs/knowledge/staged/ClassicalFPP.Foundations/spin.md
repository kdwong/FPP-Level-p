---
id: classical_fpp.spin
title: Compact spinors and Clifford multiplication
kind: proposition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.compact
- classical_fpp.branching
- classical_fpp.spin_representations
- classical_fpp.spin_clifford_maps
- classical_fpp.spin_residual
- classical_fpp.spin_end_algebra
- classical_fpp.spin_plane_action
- classical_fpp.spin_cover_smooth
- classical_fpp.spin_compact_transition
- classical_fpp.spin_smooth_sections
- classical_fpp.spin_odd_action
- classical_fpp.spin_full_transition
- classical_fpp.spin_odd_branching
- classical_fpp.spin_residual_volume_labels
- classical_fpp.spin_residual_coordinates
- classical_fpp.spin_residual_axis_action
- classical_fpp.spin_highest_weights
- classical_fpp.spin_genuine_norms
- classical_fpp.spin_odd_highest_weights
- classical_fpp.spin_first_plane_bounds
- classical_fpp.spin_refined_norm
- classical_fpp.spin_inducing_circle
- classical_fpp.spin_extremal_spectrum
- classical_fpp.orthogonal_isotropic_stabilizer
- classical_fpp.spin_end_norm
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 20–24, Lemmas 7.1, 7.3 and 7.4, the spin end and the detecting local types
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Retain the actual inducing-fiber projections and orientations in every matrix element.
---

# Compact spinors and Clifford multiplication

**Statement.** For the compact spin cover use $c(e)c(f)+c(f)c(e)=-2\langle e,f\rangle$ on a Euclidean Clifford module. Determine the compact spin or half-spin summands and the nonzero multiplication and inclusion maps between the summands used on the orthogonal end.

**Proof plan.**

1. Complete the occurrence and norm comparisons for the genuine minimal principal series and the isotropic two-plane end, including the branching constraint on the inducing fibre. Identify the normalized principal-series differential and fixed Weyl action using the verified Clifford maps and original inducing-fibre projections.

**Verification required.** The actual compact spin and half-spin actions, equivariant Clifford maps, oriented plane derivatives, and the end-expression identity are checked. The odd Clifford extension induces the prescribed spin action. Its residual restriction is the sum of two nonzero inequivalent irreducible axis eigenspaces, with the actual surjective fibre projections and the scalar $i\varepsilon$ of $c(e_0)$ retained. The half-spin end sections and odd-spin axis sections belong to smooth compact induction with multiplicity one for each specified fibre. The exact residual normalized-volume labels and original projections are checked, including their behaviour under the grade involution and arbitrary tensor multiplicities. The Clifford end expression also retains every tensor copy of its inducing-fibre map. The ordered residual quadratic space, its actual Spin group, and its complex Clifford embedding are checked, with the original ambient coordinate operators retained. The numerical two-plane norm bound includes its endpoint equality cases. The ordered normalized-volume comparison and the surjective even Clifford action on each original axis fibre are checked, including equality with the actual residual Spin action. The signed highest weights on the original half-spin and residual axis spaces are checked. The genuine half-integral weight lattice and compact shifted-norm lower bounds are checked, with dominance derived from the original highest vector. The original odd spin highest weights, the absolute first-plane spectral bound, and the refined type B norm contribution are checked. A nonzero inducing-fibre map and its absolute circle spectrum imply the two-plane norm estimate, with both orientations retained. From an original compact occurrence, evaluation provides the nonzero fibre map and its infinitesimal identity by differentiating the prescribed group action, including on an infinite-dimensional smooth locally finite inducing fibre. The two-sided circle spectral bound follows from extremal generators under the original Levi sl2 subalgebra, and Harish–Chandra compatibility identifies the actual compact differential. An arbitrary generating family retains all residual multiplicities. The new norm theorem imposes no independent spectral-gap hypothesis. The orthogonal isotropic-plane compact stabilizer is identified in its original coordinates, with the full residual special orthogonal factor. Its inverse image under the two original compact covers contains the paired based rotation, with its prescribed second projection and period four pi. Identification with the inducing compact group, including the central quotient and smooth Lie structure, remains required. Identifying the original discrete-series fibre with the stated generators, proving occurrence and multiplicity, and comparing the normalized principal-series differential and fixed Weyl action remain outstanding.

**Direct dependencies.** [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.compactSpinBranching`. The Lean proof is outstanding.
