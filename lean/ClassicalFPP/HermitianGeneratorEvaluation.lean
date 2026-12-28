import ClassicalFPP.HermitianInductionCompactEvaluation

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.PairHecke ClassicalFPP.Representations
open ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

/-- For each fixed functional, evaluation of the transpose is given by the
corresponding inducing generators on all sufficiently large finite sets. -/
def EvaluatesOnGenerators {ι V Y A X : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup A] [Module ℂ A]
    (g : Y →ₗ[ℂ] A) (e : A →ₗ[ℂ] FullHermitianDual X)
    (b : Y →ₗ[ℂ] FullHermitianDual V) (gen : Finset ι → X → V) : Prop :=
  ∀ y, ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t → ∀ x, e (g y) x = b y (gen t x)

/-- The two evaluations agree if restriction takes each inducing generator to
the generator with the same indices and the two dual maps respect evaluation. -/
theorem equal_values_of_inducing_generators
    {ι V V' Y U Y' A A' X : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y'] [Module ℂ Y'] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup A'] [Module ℂ A']
    (g : Y →ₗ[ℂ] A) (g' : Y' →ₗ[ℂ] A')
    (a : A →ₗ[ℂ] FullHermitianDual X) (a' : A' →ₗ[ℂ] FullHermitianDual X)
    (b : Y →ₗ[ℂ] FullHermitianDual V) (d : U →ₗ[ℂ] FullHermitianDual V)
    (b' : Y' →ₗ[ℂ] FullHermitianDual V')
    (v : Finset ι → X → V) (v' : Finset ι → X → V')
    (e : V' →ₗ[ℂ] V) (p : Y →ₗ[ℂ] U) (q : U →ₗ[ℂ] Y') (F : Y →ₗ[ℂ] Y')
    (hF : F = q.comp p) (hp : ∀ y u, d (p y) u = b y u)
    (hq : ∀ z u, b' (q z) u = d z (e u)) (he : ∀ t x, e (v' t x) = v t x)
    (hg : EvaluatesOnGenerators g a b v) (hg' : EvaluatesOnGenerators g' a' b' v')
    (y : Y) (x : X) : a (g y) x = a' (g' (F y)) x := by
  obtain ⟨s, hs⟩ := hg y
  obtain ⟨s', hs'⟩ := hg' (F y)
  let t := s ∪ s'
  have h : b' (F y) (v' t x) = b y (v t x) := by
    rw [hF, LinearMap.comp_apply, hq, hp, he]
  exact (hs t Finset.subset_union_left x).trans
    ((hs' t Finset.subset_union_right x).trans h).symm

section Evaluation

universe v

variable {C B ι κ g : Type v} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (hLie : ∀ x, γP.lie x = γQ.lie x)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))

local notation "I" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HQ" => restrictedHermitianDualFunctor γQ hB hQ
local notation "b" => bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ
local notation "z" => restrictCompactZuckermanAdjunction r hP
local notation "dualR" => completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB
local notation "δ" => hermitianInductionComparison r hP hQ γP hC γQ hB hLie hCoord (b) (dualR)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary induction pairing on all sufficiently large compact cuts. -/
theorem ordinary_comparison_on_generators
    (X : Representations.{v} Q) :
    let V := (I).obj X
    let Y := (HP).obj (op V)
    let g := ((z).homEquiv Y ((HQ).obj (op X))).symm ((δ).hom.app (op X))
    EvaluatesOnGenerators (linearMap g) (restrictedHermitianEvaluation X γQ hB hQ)
      (restrictedHermitianEvaluation V γP hC hP)
      (fun t x ↦ bernsteinTmul D hD hDfin S hS hSfin r hP hQ X
        (PairHecke.compactInclusion D hD hDfin P hP (CompactHecke.localUnit D hD t)) x) := by
  intro V Y g ξ
  have h := inverseCut_eventually_id D hD (conjugateModule Y γP hC).coaction
    (ConjugateSpace.of Y.V ξ)
  exact ⟨h.choose, fun t ht x ↦ hermitianInductionComparison_compactEvaluation_of_fixedCut
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB hLie hCoord X ξ x t (h.choose_spec t ht)⟩

end Evaluation

end ClassicalFPP.ProperThetaStableParabolic
