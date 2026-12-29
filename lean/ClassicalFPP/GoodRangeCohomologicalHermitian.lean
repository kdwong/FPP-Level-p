import ClassicalFPP.ConjugateMultiplicityPreservation
import SharedGK.Modules.Basic
import ClassicalFPP.BernsteinZuckermanAmbientComparison
import ClassicalFPP.CompactFiniteMultiplicityCuts
import ClassicalFPP.NormalizedCohomologicalHermitianDual
import ClassicalFPP.NormalizedOppositeComparisonIso
import ClassicalFPP.OppositeInducedFiniteMultiplicity
import ClassicalFPP.PairInvariantHermitianDual
import ClassicalFPP.AlgebraicHermitianScalarUniqueness

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)
  (hZfin : ∀ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ B T), letI := c; letI := Z.coaction
    Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B T Z.V))
  (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP)) (hb : b.toForm.Nondegenerate)

local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair (L)
local notation "γL" => Q.leviPairConjugation hP
local notation "γI" => Q.ambientPairConjugation hP
local notation "γP" => P.pairCoordinatesConjugation hP
local notation "Zh" => restrictedHermitianDual Z (γL) hB Q.levi_preservesBracket
local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "Xh" => restrictedHermitianDual (X) (γP) hC P.preservesBracket
local notation "l" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "F" => Q.normalizedOppositeToCoinduced Z
local notation "RΓ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap

include hC hB S hS hSfin j₀ hj₀ hZfin hb in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison is an isomorphism for an admissible irreducible
Hermitian inducing module in the weakly good range. -/
theorem normalizedOppositeToCoinduced_isIso_of_finiteMultiplicity
    (hZ : Z.IsIrreducible) (lam : Module.Dual ℂ Q.C.h)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam)) (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    IsIso (F) := by
  obtain ⟨p, hp, hscalar⟩ := hχ
  obtain ⟨s, hs⟩ := Q.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hscalar
  let t := Q.determinantTrace Q.gradingInLevi
  have hsL (v : (L).V) : (L).action Q.gradingInLevi v = (s + t) • v := by
    change Q.leviDeterminantTwist Z.action Q.gradingInLevi v = _
    rw [Q.leviDeterminantTwist_apply, hs]
    exact (add_smul s t v).symm
  let χ : GroupLike ℂ B := ⟨Q.determinantCharacter, Q.determinantCharacter_groupLike⟩
  have hLfin (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (c : TauCeti.Comodule ℂ B T) :
      letI := c; letI := (L).coaction; Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B T (L).V) := by
    rw [Q.normalizedLevi_coaction Z]
    exact finite_hom_twist_of_finiteMultiplicity hB χ Z.coaction c hZfin
  have hIfin (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (c : TauCeti.Comodule ℂ B T) :
      letI := c; letI := (I).coaction; Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B T (I).V) :=
    Q.oppositeInduced_finiteMultiplicity hC hB (l)
      (CompactHecke.integralAtTrivial_left S hS j₀ hj₀) (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
      (L) (s + t) hsL hLfin c
  apply Q.normalizedOppositeToCoinduced_isIso_of_finiteSupport hP hB S hS hSfin Z hZ lam hgood
    ⟨p, hp, hscalar⟩ b hb
  intro a
  exact CompactHecke.finite_range_inverseCut_of_finiteMultiplicity S hS hSfin
    (conjugateModule (I) (γI) hB).coaction hB j₀ hj₀
    (fun _ _ _ _ c ↦ finite_hom_conjugateModule (I) hB (γI) c hIfin)
    a

include S hS hSfin j₀ hj₀ hZfin hb in
set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nondegenerate invariant form identifies the admissible inducing module
with its rational Hermitian dual. -/
def leviHermitianIso : Z ≅ Zh := by
  exact Representations.InvariantHermitianForm.dualIso_of_finiteMultiplicity
    Z (γL) hB Q.levi_preservesBracket S hS hSfin j₀ hj₀ b hb hZfin

include hB S hS hSfin j₀ hj₀ hZfin hb in
/-- Every nonzero invariant Hermitian form on the irreducible inducing
module has one real normalization relative to the prescribed form. -/
theorem leviInvariantHermitianForm_scalar (hZ : Z.IsIrreducible)
    (c : Z.InvariantHermitianForm (γL)) (hc : c.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ c.toForm = (r : ℂ) • b.toForm :=
  Representations.InvariantHermitianForm.scalar_of_finiteMultiplicity
    Z (γL) hB Q.levi_preservesBracket S hS hSfin j₀ hj₀ hZ hZfin b c hb hc

include hB S hS hSfin j₀ hj₀ hb in
/-- The Harish–Chandra finite-multiplicity condition suffices for global
uniqueness of invariant Hermitian forms on the inducing Levi module. -/
theorem leviInvariantHermitianForm_scalar_of_isHarishChandra
    (hHC : Z.IsHarishChandra) (hZ : Z.IsIrreducible)
    (c : Z.InvariantHermitianForm (γL)) (hc : c.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ c.toForm = (r : ℂ) • b.toForm :=
  Q.leviInvariantHermitianForm_scalar hP hB S hS hSfin j₀ hj₀ Z
    (Z.finite_compactHom hHC) b hb hZ c hc

include hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ hZfin hb in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Middle-degree normalized cohomological induction of an admissible
irreducible Hermitian inducing module in the weakly good range is self-dual
for algebraic Hermitian duality. -/
theorem exists_rightCohomologicalInductionHermitianSelfDual
    (hZ : Z.IsIrreducible) (lam : Module.Dual ℂ Q.C.h)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam)) (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Nonempty ((X) ≅ (Xh)) := by
  let _ : IsIso (F) := Q.normalizedOppositeToCoinduced_isIso_of_finiteMultiplicity hP hC hB
    S hS hSfin j₀ hj₀ Z hZfin b hb hZ lam hgood hχ
  let _ : IsIso (((RΓ) Q.degree).map (F)) := inferInstance
  obtain ⟨ε⟩ := Q.compactLeviDeterminantLine_nonempty_scalarEquiv hC
  obtain ⟨e, _⟩ := Q.exists_bernsteinZuckermanMiddle_ambientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨E⟩ := Q.exists_rightCohomologicalInductionHermitianDualIso_of_comparison hP D hD hDfin
    S hS hSfin hC hB i₀ h₀ j₀ hj₀ Q.degree e Z
  exact ⟨(Q.rightCohomologicalInductionFunctor Q.degree).mapIso
    (Q.leviHermitianIso hP hB S hS hSfin j₀ hj₀ Z hZfin b hb) ≪≫ E.symm⟩

include hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ hb in
set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The usual Harish--Chandra admissibility condition suffices for the
Hermitian self-duality of the normalized derived module. -/
theorem exists_rightCohomologicalInductionHermitianSelfDual_of_isHarishChandra
    (hHC : Z.IsHarishChandra) (hZ : Z.IsIrreducible) (lam : Module.Dual ℂ Q.C.h)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam)) (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Nonempty ((X) ≅ (Xh)) :=
  Q.exists_rightCohomologicalInductionHermitianSelfDual hP hC hB D hD hDfin S hS hSfin
    i₀ h₀ j₀ hj₀ Z
    (Z.finite_compactHom hHC)
    b hb hZ lam hgood hχ

include hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ hb in
set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the middle-degree induced module is irreducible, Hermitian
self-duality supplies a nondegenerate invariant Hermitian form. -/
theorem exists_rightCohomologicalInductionHermitianForm_of_isIrreducible
    (hHC : Z.IsHarishChandra) (hZ : Z.IsIrreducible) (lam : Module.Dual ℂ Q.C.h)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam)) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (hX : (X).IsIrreducible) : ∃ H : (X).InvariantHermitianForm (γP), H.toForm.Nondegenerate := by
  obtain ⟨E⟩ := Q.exists_rightCohomologicalInductionHermitianSelfDual_of_isHarishChandra
    hP hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Z b hb hHC hZ lam hgood hχ
  exact (X).exists_invariantHermitianForm_of_dualIso (γP) hC P.preservesBracket hX E

end ClassicalFPP.ProperThetaStableParabolic
