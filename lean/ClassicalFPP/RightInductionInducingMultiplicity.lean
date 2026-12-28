import ClassicalFPP.RightBottomLayerMultiplicity
import ClassicalFPP.BottomLayerInducingMultiplicity

noncomputable section

open CategoryTheory TauCeti TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "ResK" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

set_option maxHeartbeats 2500000 in
/-- The multiplicity space of the shifted compact highest weight in
normalized right cohomological induction is linearly equivalent to the
multiplicity space of the inducing compact type. -/
theorem exists_rightCohomologicalInduction_inducingMultiplicityEquiv_of_grading
    (D₀ : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (Z : Representations.{u} Q.leviPair)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hscalar : ∀ x, (Q.normalizedLevi Z).action Q.gradingInLevi x =
      (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi) • x)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0) :
    letI := τ.action
    letI := Z.coaction
    Nonempty ((T ⟶ (ResK).obj (Q.rightCohomologicalInduction Q.degree Z)) ≃ₗ[ℂ]
      Hom ℂ B (Fin τ.dim → ℂ) Z.V) := by
  let _ := PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
  let N := Q.compactOppositeNilradical
  have hdim : Module.finrank ℂ (⋀[ℂ]^Q.degree N) = Module.finrank ℂ ℂ := by
    rw [exteriorPower.finrank_eq, Q.finrank_compactOppositeNilradical hC hB,
      Nat.choose_self, Module.finrank_self]
  let φ := LinearEquiv.ofFinrankEq (⋀[ℂ]^Q.degree N) ℂ hdim
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  obtain ⟨e⟩ := C.exists_compactBottomLayer_inducingMultiplicityEquiv D₀ hD hDfin S hS hSfin
    i₀ h₀ j₀ hj₀ φ Z τ ξ hτ T hT v hv hcart hpos
  obtain ⟨E, _⟩ := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso D₀ hD hDfin
    S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let b := Q.rightCohomologicalInductionBottomLayerMap hC Z hB
  have hb : IsIso (F.map b) :=
    C.rightBottomLayer_compactHom_map_isIso_of_grading D₀ hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ ε
      Z ξ hscalar T hT v hv hcart hpos
  let E₀ := F.mapIso (E.app (Q.oppositeInducedCompactSubmodule hC Z).asGK) ≪≫
    asIso (F.map b)
  exact ⟨E₀.symm.toLinearEquiv.trans e⟩

set_option maxHeartbeats 2500000 in
/-- The multiplicity space of the shifted compact highest weight in
normalized right cohomological induction is linearly equivalent to the
multiplicity space of the inducing compact type. -/
theorem exists_rightCohomologicalInduction_inducingMultiplicityEquiv
    (D₀ : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (Z : Representations.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0) :
    letI := τ.action
    letI := Z.coaction
    Nonempty ((T ⟶ (ResK).obj (Q.rightCohomologicalInduction Q.degree Z)) ≃ₗ[ℂ]
      Hom ℂ B (Fin τ.dim → ℂ) Z.V) :=
  C.exists_rightCohomologicalInduction_inducingMultiplicityEquiv_of_grading D₀ hD hDfin S hS hSfin i₀ h₀ j₀ hj₀
    Z τ ξ hτ (C.normalizedLevi_grading_of_occurring_highestWeight Z param hχ τ ξ hτ hocc)
    T hT v hv hcart hpos

end ClassicalFPP.BottomLayerCartan
