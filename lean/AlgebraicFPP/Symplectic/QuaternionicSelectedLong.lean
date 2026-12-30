import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ProjectedMultiplicity
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput
import ClassicalFPP.SectionFiveQuaternionicDeformationParameters

/-! The long intertwiner on a selected summand, factored at the intermediate chamber. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct CategoryTheory.MonObj BigOperators Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  TauCeti.GeneralLinear.coordinateHopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "Ray" => Set.Ici (0 : ℝ)
local notation "v₀" => (⟨0, by simp⟩ : Ray)
local notation "v₁" => (⟨1, by norm_num⟩ : Ray)

local notation "Rep[" s "," m "]" =>
  Representations.{0} (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates

section CompactRanks

variable {A g V : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ A V) {X Y : Representations.{0} P}

private def selectedCompactMultiplicity (X : Representations.{0} P) : ℕ :=
  letI := c
  letI := X.coaction
  Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A V X.V)

private def selectedMultiplicityRank (f : X ⟶ Y) : ℕ :=
  Module.finrank ℂ (QuaternionicRay.onMultiplicity c f).range

private def selectedMultiplicityInjective (f : X ⟶ Y) : Prop :=
  Function.Injective (QuaternionicRay.onMultiplicity c f)

end CompactRanks

/-- The projection onto one summand of the standard module is surjective.
The first intertwiner has constant rank on the detecting multiplicity space.
The second is injective on that space. -/
structure QuaternionicSelectedLong (s m : ℕ) (lam : Weight s)
    (F : QuaternionicDeformationParameters s m lam)
    (δ τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) where
  positive : QuaternionicOrdinaryChamber s
  middle : QuaternionicOrdinaryChamber s
  source : Ray → Rep[s,m]
  projection : ∀ t : Ray, quaternionicChamberStandardFamily s m lam F.exponentsAt t.val positive ⟶ source t
  onto : ∀ t, Function.Surjective (Representations.linearMap (projection t))
  first : ∀ t : Ray, source t ⟶ quaternionicChamberStandardFamily s m lam F.exponentsAt t.val middle
  last : ∀ t : Ray, quaternionicChamberStandardFamily s m lam F.exponentsAt t.val middle ⟶
    quaternionicChamberStandardFamily s m lam F.exponentsAt t.val
      (quaternionicOppositeChamber s positive)
  long : ∀ t : Ray, source t ⟶ quaternionicChamberStandardFamily s m lam F.exponentsAt t.val
      (quaternionicOppositeChamber s positive)
  factor : ∀ t, long t = first t ≫ last t
  lowest : ∀ t : Ray, selectedCompactMultiplicity δ.action
    (quaternionicChamberStandardFamily s m lam F.exponentsAt t.val positive) = 1
  identify : ∀ (t : Ray) (a : QuaternionicOrdinaryChamber s) (Y : Rep[s,m]),
    Y.IsIrreducible →
    Representations.IsSubquotient Y (quaternionicChamberStandardFamily s m lam F.exponentsAt t.val a) →
    δ.Occurs Y.coaction → Nonempty (Representations.intertwinerImage (long t) ≅ Y)
  rank_constant : ∀ t, selectedMultiplicityRank τ.action (first t) =
    selectedMultiplicityRank τ.action (first v₀)
  injective : ∀ t, selectedMultiplicityInjective τ.action (last t)

end ClassicalFPP.SectionFive
