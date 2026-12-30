import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.NormalizedPositiveSelection
import AlgebraicFPP.Symplectic.QuaternionicChamberOrder
import AlgebraicFPP.Symplectic.QuaternionicInnerZero
import ClassicalFPP.SectionFiveQuaternionicPositiveSummands
import ClassicalFPP.SectionFiveQuaternionicPositiveStages

/-! The constituent of (12) is independent of the choice of chamber,
before choosing any deformation. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct CategoryTheory.MonObj BigOperators Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1900000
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

private local instance chamberFibreAddGroup {s : ℕ} (lam : Fin s → ℕ) :
    AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable (n m : ℕ)
local notation "r₀" => n + 1
local notation "P₀" => originalQuaternionicSymplecticCartanPair ((r₀) + m) (r₀)
local notation "D₀" => originalQuaternionicCompactWeightData ((r₀) + m) (r₀)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberStandardFamily quaternionicChamberStandardModule
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryStandardModule
  CartanPair.parameterMemberEval

theorem common_chamber_constituent (hKS : QuaternionicStandardIntertwinersStatement.{0})
    (k : Weight (r₀)) (x : Fin (r₀) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra ((r₀) + m) (r₀)))
    (hl : ∀ a, (D₀).IsLowest (quaternionicChamberStandardModule (r₀) m k x a).coaction δ) :
    ∃ J : Representations.{0} (P₀).pairCoordinates, J.IsIrreducible ∧ δ.Occurs J.coaction ∧
      ∀ a, J.IsSubquotient (quaternionicChamberStandardModule (r₀) m k x a) := by
  let y : Unit → Fin (r₀) → ℝ := fun _ ↦ x
  let R := quaternionicChamberStandardFamily (r₀) m k y ()
  obtain ⟨a,ha,hc⟩ := exists_nonnegative_chamber x hx
  let b := quaternionicOppositeChamber (r₀) a
  have horder := chamber_root_order x hx a ha hc.2
  refine (hKS (r₀) m k y).elim fun F hF ↦ ?_
  have hf := hF.1
  have hp := hF.2.2.1
  have h₁ (i) : F.regular () a i :=
    hf () a i (fun j l hj _ ↦ horder j l hj)
  have h₂ (i) : F.regular () i b := by
    apply hf
    intro j l _ hj
    unfold b at hj
    rw [opposite_diagonal,opposite_diagonal] at hj
    exact horder j l (neg_lt_neg_iff.mp hj)
  let L := F.operator () a b (h₁ b)
  have hfactor (i) : ∃ (f : R a ⟶ R i) (g : R i ⟶ R b), L = f ≫ g :=
    ⟨F.operator () a i (h₁ i),F.operator () i b (h₂ i),F.cocycle () a i b (h₁ i) (h₂ i) (h₁ b)⟩
  refine (quaternionicChamber_positive_summands (r₀) m k y () a F hp hc (h₁ b)
    (quaternionicChamber_positive_induction_in_stages n m k y () a hc)).elim fun stage hs ↦ ?_
  refine hs.elim fun χ hχ ↦ ?_
  refine hχ.2.elim fun e he ↦ ?_
  let c := quaternionicChamberExponents a x
  let d := quaternionicChamberDegrees a k

  let coarseCoordinates := quaternionicResidualOrdinaryCompactCoordinates (r₀) m c
  letI : CommRing coarseCoordinates := inferInstance
  letI : Algebra ℂ coarseCoordinates := inferInstance
  letI : Module ℂ coarseCoordinates := Algebra.toModule
  letI : HopfAlgebra ℂ coarseCoordinates := inferInstance
  letI : (quaternionicResidualOrdinaryLeviPair (r₀) m c).Presentation :=
    quaternionicResidualOrdinaryLeviPresentation (r₀) m c
  let N := quaternionicResidualOrdinaryNormalizedData (r₀) m c
  let Z := quaternionicCoarseZeroInduction (r₀) m c stage d
  let ev := stage.inner.parameterEvaluation stage.coarse_bracket stage.zeroCharacter
    (quaternionicResidualOrdinaryNormalizedCoefficient (r₀) m d 0)
  have hZ : Z.LocallyFiniteSum :=
    quaternionic_coarse_zero_locally_finite (r₀) m c stage d he.2.1
  exact normalized_positive_selection (P := P₀) (D := D₀) (δ := δ)
    (Q := quaternionicResidualOrdinaryLeviPair (r₀) m c) (Z := Z) (S := R a) (T := R b) N χ R L hfactor
    (hl a) hZ e ev (quaternionicNormalizedChamberFibre (r₀) m k a)
    (quaternionicFamilyEvaluation (r₀) m k y () a) he.1
    (quaternionicChamberEvaluation_determines (r₀) m k x a) he.2.2

end ClassicalFPP.SectionFive
