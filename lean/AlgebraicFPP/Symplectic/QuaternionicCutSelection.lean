import SharedGK.Modules.Basic
import AlgebraicFPP.SelectedGradingData
import AlgebraicFPP.Symplectic.NestedAtGrading
import AlgebraicFPP.Symplectic.QuaternionicGradingRoots
import AlgebraicFPP.Symplectic.QuaternionicLevis
import ClassicalFPP.SectionFiveQuaternionicBottomInput
import ClassicalFPP.SectionFiveResidualShift

/-! The selected representation on the Levi of a lower set of contents. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 140000
set_option diagnostics true
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  (i₀ : Fin p ⊕ Fin q)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LowerAxes
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "R" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "C" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "I" => quaternionicContentBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
local notation "ω" => originalQuaternionicRowWeight p q α β
local notation "λ₀" => originalQuaternionicContentWeight p q α β

/-- The coordinates of the compact grading are the entries of the
full diagonal grading in the original order. -/
theorem compact_coordinates (T : originalQuaternionicCompactCartan p q)
    (u : Fin p ⊕ Fin q → ℝ)
    (hT : originalQuaternionicCartanEquiv p q T = quaternionicFullCartanParameter ε hε u) :
    let a := originalQuaternionicCompactCartanCoordinates p q T
    ∀ i, Sum.elim a.1 a.2 i = (u i : ℂ) := by
  have hpar := quaternionicFullCartanEquiv_parameter ε hε u
  have h₁ := congrArg (quaternionicFullCartanEquiv ε hε).toLinearEquiv hT
  have h₂ := congrArg (minusculeCartanEquiv («I» := Fin p ⊕ Fin q)) (h₁.trans hpar)
  have h₃ := (originalQuaternionicCartanEquiv_coordinates p q T).symm.trans h₂
  exact fun i ↦ congrFun (h₃.trans (symplecticDiagonalParameter_coordinates u)) i

variable {r t : ℕ} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {S : Set ℝ}

include hX hlow hμ in
/-- A proper cut produces a parabolic on the original Cartan. Its
inducing module is selected in the middle degree of induction from
the given content Levi, and the compact grading vanishes precisely
on the retained axes. -/
theorem cut_selection
    (Z : ABPTV.CorrespondingLeviDatum (C) X (I).weight (I).lambdaA)
    (hS : IsLowerSet S) (hsel : ∀ i, (c) i ∈ S ↔ i ∈ Set.range e)
    (hn : ¬Function.Surjective e) :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (U : ProperThetaStableParabolic (P[p,q]) B) (inst : U.ambientPair.Presentation),
      letI := inst
      ∃ (T : BottomLayerCartan (D[p,q]) U) (J : ABPTV.BottomLayerInput T X)
        (N : NestedNormalizedParabolicData (R) U),
        J.lowestType = (I).lowestType ∧ J.weight = (I).weight ∧ J.lambdaA = (I).lambdaA ∧
        originalQuaternionicCartanEquiv p q T.compactGrading =
          quaternionicFullCartanParameter ε hε (cut α β S) ∧
        (∀ i, let a := originalQuaternionicCompactCartanCoordinates p q T.compactGrading
          Sum.elim a.1 a.2 i = 0 ↔ i ∈ Set.range e) ∧
        RelativePacketSubquotient N T ((I).lambdaA - U.rhoU.comp T.includeCompact)
          Z.inducing (J.selectedLevi h23).inducing := by
  let u := cut α β S
  let H := quaternionicFullCartanParameter ε hε u
  let E (x : originalQuaternionicCompactCartan p q) := originalQuaternionicCartanEquiv p q x = H
  let F (x : originalQuaternionicCompactCartan p q) :=
    ∀ i, let a := originalQuaternionicCompactCartanCoordinates p q x
      Sum.elim a.1 a.2 i = 0 ↔ i ∈ Set.range e
  have hF (x : originalQuaternionicCompactCartan p q) (hx : E x) : F x := by
    intro i
    have hi := compact_coordinates x u hx i
    dsimp only
    rw [hi,← hsel]
    by_cases h : (c) i ∈ S <;> simp [u,cut,h,(quaternionicContentCoordinates_pos hα hβ i).ne']
  exact (C).selected_grading_data (I) Z h23 H
    (quaternionicDiagonalGrading_imaginary_compact ε hε u)
    (quaternionicFullCartan_root_grading_real ε hε u)
    (cut_nonnegative α β hα hβ hS) (cut_proper α β hα hβ hsel hn)
    E F (fun _ h ↦ h) hF

end LowerAxes
end ClassicalFPP.SectionFive
