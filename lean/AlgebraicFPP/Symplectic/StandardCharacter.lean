import AlgebraicFPP.Symplectic.StandardCenter
import AlgebraicFPP.Symplectic.DerivedCharacterSelection
import AlgebraicFPP.Symplectic.OrderedEvaluation
import AlgebraicFPP.Symplectic.OrderedCenter
import AlgebraicFPP.Symplectic.CentralDetection

/-! The infinitesimal character of every selected constituent of a
unitary standard series, including singular inducing rows. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable (r : d.LowerOrder)
local notation "M" => UnitaryMatrixLie p q
local notation "I" => Fin (p + q)
local notation "Zₘ" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (M))
local notation "Λ" => fun i ↦ (d.splitCoordinate (r.slot i) : ℂ)
local notation "χ" => matrixShiftedCartanCharacter (p + q) (lowerCartanProjection (p + q)) (Λ)


open Representations

theorem selected_character {X : Representations.{0} P} (h : Q.Selects X) :
    C.HasMatrixInfinitesimalCharacter X (fun i ↦ d.splitCoordinate (r.slot i)) := by
  obtain ⟨Z,Y,N,i,f,hZ,⟨W,V,hW,hV,hY⟩,hi,hf,hin,hon⟩ := h
  obtain ⟨E⟩ := Q.evaluation_exists Z hZ W hW V hV
  let S : Q.ambientPair.Presentation := Q.ambientPairPresentation
  let ψ := (χ).comp (envelopingCenterMapOfLieEquiv (Q.orderedLie r))
  have hψ : HasInfinitesimalCharacter V.action ψ :=
    character_of_detecting_coefficient S.preservesBracket
      (fun z ↦ envelopingCentral_fixed_compactRestriction Q.compactRestriction
        R.preservesBracket S.preservesBracket z (C.center_fixed z))
      V E.map E.detects (Q.orderedLie r) (χ) (Q.evaluation_center r E)
  have hX : HasInfinitesimalCharacter X.action ψ :=
    character_on_derived_selection Q.compactRestriction R.preservesBracket
      S.preservesBracket C.center_fixed hY i f hi hf hin hon ψ hψ
  exact unitaryMatrixInfinitesimalCharacter_of_projection C X _
    (Q.ordered_center r (χ) X hX)

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
