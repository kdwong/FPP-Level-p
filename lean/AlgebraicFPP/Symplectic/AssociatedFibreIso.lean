import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialAssociatedOppositeTransport

/-! The inducing coefficient comparison before passing to the ordinary standard modules. -/
noncomputable section

set_option quotPrecheck false

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open Representations ClassicalFPP.SectionFour

variable {A B B' g l l' : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [CommRing B'] [HopfAlgebra ℂ B']
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l] [LieRing l'] [LieAlgebra ℂ l']
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation] {L' : GKCoordinates B' l'} [L'.Presentation]
    (N : NormalizedData P L) (N' : NormalizedData P L')
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations L)
    (χ' : PairCharacter N'.parabolicData.parabolicPair) (Z' : Representations L')

local notation "D" => N.parabolicData.parabolic
local notation "D'" => N'.parabolicData.parabolic
local notation "S" => ((N.parameterFunctor χ hP).obj Z)
local notation "S'" => ((N'.parameterFunctor χ' hP).obj Z')
local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "W'" => pairCharacterTwist χ' (N'.inflationFunctor.obj Z')
local notation "ev" => N.parameterEvaluation hP χ Z
local notation "ev'" => N'.parameterEvaluation hP χ' Z'
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "r'" => N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

theorem parameterIso_of_matched_fibres
    (hA : AlgebraicPointsSeparate A) (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk : ∀ q, k * q = q * k) (Q : B ≃ₗ[ℂ] B') (hr : Q.toLinearMap.comp r = r')
    (p : D' ≃ₗ⁅ℂ⁆ D) (hp : ∀ x, atPoint k.ofConv P.adjoint x.val = (p x).val)
    (H : Z.V ≃ₗ[ℂ] Z'.V)
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B') = 1)
    (ha : ∀ Y : D', N.halfDensity.differential (p Y) + χ.differential (p Y) =
      N'.halfDensity.differential Y + χ'.differential Y)
    (hZ : ∀ (Y : D') (v : Z.V), H (Z.action (N.parabolicData.projection (p Y)) v) =
      Z'.action (N'.parabolicData.projection Y) (H v))
    (hK : Z'.coact.comp H.toLinearMap =
      (TensorProduct.map H.toLinearMap Q.toLinearMap).comp Z.coact) :
    Nonempty (S ≅ S') := by
  have hLie (Y : D') (v : Z.V) : H ((W).action (p Y) v) = (W').action Y (H v) := by
    rw [N.parameterFibre_action χ Z, N'.parameterFibre_action χ' Z', map_add, map_smul, ha, hZ]
  have hCoact : (W').coact.comp H.toLinearMap =
      (TensorProduct.map H.toLinearMap Q.toLinearMap).comp (W).coact := by
    unfold Representations.coact
    rw [N.parameterFibre_coaction_eq χ Z hχ, N'.parameterFibre_coaction_eq χ' Z' hχ']
    exact hK
  exact (N.exists_parameterIso_of_associated_central_conjugacy N' hP χ Z χ' Z'
    hA k hk Q hr p hp H hLie hCoact).elim (fun F _ ↦ ⟨F⟩)

end ClassicalFPP.OrdinaryInduction.NormalizedData
