import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryConjugateParabolicData
import ClassicalFPP.OrdinaryOppositeTransport

noncomputable section
set_option maxHeartbeats 430000
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (D' : LieSubalgebra ℂ g)

local notation "R" => N.parabolicData
local notation "D" => N.parabolicData.parabolic

variable (p : (↥D') ≃ₗ⁅ℂ⁆ ↥N.parabolicData.parabolic)
variable (e : g ≃ₗ⁅ℂ⁆ g) (a : l ≃ₗ⁅ℂ⁆ l)
    (he : ∀ x : D', e.symm x.val = (p x).val)
    (hei : ∀ t : AlgebraicGroupLieAlgebra ℂ B,
      e (N.parabolicData.ambientPair.inclusion t) = N.parabolicData.ambientPair.inclusion t)
    (hea : (e.toLinearEquiv.toLinearMap.rTensor B).comp
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B) =
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B).comp e.toLinearEquiv.toLinearMap)
    (hai : ∀ t, a (L.inclusion t) = L.inclusion t)
    (haa : (a.toLinearEquiv.toLinearMap.rTensor B).comp L.adjoint.coact =
      L.adjoint.coact.comp a.toLinearEquiv.toLinearMap)

local notation "N'" => (N.conjugateParabolicWithLevi D' p e a he hei hea hai haa)

/-- Conjugacy of the induced objects needs only the commutation
of the conjugating point with the compact restriction. -/
theorem nonempty_conjugateSplitIso {H : Type u} [AddCommGroup H] [Module ℂ H]
    (S : SplitData N H) (t : H ≃ₗ[ℂ] H) (ν : Module.Dual ℂ H)
    (Z : Representations.{u} L) (U : Z.V ≃ₗ[ℂ] Z.V)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk : Commute (WithConv.toConv ((Algebra.ofId ℂ B).comp k.ofConv))
      (WithConv.toConv (R).compact.coordinate.toAlgHom))
    (hkx : ∀ x : D', atPoint k.ofConv P.adjoint x.val = (p x).val)
    (hU : Z.coact.comp U.toLinearMap = (U.toLinearMap.rTensor B).comp Z.coact)
    (hLie : ∀ y v, U (Z.action y v) = Z.action (a y) (U v)) :
    let S' := N.conjugateSplitData D' p e a he hei hea hai haa S t
    let χ := S.character ν
    let χ' := S'.character (ν.comp t.symm.toLinearMap)
    let X := (N.parameterFunctor χ hP).obj Z
    Nonempty (X ≅ ((N').parameterFunctor χ' hP).obj Z) := by
  obtain ⟨E,_⟩ := N.exists_conjugateSplitIso D' p e a he hei hea hai haa S t ν Z U hP k
    (fun X ↦ restrictedPoint_colinear (R).compact.coordinate k hk X.coaction)
    hkx hU hLie
  exact ⟨E⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
