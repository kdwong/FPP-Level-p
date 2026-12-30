import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.RationalConnectedIntertwiners
import SharedGK.CharacterTwists.Characters

/-! Character twists in different coordinates on a connected algebraic pair. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open RationalComodule

universe u

variable {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates B g) (Q : GKCoordinates C h)
  (φ : B →ₐc[ℂ] C) (j : h →ₗ⁅ℂ⁆ g)

variable
  (hinc : ∀ D : AlgebraicGroupLieAlgebra ℂ C,
    j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
  (hadj : ∀ (k : C →ₐ[ℂ] ℂ) (z : h),
    j (atPoint k Q.adjoint z) = atPoint (k.comp φ.toAlgHom) P.adjoint (j z))
  (hC : AlgebraicPointsSeparate C)

variable [R : P.Presentation] [S : Q.Presentation]

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ C)]
local notation "T" => pairCoordinateTransport P Q φ j hinc hadj hC

include hC in
private def connectedLinearIso (hconn : ∀ c : C, c * c = c → c = 0 ∨ c = 1)
    (M N : Representations.{u} Q) (e : M.V ≃ₗ[ℂ] N.V)
    (ha : ∀ (x : h) (v : M.V), e (M.action x v) = N.action x (e v)) : M ≅ N := by
  apply Representations.isoOfLinearEquiv e
  refine ⟨ha,?_⟩
  letI := M.coaction
  letI := N.coaction
  change N.coact.comp e.toLinearMap = (e.toLinearMap.rTensor C).comp M.coact
  symm
  apply colinear_of_lieIntertwining_of_connected hC hconn e.toLinearMap
  intro D v
  exact (congrArg e.toLinearMap (LinearMap.congr_fun (M.differential D) v).symm).trans
    ((ha _ _).trans (LinearMap.congr_fun (N.differential D) (e v)))

def characterInCoordinates (hconn : ∀ c : C, c * c = c → c = 0 ∨ c = 1)
    (χ : PairCharacter P) (η : PairCharacter Q)
    (he : ∀ x, χ.differential (j x) = η.differential x) (Z : Representations.{u} P) :
    (T) (pairCharacterTwist χ Z) ≅ pairCharacterTwist η ((T) Z) := by
  let M := (T) (pairCharacterTwist χ Z)
  let N := pairCharacterTwist η ((T) Z)
  let e : M.V ≃ₗ[ℂ] N.V := LinearEquiv.refl ℂ Z.V
  refine connectedLinearIso Q hC hconn M N e ?_
  intro x v
  let y : Z.V := v
  have hl := pairCharacterTwist_action χ Z (j x) y
  have hr := pairCharacterTwist_action η ((T) Z) x y
  exact hl.trans ((congrArg (fun z : ℂ ↦ Z.action (j x) y + z • y) (he x)).trans hr.symm)

end ClassicalFPP.SectionFour
