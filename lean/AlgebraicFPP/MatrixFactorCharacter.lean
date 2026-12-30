import AlgebraicFPP.MatrixFactorPositive
import ClassicalFPP.SectionFourParabolicMatrixCharacter
import ClassicalFPP.SectionFourParabolicMatrixRho
import ClassicalFPP.MatrixLowerCartanProjection
import AlgebraicFPP.Symplectic.MatrixProjectionChoice

/-! The full character on an ordered general linear factor. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 840000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} (Q : ProperThetaStableParabolic P B)
  {S : Type} [LieRing S] [LieAlgebra ℂ S] (n : ℕ)
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n)
  (hr : (matrixDiagonalLie n).incl.comp r =
    ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
      (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "ι₀" => e.toLieHom.comp (LieHom.inl ℂ (M) S)
local notation "pr" => (LieHom.fst ℂ (M) S).comp e.symm.toLieHom
local notation "I₀" => productMatrixCartanInclusion Q n e r hr
local notation "H₀" => r Q.C.positiveElement
local notation "v₀" => (fun i : Fin n ↦ ((H₀).val i i).re)
include hr

open Langlands.HarishChandra
variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- Restriction of an infinitesimal character to a matrix direct factor,
in increasing order of the projected heights. The standard matrix
projection and the shift by the standard half-sum are fixed. -/
theorem matrixFactor_character_ordered (hv : StrictMono (v₀))
    (Z : Representations.{0} Q.leviPair) (η : Module.Dual ℂ Q.C.h)
    (hz : Q.HasLeviInfinitesimalCharacter Z η) :
    HasInfinitesimalCharacter (Z.action.comp (ι₀))
      (matrixShiftedCartanCharacter n (lowerCartanProjection n)
        (productMatrixParameterRow Q n e r hr η)) := by
  obtain ⟨p,hp,hχ⟩ := hz
  let q := parabolicProductFactorCartanProjection Q e (matrixDiagonalLie n) r p
  have hi := matrixFactor_lower Q n e r hr hv
  have hm := matrixFactor_positive Q n e r hr hv
  have hq : IsMatrixLowerCartanProjection n q :=
    parabolicProductFactorCartanProjection_congruence Q e (matrixDiagonalLie n)
      (matrixLowerStrictLie n) r hr hm p hp
  have hn := parabolicProductFactorCartanProjection_natural Q e (matrixDiagonalLie n)
    (matrixLowerStrictLie n) (I₀) r (productMatrixCartanInclusion_square Q n e r hr)
    hr hi hm p hp
  have he : productMatrixParameterRow Q n e r hr (η + Q.rhoL) =
      fun k ↦ productMatrixParameterRow Q n e r hr η k - matrixStandardRho n k := by
    funext k
    change η ((I₀) (matrixDiagonalUnit n k)) + Q.rhoL ((I₀) (matrixDiagonalUnit n k)) = _
    rw [productMatrix_rhoL Q n e r hr hi hm,matrixRowWeight_diagonalUnit]
    rfl
  have h := parabolicProductFirst_hasInfinitesimalCharacter Q n e Z.action _ hχ
  have h' : ((cartanEnvelopingEvaluation (η + Q.rhoL)).comp p).comp
      (parabolicProductFirstCenter Q e) =
      matrixShiftedCartanCharacter n q (productMatrixParameterRow Q n e r hr η) := by
    rw [AlgHom.comp_assoc,hn,← AlgHom.comp_assoc,productMatrixCartanEvaluation_comp,
      he]
    rfl
  rw [← matrixShiftedCartanCharacter_eq n q _ hq (lowerCartanProjection_spec n),← h']
  exact h

end SectionFour

end ClassicalFPP
