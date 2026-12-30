import AlgebraicFPP.Symplectic.SiegelBlockParabolic
import AlgebraicFPP.Symplectic.SiegelCompactKernel
import AlgebraicFPP.Symplectic.NestedBlockCoordinates
import AlgebraicFPP.Symplectic.QuaternionicNestedSiegel
import ClassicalFPP.SectionFiveQuaternionicSiegelModuleComparison

/-! The fine Levi in the Siegel Levi and the Levi of the actual unitary block datum. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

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
open CategoryTheory

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal


variable {p q : ℕ} (α : Weight p) (β : Weight q)
    (ha : Antitone α) (hb : Antitone β) (i : Fin p ⊕ Fin q)

local notation "Q" => quaternionicSiegelProperParabolic p q α β ha hb i
local notation "R" => quaternionicContentProperParabolic α β ha hb i
local notation "N" => siegelNestedData α β ha hb i

theorem siegel_identifies :
    SectionTen.Identifies (Q).leviPair (originalQuaternionicSiegelPair p q)
      (quaternionicSiegelCompactHopfEquiv p q)
      (quaternionicSiegelLeviLieEquiv p q α β ha hb i) :=
  ⟨quaternionicSiegelPairComparison_inclusion p q α β ha hb i,
   quaternionicSiegelPairComparison_adjoint p q α β ha hb i⟩

theorem siegel_relative_coordinates {d : UnitaryBlockDatum p q} {t : ℤ}
    (hd : d.IsValid) (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) t)
    {F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q}
    {C : UnitaryMatrixCoordinates F} (hl : C.lie = quaternionicSiegelMatrixCoordinates p q)
    (hc : C.compact = compactUnitaryFactorCoordinates p q)
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (U : C.BlockInductionCoordinates d B D) :
    Nonempty (U.RelativeCoordinates (N).relative (siegel_identifies α β ha hb i)) := by
  refine (N).relative_coordinates U (siegel_identifies α β ha hb i) ?_ ?_ ?_
  · exact SiegelBlocks.matched_parabolic hd hw U hl
  · intro x
    have he : (R).u = quaternionicContentRadical α β :=
      (quaternionicContentRadical_eq_fullPositiveRoot α β).symm
    rw [he]
    exact SiegelBlocks.matched_radical hd hw U hl x
  · exact SiegelBlocks.compact_kernel hd hw U hc (N).relative.compact.coordinate.toAlgHom
      (fun x ↦ DFunLike.congr_fun (N).compact_eq x)

end ClassicalFPP.SectionFive
