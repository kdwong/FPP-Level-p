import AlgebraicFPP.Symplectic.SiegelRelativeEntries
import AlgebraicFPP.Symplectic.SiegelCompactVector
import AlgebraicFPP.Symplectic.SiegelAngularTrace
import AlgebraicFPP.UnitaryAngularLine

/-! The required scalar compact character occurs in the actual inducing module. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxHeartbeats 2160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing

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

local notation "b₀" => originalQuaternionicCompactCartanBasis p q
local notation "b₁" => (originalQuaternionicCompactCartanBasis p q).map
  (originalQuaternionicCartanEquiv p q).toLinearEquiv
local notation "J" => quaternionicSiegelLeviLieEquiv p q α β ha hb i
local notation "S" => quaternionicSiegelMatrixCoordinates p q

variable (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (hγ : F.conjugation = quaternionicSiegelUnitaryConjugation p q α β ha hb i)
local notation "Cu" => siegelMatrixCoordinates p q α β ha hb i F hγ
variable {d : UnitaryBlockDatum p q} {B D : Type}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (U : (siegelMatrixCoordinates p q α β ha hb i F hγ).BlockInductionCoordinates d B D)
    (r : U.RelativeCoordinates (siegelNestedData α β ha hb i).relative (siegel_identifies α β ha hb i))


theorem siegel_angular_line (hd : d.IsValid)
    (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β)
      (-((p+q+1 : ℕ) : ℤ)))
    (W : Representations.{0} (R).leviPair) (hW : SiegelFineType α β ha hb i W) :
    U.HasAngularLine 0 (W.action.comp r.levi.toLieHom) := by
  obtain ⟨v,hv,he⟩ := Contents.compact_vector α β ha hb i W hW
  refine ⟨v,hv,fun x a b hx ↦ ?_⟩
  have h := siegel_relative_matrix α β ha hb i F hγ U r hd hw x
  let A := (Contents.realization α β ha hb i).matrix (r.levi x)
  have hz := he (r.levi x) (SiegelBlocks.supported_on_rows A a b (h.symm.trans hx))
  have hw' := (congrArg (d.angularTrace 0) h).trans (SiegelBlocks.angular_trace hd hw A)
  exact hz.trans (congrArg (fun z : ℂ ↦ z • v) hw'.symm)

end ClassicalFPP.SectionFive
