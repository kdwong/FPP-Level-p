import ClassicalFPP.SectionFiveExchangeOriginalCompact

/-! Differentiated compact maps for the original exchange inclusion. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "ε" => ClassicalFPP.SectionSix.signaturePlaneSign (Fin (2 + 0)) (Fin 2)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (2 + 0) 2

local notation "P" => originalQuaternionicSymplecticCartanPair (2 + 0) 2

private local instance : AddCommMonoid (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommMonoid
private local instance : AddCommGroup (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommGroup
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (ClassicalFPP.SectionSix.signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g :=
  isKilling_complexification (L := quaternionicSymplecticRealLie ε)

/-- Restriction of an original rational compact representation to the
specified exchange tangent, with its original differentiated action. -/
def exchangeOriginalCompactAction
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ B V) (e : Fin 2 ≃ Fin 2) :
    exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ V :=
  letI := c
  (ClassicalFPP.RationalComodule.lieAction V).comp (exchangeOriginalCompactTangent e)

/-- Every original rational compact map intertwines the specified
exchange action after differentiation through the constructed tangent. -/
theorem exchangeOriginalCompactMap_intertwines
    {U : Type*} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
    (S : Representations (P).pairCoordinates)
    (j : letI := S.coaction; TauCeti.Comodule.Hom ℂ B U S.V)
    (e : Fin 2 ≃ Fin 2) (X : exchangeLie) (u : U) :
    S.action (exchangeOriginalLieHom e X.val) (j u) =
      j (TauCeti.Comodule.coactComponent
        (tangentFunctional B (exchangeOriginalCompactTangent e X)) u) := by
  letI := S.coaction
  have hd := LinearMap.congr_fun (S.differential (exchangeOriginalCompactTangent e X)) (j u)
  exact (congrArg (fun Y : g ↦ S.action Y (j u))
    (exchangeOriginalCompactTangent_inclusion e X).symm).trans
      (hd.trans (ClassicalFPP.RationalComodule.differential_natural
        (exchangeOriginalCompactTangent e X) j u))

section CompactConstituent

variable {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U]
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    (c : TauCeti.Comodule ℂ B V) (e : Fin 2 ≃ Fin 2)

/-- Restricting an original rational compact map to an actual exchange
constituent gives the required compact intertwiner. This follows from
the original compact differential, rather than an additional hypothesis
on the action of the induced representation. -/
theorem exchangeOriginalCompactMap_comp_intertwines
    (S : Representations (P).pairCoordinates)
    (j : letI := c; letI := S.coaction; TauCeti.Comodule.Hom ℂ B V S.V)
    (i : letI : LieRingModule exchangeLie V :=
           LieRingModule.compLieHom V (exchangeOriginalCompactAction c e)
         letI : LieModule ℂ exchangeLie V :=
           LieModule.compLieHom V (exchangeOriginalCompactAction c e)
         U →ₗ⁅ℂ,exchangeLie⁆ V) (X : exchangeLie) (u : U) :
    letI := c
    letI := S.coaction
    letI : LieRingModule exchangeLie V :=
      LieRingModule.compLieHom V (exchangeOriginalCompactAction c e)
    letI : LieModule ℂ exchangeLie V :=
      LieModule.compLieHom V (exchangeOriginalCompactAction c e)
    S.action (exchangeOriginalLieHom e X.val) ((j.toLinearMap.comp i.toLinearMap) u) =
      (j.toLinearMap.comp i.toLinearMap) ⁅X, u⁆ := by
  letI := c
  letI := S.coaction
  letI : LieRingModule exchangeLie V :=
    LieRingModule.compLieHom V (exchangeOriginalCompactAction c e)
  letI : LieModule ℂ exchangeLie V :=
    LieModule.compLieHom V (exchangeOriginalCompactAction c e)
  change S.action (exchangeOriginalLieHom e X.val) (j (i u)) = j (i ⁅X, u⁆)
  exact (exchangeOriginalCompactMap_intertwines S j e X (i u)).trans
    (congrArg j (i.map_lie X u).symm)

end CompactConstituent

end ClassicalFPP.SectionFive
