import ClassicalFPP.SectionFourContentCompactStages
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourOriginalGradedCompact

noncomputable section

open LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem corestrict_comp_of_eq {A B C W : Type*}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ A W) (f : A →ₐc[ℂ] B) (s : B →ₐc[ℂ] C)
    (q : A →ₐc[ℂ] C) (h : s.comp f = q) :
    corestrictRationalComodule s.toCoalgHom (corestrictRationalComodule f.toCoalgHom d) =
      corestrictRationalComodule q.toCoalgHom d := by
  have hc : corestrictRationalComodule s.toCoalgHom (corestrictRationalComodule f.toCoalgHom d) =
      corestrictRationalComodule (s.comp f).toCoalgHom d := by
    apply TauCeti.Comodule.ext
    letI := d
    exact (corestrictCoact_comp f.toCoalgHom s.toCoalgHom).symm
  exact hc.trans (congrArg (fun q : A →ₐc[ℂ] C ↦ corestrictRationalComodule q.toCoalgHom d) h)

variable (n : ℕ) (c d : Fin n → ℝ) (hcd : ∀ i j, c i = c j → d i = d j)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

local notation "φ" => contentCompactComplexStagesRestriction n c d hcd
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => originalGradedLevi n d
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c

/-- The actual outer Levi Lie algebra with the original finer compact
Levi, obtained by the original real compact restriction. -/
def contentStagesAmbientPair : PairCoordinates B L :=
  coordinateRestrictedPair (originalGradedLeviPair n d) (φ)

def contentStagesCompactRestriction : PairCoordinates.CompactRestriction
    (originalGradedLeviPair n d) (contentStagesAmbientPair n c d hcd) :=
  coordinatePairRestriction (originalGradedLeviPair n d) (φ)

/-- The original compact tangent inclusion commutes with the outer Levi
inclusion and the actual finer compact restriction. -/
theorem contentStagesAmbient_inclusion :
    (L).incl.comp (contentStagesAmbientPair n c d hcd).inclusion =
      (originalCompactLeviAmbientPair n c).inclusion := by
  apply LieHom.ext
  intro D
  change (originalSymplecticCartanPair n).inclusion
      ((coordinateTangentMap (compactLeviComplexRestriction n d))
        (coordinateTangentMap (φ) D)) =
    (originalSymplecticCartanPair n).inclusion
      (coordinateTangentMap (compactLeviComplexRestriction n c) D)
  exact congrArg (originalSymplecticCartanPair n).inclusion
    (DFunLike.congr_fun (contentCompactStages_tangent_comp n c d hcd) D)

private theorem contentStages_fullAdjoint :
    corestrictRationalComodule (φ).toCoalgHom (originalCompactLeviAmbientPair n d).adjoint =
      (originalCompactLeviAmbientPair n c).adjoint := by
  exact corestrict_comp_of_eq (originalSymplecticCartanPair n).adjoint
    (compactLeviComplexRestriction n d) (φ) (compactLeviComplexRestriction n c)
      (contentCompactComplexStagesRestriction_comp n c d hcd)

/-- The outer Levi inclusion intertwines the actual finer compact
coactions, as an equality of coactions over the original coordinate algebra. -/
theorem contentStagesAmbient_adjoint :
    ((L).incl.toLinearMap.rTensor B).comp (contentStagesAmbientPair n c d hcd).adjoint.coact =
      (originalCompactLeviAmbientPair n c).adjoint.coact.comp (L).incl.toLinearMap := by
  letI := (originalGradedLeviPair n d).adjoint
  letI := (originalCompactLeviAmbientPair n d).adjoint
  let j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d) L g :=
    ⟨(L).incl.toLinearMap, originalGradedLeviPair_adjoint n d⟩
  letI : TauCeti.Comodule ℂ B L := (contentStagesAmbientPair n c d hcd).adjoint
  letI : TauCeti.Comodule ℂ B g := corestrictRationalComodule (φ).toCoalgHom
    (originalCompactLeviAmbientPair n d).adjoint
  have h := (corestrictHom (φ).toCoalgHom j).map_coact
  change ((L).incl.toLinearMap.rTensor B).comp (contentStagesAmbientPair n c d hcd).adjoint.coact =
    (corestrictRationalComodule (φ).toCoalgHom
      (originalCompactLeviAmbientPair n d).adjoint).coact.comp (L).incl.toLinearMap at h
  rw [contentStages_fullAdjoint n c d hcd] at h
  exact h

theorem contentStagesAmbient_preservesBracket :
    EnvelopingCoaction.PreservesBracket (contentStagesAmbientPair n c d hcd).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ (originalCompactLeviAdjoint_bracket n c)
    (L).incl Subtype.val_injective (contentStagesAmbient_adjoint n c d hcd)

end ClassicalFPP.SectionFour
