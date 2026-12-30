import SharedGK.Modules.Subpairs
import ClassicalFPP.SectionFourCentralOrdinaryNestedPairAdjoint
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The original and ordinary Levi algebras with the full common compact
group acting through their actual coordinate restrictions. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "P" => centralOriginalCommonAmbientPair s hs μ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "I" => centralOriginalInnerParabolic s hs hpos μ hμ hlen hform
local notation "J" => centralOriginalCartanParabolic s hs hpos μ hμ hlen hform

/-- The original content Levi with the full common compact group,
obtained by restricting its actual original compact Levi pair. -/
def centralOriginalCommonContentLeviAmbientPair : GKCoordinates A (R).l :=
  coordinateRestrictedPair (R).leviPair
    (centralOriginalCommonLeviComplexRestriction s hs μ)

/-- The ordinary Levi with the same full common compact group,
obtained by restricting its actual ordinary compact Levi pair. -/
def centralOriginalCommonOrdinaryLeviAmbientPair : GKCoordinates A (G).levi :=
  coordinateRestrictedPair
    (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonOrdinaryComplexRestriction s hs μ)

/-- The original content Levi retains its exact compact restriction. -/
def centralOriginalCommonContentLeviCompactRestriction :
    GKCoordinates.CompactRestriction (R).leviPair
      (centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform) :=
  coordinatePairRestriction (R).leviPair
    (centralOriginalCommonLeviComplexRestriction s hs μ)

/-- The ordinary Levi retains its exact compact restriction. -/
def centralOriginalCommonOrdinaryLeviCompactRestriction :
    GKCoordinates.CompactRestriction
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform)
      (centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform) :=
  coordinatePairRestriction
    (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonOrdinaryComplexRestriction s hs μ)

/-- The tangent inclusion of the restricted original content Levi
agrees with the full common compact tangent inclusion in the ambient
symplectic Lie algebra. -/
theorem centralOriginalCommonContentLeviAmbientPair_inclusion :
    (R).l.incl.comp
      (centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform).inclusion =
    (P).inclusion := by
  apply LieHom.ext
  intro D
  change (originalSymplecticCartanPair n).inclusion
      (coordinateTangentMap (compactLeviComplexRestriction n (signedContent μ))
        (coordinateTangentMap
          (centralOriginalCommonLeviComplexRestriction s hs μ) D)) =
    (originalSymplecticCartanPair n).inclusion
      (coordinateTangentMap (centralOriginalCommonComplexRestriction s hs μ) D)
  let f := compactLeviComplexRestriction n (signedContent μ)
  let q := centralOriginalCommonLeviComplexRestriction s hs μ
  have ht := DFunLike.congr_fun (coordinateTangentMap_comp f q) D
  exact congrArg (originalSymplecticCartanPair n).inclusion
    (ht.symm.trans (by rw [centralOriginalCommonLeviComplex_comp]))

/-- The tangent inclusion of the restricted ordinary Levi agrees
with the same full common compact tangent inclusion. -/
theorem centralOriginalCommonOrdinaryLeviAmbientPair_inclusion :
    (G).levi.incl.comp
      (centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform).inclusion =
    (P).inclusion := by
  apply LieHom.ext
  intro D
  change (originalSymplecticCartanPair n).inclusion
      (coordinateTangentMap (centralOriginalOrdinaryComplexRestriction s hs)
        (coordinateTangentMap
          (centralOriginalCommonOrdinaryComplexRestriction s hs μ) D)) =
    (originalSymplecticCartanPair n).inclusion
      (coordinateTangentMap (centralOriginalCommonComplexRestriction s hs μ) D)
  let f := centralOriginalOrdinaryComplexRestriction s hs
  let q := centralOriginalCommonOrdinaryComplexRestriction s hs μ
  have ht := DFunLike.congr_fun (coordinateTangentMap_comp f q) D
  exact congrArg (originalSymplecticCartanPair n).inclusion
    (ht.symm.trans (by rw [centralOriginalCommonOrdinaryComplex_comp]))

/-- The inner parabolic pair has exactly the restricted original
content Levi tangent inclusion. -/
theorem centralOriginalCommonInner_inContentLevi_inclusion :
    (I).incl.comp
      (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).inclusion =
    (centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform).inclusion := by
  apply LieHom.ext
  intro D
  apply Subtype.ext
  have hleft := DFunLike.congr_fun
    (centralOriginalCommonInnerParabolicPair_inclusion s hs hpos μ hμ hlen hform) D
  have hright := DFunLike.congr_fun
    (centralOriginalCommonContentLeviAmbientPair_inclusion s hs hpos μ hμ hlen hform) D
  exact hleft.trans hright.symm

/-- The compact-Cartan parabolic pair has exactly the restricted
ordinary Levi tangent inclusion. -/
theorem centralOriginalCommonCartan_inOrdinaryLevi_inclusion :
    (J).incl.comp
      (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).inclusion =
    (centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform).inclusion := by
  apply LieHom.ext
  intro D
  apply Subtype.ext
  have hleft := DFunLike.congr_fun
    (centralOriginalCommonCartanParabolicPair_inclusion s hs hpos μ hμ hlen hform) D
  have hright := DFunLike.congr_fun
    (centralOriginalCommonOrdinaryLeviAmbientPair_inclusion s hs hpos μ hμ hlen hform) D
  exact hleft.trans hright.symm

/-- The inner parabolic inclusion intertwines its rational action
with the common compact action on the original content Levi. -/
theorem centralOriginalCommonInner_inContentLevi_adjoint :
    ((I).incl.toLinearMap.rTensor A).comp
      (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform).adjoint.coact.comp
      (I).incl.toLinearMap := by
  exact ProperThetaStableParabolic.coact_inclusion
    (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact
    (centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform).adjoint.coact
    (P).adjoint.coact (I).incl.toLinearMap (R).l.incl.toLinearMap
    Subtype.val_injective
    (centralOriginalCommonInnerParabolicPair_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalCommonContentLeviInclusion_adjoint s hs hpos μ hμ hlen hform)

/-- The compact-Cartan parabolic inclusion intertwines its rational
action with the common compact action on the ordinary Levi. -/
theorem centralOriginalCommonCartan_inOrdinaryLevi_adjoint :
    ((J).incl.toLinearMap.rTensor A).comp
      (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform).adjoint.coact.comp
      (J).incl.toLinearMap := by
  exact ProperThetaStableParabolic.coact_inclusion
    (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact
    (centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform).adjoint.coact
    (P).adjoint.coact (J).incl.toLinearMap (G).levi.incl.toLinearMap
    Subtype.val_injective
    (centralOriginalCommonCartanParabolicPair_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalCommonOrdinaryLeviInclusion_adjoint s hs hpos μ hμ hlen hform)

/-- The rational adjoint action on the restricted original content Levi
preserves its Lie bracket. -/
theorem centralOriginalCommonContentLevi_preservesBracket :
    EnvelopingCoaction.PreservesBracket
      (centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _
    (centralOriginalCommonAdjoint_preservesBracket s hs μ)
    (R).l.incl Subtype.val_injective
    (centralOriginalCommonContentLeviInclusion_adjoint s hs hpos μ hμ hlen hform)

/-- The rational adjoint action on the restricted ordinary Levi
preserves its Lie bracket. -/
theorem centralOriginalCommonOrdinaryLevi_preservesBracket :
    EnvelopingCoaction.PreservesBracket
      (centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _
    (centralOriginalCommonAdjoint_preservesBracket s hs μ)
    (G).levi.incl Subtype.val_injective
    (centralOriginalCommonOrdinaryLeviInclusion_adjoint s hs hpos μ hμ hlen hform)

/-- The differentiated rational action on the original content Levi
is its adjoint action by the full common compact tangent inclusion. -/
theorem centralOriginalCommonContentLevi_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ A) (x : (R).l) :
    LinearMap.tensorComponent (tangentFunctional A D)
      ((centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform).adjoint.coact x) =
      ⁅(centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform).inclusion D, x⁆ :=
  adjointDifferential_of_injective (P)
    (centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform)
    (R).l.incl Subtype.val_injective
    (centralOriginalCommonContentLeviAmbientPair_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonContentLeviInclusion_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalCommonAmbient_adjoint_differential s hs μ) D x

/-- The differentiated rational action on the ordinary Levi is its
adjoint action by the same full common compact tangent inclusion. -/
theorem centralOriginalCommonOrdinaryLevi_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ A) (x : (G).levi) :
    LinearMap.tensorComponent (tangentFunctional A D)
      ((centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform).adjoint.coact x) =
      ⁅(centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform).inclusion D, x⁆ :=
  adjointDifferential_of_injective (P)
    (centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform)
    (G).levi.incl Subtype.val_injective
    (centralOriginalCommonOrdinaryLeviAmbientPair_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonOrdinaryLeviInclusion_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalCommonAmbient_adjoint_differential s hs μ) D x

instance (priority := 100) centralCommonContentLeviPresentation :
    (centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform).Presentation :=
  (centralCommonAmbientPresentation s hs μ).subalgebra
    (centralOriginalCommonContentLeviAmbientPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonContentLeviAmbientPair_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonContentLeviInclusion_adjoint s hs hpos μ hμ hlen hform)

instance (priority := 100) centralCommonInnerParabolicPresentation :
    (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).Presentation :=
  (centralCommonContentLeviPresentation s hs hpos μ hμ hlen hform).subalgebra
    (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInner_inContentLevi_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInner_inContentLevi_adjoint s hs hpos μ hμ hlen hform)

instance (priority := 100) centralCommonOrdinaryLeviPresentation :
    (centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform).Presentation :=
  (centralCommonAmbientPresentation s hs μ).subalgebra
    (centralOriginalCommonOrdinaryLeviAmbientPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonOrdinaryLeviAmbientPair_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonOrdinaryLeviInclusion_adjoint s hs hpos μ hμ hlen hform)

instance (priority := 100) centralCommonCartanParabolicPresentation :
    (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).Presentation :=
  (centralCommonOrdinaryLeviPresentation s hs hpos μ hμ hlen hform).subalgebra
    (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartan_inOrdinaryLevi_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartan_inOrdinaryLevi_adjoint s hs hpos μ hμ hlen hform)

end ClassicalFPP.SectionFour
