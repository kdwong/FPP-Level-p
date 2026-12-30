import ClassicalFPP.ProductCompactCartan
import SharedGK.Modules.Basic
import AlgebraicFPP.TransportPresentedAssertion
import AlgebraicFPP.TransportWeaklyGood
import AlgebraicFPP.TransportCompactNorm
import AlgebraicFPP.ReductiveLevis

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace CartanPair
variable {g h : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  (e : g ≃ₗ⁅ℝ⁆ h)

local notation "E" => complexificationLieEquiv e

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (Q : CartanPair A h)
open TauCeti.Comodule

open ABPTV SectionTen RationalComodule
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

local notation "P₁" => inRealCoordinates e Q

/-- Change of real Lie algebra coordinates in the first-level assertion.
Both the weight norm and the positive system are transported. -/
theorem firstLevel_of_real_coordinates (K : CompactRealization A)
    (hr : Q.AdjointDefinedOverReal) (D : CompactWeightData Q)
    (J : PositiveCartan (ℂ ⊗[ℝ] h)) (hD : D.HasKillingNorm)
    (h : FirstLevelAssertion K.linearlyReductive D J) :
    ∃ W : CompactWeightData P₁, W.HasKillingNorm ∧
      FirstLevelAssertion K.linearlyReductive W (J.imageBy (E).symm) := by
  letI r := ambientPresentation Q K.linearlyReductive
  letI s := ambientPresentation P₁ K.linearlyReductive
  let i := (inRealCoordinates_identifies e Q).reverse
  let f := i.compactLie
  let H := D.h.map f.toLieHom
  have he : H = D.h.comap f.symm.toLieHom := by
    ext x
    change (∃ y ∈ D.h, f y = x) ↔ f.symm x ∈ D.h
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [f.symm_apply_apply]
    · exact fun hx ↦ ⟨_,hx,f.apply_symm_apply x⟩
  letI : H.IsCartanSubalgebra := he.symm ▸ cartan_comap_isCartan f.symm D.h
  let t : CartanTransport D.h H := ⟨f,f.ofSubalgebras _ _ rfl,fun _ ↦ rfl⟩
  let a := (J.imageTransport (E).symm).symm
  refine ⟨D.transported t s.separates,
    D.hasKillingNorm_transported t s.separates hD e (fun T ↦ (E).apply_symm_apply T.val.val),?_⟩
  apply firstLevelAssertion_of_presented
  refine D.presented_transported t s.separates _ J a (J.image_positive (E).symm).symm i
    rfl ?_ ?_ (presented_of_firstLevelAssertion K.linearlyReductive D J h)
  · intro y
    refine ⟨e.symm y,?_⟩
    apply (show Function.Injective (E) from (E).injective)
    change E ((E).symm (1 ⊗ₜ[ℝ] y)) = 1 ⊗ₜ[ℝ] e (e.symm y)
    rw [LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]
  · exact inRealCoordinates_weaklyGood e Q
      (K.reductiveLevis (inRealCoordinates_real e Q hr))

end CartanPair
end ClassicalFPP
