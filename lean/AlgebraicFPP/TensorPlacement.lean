import AlgebraicFPP.Product
import ClassicalFPP.SectionTenProductSquare
import ClassicalFPP.SectionTenCoinducedTransport

/-! Tensor decompositions as isomorphisms in the category of algebraic pairs. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule SectionTen SectionTen.ProductSystem
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [IsKilling ℂ (ℂ ⊗[ℝ] (g × h))]
  {P : CartanPair A g} [ρ₁ : P.pairCoordinates.Presentation] {Q : CartanPair B h} [ρ₂ : Q.pairCoordinates.Presentation]
  [ρ : (productCartanPair P Q).pairCoordinates.Presentation]
  {X : HC.{0} ρ.pair} {Y : HC.{0} ρ₁.pair} {Z : HC.{0} ρ₂.pair}
  (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))

local notation "E" => productComplexificationLieEquiv g h
local notation "J" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "T" => productPairTensor P.pairCoordinates Q.pairCoordinates hJ (inCoordinates (P := P.pairCoordinates) ρ₁ Y) (inCoordinates (P := Q.pairCoordinates) ρ₂ Z)
local notation "b" => CompactFactors.original P Q


/-- The bimodule intertwining identities identify the given module
with the pullback of the canonical tensor product. -/
theorem TensorDecomposition.iso (d : TensorDecomposition X Y Z) :
    Nonempty ((inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X) ≅ (b).identify.pull hJ (T)) := by
  letI := productRationalTensor (inCoordinates (P := P.pairCoordinates) ρ₁ Y).coaction (inCoordinates (P := Q.pairCoordinates) ρ₂ Z).coaction
  letI := (inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction
  obtain ⟨f,hf,hj⟩ := d
  let e := LinearEquiv.ofBijective f.toLinearMap hf
  refine ⟨(Representations.isoOfLinearEquiv (X := (b).identify.pull hJ (T)) (Y := (inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X))
    e ⟨?_,?_⟩).symm⟩
  · intro z
    have he : f.toLinearMap.comp ((T).action ((E) z)) =
        (X.obj.lieAction z).comp f.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      have h := hj ((E) z).1 ((E) z).2 x y
      rw [Prod.mk.eta,LieEquiv.symm_apply_apply] at h
      exact h
    exact LinearMap.congr_fun he
  change (inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coact.comp f.toLinearMap =
    (f.toLinearMap.rTensor (J)).comp (((b).identify.pull hJ (T)).coact)
  have hg : ((b).identify.pull hJ (T)).coact = (T).coact :=
    Identifies.coact_fixed (A := J) (b).identify hJ (T)
  rw [hg]
  unfold Representations.coact
  rw [productPairTensor_coaction]
  exact f.map_coact.symm

end ClassicalFPP.ABPTV
