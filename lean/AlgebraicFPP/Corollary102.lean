import AlgebraicFPP.ProductData
import AlgebraicFPP.ProductRealization
import AlgebraicFPP.ProductReal
import AlgebraicFPP.TensorPlacement
import ClassicalFPP.SectionTenReversedOrder

/-! Corollary 10.2 for two factors. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule SectionTen SectionTen.ProductSystem

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)] [IsKilling ℂ (ℂ ⊗[ℝ] (g × h))]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  {P : CartanPair A g} {Q : CartanPair B h}
  (D : CompactWeightData P) (D' : CompactWeightData Q)
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (C' : PositiveCartan (ℂ ⊗[ℝ] h))
  (K : CompactRealization A) (L : CompactRealization B)
  [SecondCountableTopology L.K] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

local notation "E" => productComplexificationLieEquiv g h
local notation "J" => positive (E) C C'
local notation "D₀" => productCompactWeightData D D' ha hb
local notation "R" => productCartanPair P Q
local notation "u" => CompactFactors.original P Q


include K L in
/-- Corollary 10.2 for two factors, stated on the ABPTV Harish-Chandra
categories. The proper parabolic exclusion refers to the original
product module. -/
theorem firstLevel_product
    (hA : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (hB : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))
    (hT : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (hp : P.AdjointDefinedOverReal) (hq : Q.AdjointDefinedOverReal)
    (h₁ : FirstLevelAssertion hA D C) (h₂ : FirstLevelAssertion hB D' C') :
    letI := product_finite_type A B
    FirstLevelAssertion hT (D₀) (J) := by
  letI := product_finite_type A B
  letI := ambientPresentation P hA
  letI := ambientPresentation Q hB
  letI := ambientPresentation (productCartanPair P Q) hT
  apply firstLevelAssertion_of_presented hT (D₀) (J)
  intro X H Λ hX hH hχ hno hout
  have hp₁ := presented_of_firstLevelAssertion hA D C h₁
  have hp₂ := presented_of_firstLevelAssertion hB D' C' h₂
  rcases product_alternative D D' C C' K L ha hb X hp₁ hp₂ H Λ hX hH hχ hout with
    h | ⟨Y,Z,iY,iZ,d,hY,hZ,hw⟩
  · exact h
  exfalso
  apply hno
  let hJ := separates_product K.algebraicPoints L.algebraicPoints
  let hJ' := separates_product L.algebraicPoints K.algebraicPoints
  obtain ⟨e⟩ := d.iso hJ
  have sY := (inCoordinates_simple (P := P.pairCoordinates) (ambientPresentation P hA) Y).mpr iY
  have sZ := (inCoordinates_simple (P := Q.pairCoordinates) (ambientPresentation Q hB) Z).mpr iZ
  rcases hw with hw | hw
  · exact product_realization (u) hJ hJ hA hB L.algebraicPoints hp X Y Z e sY sZ C'
      (secondParameter (E) C C' Λ).val.val hZ hw
  let c := (u).reverseTensor hJ hJ hJ' Y.obj Z.obj
  exact product_realization (u).swap hJ hJ' hB hA K.algebraicPoints hq X Z Y (e ≪≫ c) sZ sY C
    (firstParameter (E) C C' Λ).val.val hY hw

end ClassicalFPP.ABPTV
