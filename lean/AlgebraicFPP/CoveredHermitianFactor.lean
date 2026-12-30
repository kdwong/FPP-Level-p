import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.JointNormalization
import ClassicalFPP.SectionSevenCoveredForms
import AlgebraicFPP.HCBottomLayer

/-! Hermiticity of the simple factor of a selected Levi representation. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV.BottomLayerInput

variable {A g A₁ g₁ A₂ g₂ B : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [R : P.pairCoordinates.Presentation]
  {X : HC.{0} R.pair} {D : CompactWeightData P}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  {P₁ : CartanPair A₁ g₁} [R₁ : P₁.pairCoordinates.Presentation]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂}
  {W : Representations.{0} P₂} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {U : BottomLayerCartan D Q} {J : HC.{0} R₁.pair}
  (I : BottomLayerInput U X) (h23 : Theorem23Statement P)

local notation "Z₀" => I.selectedLevi h23

/-- The invariant form on the ambient module determines the existence
of an invariant nondegenerate form on the first factor. The product may
map onto the Levi with a nontrivial finite kernel. -/
theorem hermitian_first_factor
    (hP : P₁.AdjointDefinedOverReal)
    (M : SectionSeven.LeviCover (Q.leviPairConjugation U.realAdjoint)
      (P₁.pairCoordinatesConjugation hP) γ₂ (Z₀).inducing (inCoordinates R₁ J) W)
    (hJ : Simple J) (pts : SectionFive.CompactRealization (P₁.pairCoordinatesConjugation hP))
    (hH : ∃ H, HermitianOn R X H) : ∃ G, HermitianOn R₁ J G := by
  obtain ⟨H,hH⟩ := hH
  obtain ⟨b,hb⟩ := (I.selectedLevi_hermiticity h23).mp ⟨coordinateForm R X H hH,hH.2.2⟩
  have hb' : b.toForm ≠ 0 := by
    intro he
    letI := (Z₀).irreducible.1
    obtain ⟨y,hy⟩ := exists_ne (0 : (Z₀).inducing.V)
    exact hy (hb.1 y (fun z ↦ by rw [he]; rfl))
  obtain ⟨F,hF⟩ := M.factor_form b hb' ((inCoordinates_simple R₁ J).mp hJ)
    ((inCoordinates R₁ J).admissible (inCoordinates_hc R₁ J)) pts
  let G := InvariantHermitianForm.ofPairForm J hP F
  letI : Module ℝ J.obj.V := Module.restrictScalars ℝ ℂ J.obj.V
  letI : IsScalarTower ℝ ℂ J.obj.V := IsScalarTower.restrictScalars ℝ ℂ J.obj.V
  exact ⟨G.toForm,J.obj.isHC_iff.mp J.property,(invariantFormEquiv R₁ J G).property,hF⟩

end ClassicalFPP.ABPTV.BottomLayerInput
