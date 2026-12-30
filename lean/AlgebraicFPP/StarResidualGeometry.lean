import SharedGK.Modules.Basic
import AlgebraicFPP.StarResidualPair
import AlgebraicFPP.StarLeviGeometry
import ClassicalFPP.SectionEightRetainedProjection

/-! The residual inducing family on the selected representation. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n d : ℕ} {t : ℤ}
  {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)} {X : HC.{0} (ambient P ha)}
  {C : StarCoordinates D n} {μ : CompactType A}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "E" => ambientPresentation P ha
local notation "S" => Sites.ofWeight m hm hp

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  [Q.ambientPair.Presentation] {U : BottomLayerCartan D Q}

/-- All comparisons with the residual ordinary series follow from
the covering of the Levi pair. -/
theorem starResidualData_of_geometry [Nontrivial (Fin d)]
    (L : Longest (S) d t)
    {G : PositiveCartan (ℂ ⊗[ℝ] g)} (hX : Simple X)
    (Λ : G.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hH : ∃ H, HermitianOn (E) X H)
    (I : ABPTV.BottomLayerInput (R := (E)) U X) :
    letI := (E)
    ∀ (hμ : I.lowestType = μ) (hη : I.weight = C.weight m)
    (h : HasResidualCover C L U)
    (hcoord : ∀ i, C.basis.repr (I.selectedLevi (ABPTV.theorem23 P (ρX := (E)))).lowestWeight
      (L.index i) = (t:ℂ)/2),
    let Z := U.selectedAtFineParameter I (ABPTV.theorem23 P)
    StarResidualData ha X C μ L (fun i ↦ ((C.fullBasis U).repr Z.parameter i).re) := by
  letI := (E)
  intro hμ hη h hcoord
  obtain ⟨A₁,g₁,r₁,c₁,l₁,a₁,f₁,s₁,k₁,b₁,P₁,R₁,D₁,C₁,K₁,hP₁,
    A₂,g₂,r₂,c₂,l₂,a₂,P₂,R₂,γ₂,real₂,γ,F,hγ,hD₁,h₁,h₂,i₂,he⟩ := h
  exact starResidualData_of_pair L C₁ K₁ h₁ hP₁ hH real₂ hX Λ hχ I hμ hη F hγ hD₁
    hcoord h₂ i₂ (L.toRetains.retained_first C C₁ U F.lie he)
      (L.toRetains.retained_second C C₁ U F.lie he)

end ClassicalFPP.ABPTV
