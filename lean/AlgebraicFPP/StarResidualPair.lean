import SharedGK.Modules.Basic
import AlgebraicFPP.StarResidualProduct
import AlgebraicFPP.CoveredTensorFactors

/-! Reduction of the residual assertion to the Levi pair over a central cover. -/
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

variable {A₁ g₁ A₂ g₂ B : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₁)] {P₁ : CartanPair A₁ g₁}
  [R₁ : P₁.pairCoordinates.Presentation] {D₁ : CompactWeightData P₁} [Nontrivial (Fin d)]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂}
  [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {U : BottomLayerCartan D Q}
  (L : Longest (Sites.ofWeight m hm hp) d t)
  (C₁ : StarCoordinates D₁ d)
  (K₁ : CompactRealization A₁)
  (hK : ∀ a : ℂ ⊗[ℝ] A₁, a * a = a → a = 0 ∨ a = 1)
  (hP : P₁.AdjointDefinedOverReal)
  (hH : ∃ H, HermitianOn (ambientPresentation P ha) X H)
  (real₂ : SectionFive.CompactRealization γ₂)

local notation "γ₁" => P₁.pairCoordinatesConjugation hP
open SectionFour
local notation "H₁" => L.toRetains.compactRestriction C C₁

include K₁ hK hP hH real₂ in
/-- A covering of the Levi pair suffices for the residual assertion.
Its simple tensor factors arise from the selected representation. -/
theorem starResidualData_of_pair
    {G : PositiveCartan (ℂ ⊗[ℝ] g)} (hX : Simple X)
    (Λ : G.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (I : ABPTV.BottomLayerInput (R := (E)) U X) :
    letI := (E)
    ∀ (hμ : I.lowestType = μ) (hη : I.weight = C.weight m)
    {γ : PairConjugation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (g := (ℂ ⊗[ℝ] g₁) × g₂)
      (productPairCoordinates P₁.pairCoordinates P₂)}
    (F : SectionSeven.PairCover (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (h := (ℂ ⊗[ℝ] g₁) × g₂)
      (Q := productPairCoordinates P₁.pairCoordinates P₂) (Q.leviPairConjugation U.realAdjoint) γ)
    (hγ : ProductConjugationCompatibility (Q₁ := P₁.pairCoordinates) (Q₂ := P₂) (γ₁) γ₂ γ)
    (hD : D₁.HasKillingNorm)
    (hcoord : ∀ i, C.basis.repr (I.selectedLevi (ABPTV.theorem23 P (ρX := (E)))).lowestWeight
      (L.index i) = (t:ℂ)/2)
    (h₂ : ∀ a : ℂ ⊗[ℝ] A₂, a * a = a → a = 0 ∨ a = 1)
    (i₂ : Function.Injective P₂.inclusion)
    (hc : ∀ H, (F.lie.symm (Q.leviPair.inclusion (U.tangent H))).1 = ((H₁) H).val.val)
    (hz : ∀ i, (F.lie.symm (Q.leviPair.inclusion
      (U.tangent (C.coords.symm (Pi.single (L.index i) 1))))).2 = 0),
    let Z := U.selectedAtFineParameter I (ABPTV.theorem23 P)
    StarResidualData ha X C μ L (fun i ↦ ((C.fullBasis U).repr Z.parameter i).re) := by
  letI := (E)
  intro hμ hη γ F hγ hD hcoord h₂ i₂ hc hz
  let Z := I.selectedLevi (ABPTV.theorem23 P)
  obtain ⟨J,W,M,hJ,irr,_,he,_⟩ := F.tensor_factors hγ Z.inducing Z.irreducible Z.harishChandra
  refine starResidualData_of_product L C₁ K₁ hK hP hJ hH real₂ irr hX Λ hχ I hμ hη
    M hD hcoord h₂ i₂ ?_ ?_
  · rwa [he]
  · rwa [he]

end ClassicalFPP.ABPTV
