import SharedGK.Modules.Basic
import AlgebraicFPP.StarResidualCover
import ClassicalFPP.SectionEightRetainedFactors

/-! Recovering the compact characters of the two factors from the selected lowest type. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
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
  {W : Representations.{0} P₂} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {U : BottomLayerCartan D Q} {J : HC.{0} R₁.pair}
  (L : Longest (Sites.ofWeight m hm hp) d t)
  (C₁ : StarCoordinates D₁ d) {z : Fin d → ℝ} (T : DiagonalChamber C₁ z)
  (K₁ : CompactRealization A₁)
  (hK : ∀ a : ℂ ⊗[ℝ] A₁, a * a = a → a = 0 ∨ a = 1)
  (hP : P₁.AdjointDefinedOverReal)
  (hJ : Simple J) (hH : ∃ H, HermitianOn (ambientPresentation P ha) X H)
  (real₂ : SectionFive.CompactRealization γ₂) (irr : W.IsIrreducible)

local notation "γ₁" => P₁.pairCoordinatesConjugation hP
local notation "χ₁" => T.ordinaryCartan.centralCharacter
open SectionFour
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
local notation "pr₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂)
  (B := Bprod) (productCoordinateInr A₁ A₂)
local notation "H₁" => L.toRetains.compactRestriction C C₁


include K₁ hK hP hJ hH real₂ irr in
/-- The tangent map identifies the residual compact Cartan and its complement.
The lowest type on the residual factor is then the required determinant character. -/
theorem starResidualData_of_tangent
    {r δ : ℕ} (hd : d = 2*(r+1) + δ) (hδ : δ ≤ 1)
    (hr : ∀ i, complexificationConjugation g₁ (C₁.splitAxis hd i) = C₁.splitAxis hd i)
    (ψ : T.ordinaryCartan.rootSystem.rootSpan ℝ)
    (hχ : HasInfinitesimalCharacter J.obj.lieAction ((χ₁) ψ.val))
    (v : Fin n → ℝ) (hv : ∀ i, |v (L.index i)| = |(T.basis.repr ψ.val i).re|)
    (I : ABPTV.BottomLayerInput (R := (E)) U X) :
    letI := (E)
    ∀ (hμ : I.lowestType = μ) (hη : I.weight = C.weight m)
    (M : SectionSeven.LeviCover (Q.leviPairConjugation U.realAdjoint)
      (γ₁) γ₂ (I.selectedLevi (ABPTV.theorem23 P (ρX := (E)))).inducing (inCoordinates R₁ J) W)
    (hD : D₁.HasKillingNorm)
    (hcoord : ∀ i, C.basis.repr (I.selectedLevi (ABPTV.theorem23 P (ρX := (E)))).lowestWeight
      (L.index i) = (t:ℂ)/2)
    (V : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀) (hV : ∀ Y, coordinateTangentMap M.map.coordinates (V Y) = Y)
    (hc : ∀ H, pr₁ (V (U.tangent H)) = P₁.compactTangentEquiv ((H₁) H).val)
    (hz : ∀ i, pr₂ (V (U.tangent (C.coords.symm (Pi.single (L.index i) 1)))) = 0),
    StarResidualData ha X C μ L v := by
  letI := (E)
  intro hμ hη M hD hcoord V hV hc hz
  let Z := I.selectedLevi (ABPTV.theorem23 P)
  obtain ⟨δ₁,σ,ho,hw,occ,F,hf⟩ := L.toRetains.compact_factors C C₁ M
    (K₁.real_points hP) real₂ hD Z.lowestType Z.lowest.1 Z.lowestWeight Z.lowest.2.1
    hcoord V hV hc hz
  exact starResidualData_of_cover L C₁ T K₁ hK hP hJ hH ho hw real₂ irr occ hd hδ hr ψ
    hχ v hv I hμ hη M F hf

end ClassicalFPP.ABPTV
