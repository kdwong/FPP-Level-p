import ClassicalFPP.SectionEightUnitaryPacket
import ClassicalFPP.SectionEightComponentPlacement
import AlgebraicFPP.OrthogonalTensorFactors

/-! The unitary factor of the selected Levi module. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  [R : P.pairCoordinates.Presentation] {X : HC.{0} R.pair} {μ : CompactType A}
local notation "S" => Sites.ofWeight m hm hp
open SectionFour SectionSeven ABPTV
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} [Q.ambientPair.Presentation] (V : BottomLayerCartan D Q)
  (hg : V.compactGrading = C.diagonalElement (Sites.ofWeight m hm hp).unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade (S)) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade (S)) (-a))
local notation "Π₁" => Sites.componentSupport (S) a
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)

namespace StarCoordinates

variable (I : ABPTV.BottomLayerInput V X)
  {d : ℕ} {v : Fin n → ℝ} [Nontrivial (Fin n)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z₀" => I.selectedLevi (ABPTV.theorem23 P)

include hD in
/-- The connected product covering is obtained from the two opposite
eigenspaces and their orthogonal complement. It need not be a direct
product decomposition of the Levi group. -/
theorem placement_of_constituent
    (K : CompactRealization A) (hk : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hμ : I.lowestType = μ) (hη : I.weight = C.weight m)
    (hH : ∃ H, HermitianOn R X H)
    (ν : Module.Dual ℂ D.h) (u : ℝ) (B : UnitaryBlockDatum p₀ q₀) (hB : B.IsValid)
    (hw : B.lowestWeight = C.componentWeight (S) a (Z₀).lowestWeight u)
    (hc : B.LabelledCharacter (C.componentParameter (S) a ν u))
    (hs : C.SelectsComponent V (S) hg a ha (Z₀).inducing u B hB)
    (hv : ∀ i, let w := C.oriented (S) (ν + Q.rhoU.comp V.includeCompact) i; |v i| = |w| ∧
      (0 < Longest.height (S) d i → v i = w))
    (i : Fin n) (hi : |(S).unitaryGrade i| = a) (hi' : 0 < Longest.height (S) d i) :
    ∃ T : PositiveChain (S) d v, T.Contains i ∧ T.Placed C X μ := by
  let O := C.unitaryCut hD V (S) hg a
  obtain ⟨M,R₁,γ₁,k₁,N,R₂,γ₂,k₂,Y,W,L,hY,hw',hW,hl,ht,hγ,hσ,h₂⟩ :=
    O.tensor_decomposition K V.realAdjoint hk (Z₀).inducing (Z₀).irreducible (Z₀).harishChandra
  letI := R₁
  letI := R₂
  have sel := hs M γ₁ N γ₂ (inCoordinates R₁ Y) W L k₁ k₂
    ((inCoordinates_simple R₁ Y).mp hY) (inCoordinates_hc R₁ Y) hw' hW hl ht hγ hσ
  exact C.component_placement V hg a ha I hμ hη hH L k₁ k₂
    (generated_connected _) (generated_connected _) R₁.injective h₂ hw'
    (LieEquiv.refl : L₀ ≃ₗ⁅ℂ⁆ L₀) (LieEquiv.refl : L₂ ≃ₗ⁅ℂ⁆ L₂) hl ν u B hB hw hc sel hv i hi hi'

end StarCoordinates

end ClassicalFPP.SectionEight
