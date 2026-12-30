import AlgebraicFPP.StarRealResidualFactor
import AlgebraicFPP.RealPartCartan
import AlgebraicFPP.RealPartEquiv
import ClassicalFPP.PairedOrthogonalCenter
import ClassicalFPP.OrthogonalKernelEquiv

/-! The covering on the kernel of the orthogonal grading. -/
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

open CompactFactor SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
  (K : CompactRealization A) (hk : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (hD : D.HasKillingNorm)
  (L : Longest (Sites.ofWeight m hm hp) d t) (U : BottomLayerCartan D Q)
  (O : OrthogonalCut Q C.phi (Set.range L.toRetains.doubleIndex))
local notation "j₀" => Retains.doubleIndex (Longest.toRetains L)
local notation "s₀" => Set.range (j₀)
local notation "H₀" => ((ProperThetaStableParabolic.grading Q) : ℂ ⊗[ℝ] g)
local notation "φ" => StarCoordinates.phi C
local notation "B₁" => block (φ) (s₀) (H₀)
local notation "B₂" => block (φ) (s₀)ᶜ (H₀)
local notation "U₁" => summandTangents Q (φ) (s₀)
local notation "U₂" => summandTangents Q (φ) (s₀)ᶜ
local notation "A₁" => coordinate (U₁)
local notation "A₂" => coordinate (U₂)
local notation "o₀" => SectionEight.opposite (n := d)
local notation "SO" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (o₀))

include K hk hD in
/-- If the retained summand is the kernel of the grading and has at least
two isotropic pairs, it carries the real semisimple pair required by the
residual series. -/
theorem residual_cover_of_kernel (hd : 2 ≤ d)
    (hz : ∀ i, O.eigenvalue ((j₀) i) = 0) :
    HasResidualCover C L U := by
  letI : NeZero d := ⟨by omega⟩
  let e := realPartEquiv (B₁) O.real_block
  let r := kernelEquiv opposite_twice opposite_twice L.toRetains.doubleIndex_injective
    L.toRetains.index_opposite C.phi (H₀) O.eigenvalue O.diagonal hz
  let ψ := e.trans r
  have hn : 2 < Fintype.card (Fin d ⊕ Fin d) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hc := orthogonal_real_center (o₀) opposite_twice hn ψ
  let θ := realTheta (B₁) P.theta P.isCartan O.cartan_block
  letI : IsKilling ℝ (realPart (B₁)) :=
    realPart_killing (B₁) P.theta P.isCartan O.cartan_block hc
  letI : IsKilling ℂ (ℂ ⊗[ℝ] realPart (B₁)) := isKilling_complexification
  have ht : IsCartanInvolution θ :=
    realTheta_isCartan (B₁) P.theta P.isCartan O.cartan_block hc
  refine residual_cover_of_real_factor K hk hD L U O θ ht e ψ ?_ ?_ ?_
  · exact realTheta_complex (B₁) P.theta P.isCartan O.cartan_block
  · exact realPart_conjugate (B₁)
  intro x
  exact restriction_extends opposite_twice opposite_twice L.toRetains.doubleIndex_injective
    L.toRetains.index_opposite C.phi (H₀) (e x)

end ClassicalFPP.ABPTV
