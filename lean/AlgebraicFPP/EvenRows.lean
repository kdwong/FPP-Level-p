import AlgebraicFPP.SignedEvenZero
import AlgebraicFPP.OrthogonalZeroRanks

/-! The zero forced by the compact string in each of the two orders. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD


open OrthogonalReflection
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "top₀" => rowContent α β ε δ 0
local notation "bot₀" => rowContent β α δ ε 0
local notation "c" => integralContents α β ε δ

variable (hα : Antitone α) (hβ : Antitone β)

include hα hβ in
theorem even_first : EvenCoordinates C (e₀) (e₁) α β := by
  intro hε hδ hdim hd
  subst ε
  subst δ
  apply signed_even_zero P hθ D Q C hD s 1 (Or.inl ⟨rfl,zero_ranks hα hβ hdim hd⟩)
  rintro (i|k) hs hc
  · have hi := zero_implies_weight_zero hα hβ hdim i hc
    simp [integralRows,signedRows,realCoordinateWeightMap_coefficients,hi]
  norm_num [planeSign] at hs

include hα hβ in
theorem even_second : EvenCoordinates C (swapRows (e₀)) (swapFull (e₁)) β α := by
  intro hδ hε hdim hd
  subst ε
  subst δ
  rw [swap_integralRows]
  apply CoordinateVanishing.swap
  apply signed_even_zero P hθ D Q C hD s (-1) (Or.inr ⟨rfl,zero_ranks hβ hα hdim hd⟩)
  rintro (i|k) hs hc
  · norm_num [planeSign] at hs
  have hk := zero_implies_weight_zero hβ hα hdim k hc
  simp [integralRows,signedRows,realCoordinateWeightMap_coefficients,hk]

end ClassicalFPP.SectionSix
