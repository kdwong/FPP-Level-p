import AlgebraicFPP.OrthogonalRefinedCount
import AlgebraicFPP.IntervalShift

/-! The noncompact determinant weight at a positive coordinate,
with the unpaired axis and all equal plane grades retained. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)
local notation "L" => compactRowWeight (Fin ε) (Fin a)
local notation "R" => compactRowWeight (Fin δ) (Fin b)
local notation "Idx" => Fin a ⊕ Fin b


variable {p q : ℕ} {x : Fin a → ℝ} {y : Fin b → ℝ}
  {r : Fin p ↪o Fin a} {r' : Fin q ↪o Fin b}


open private single_left single_right from AlgebraicFPP.IntervalShift
open SymplecticSum

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem planeContribution_top (hy : ∀ j, 0 ≤ y j)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim x y i)
    (i : Fin a) (hi : 0 < x i) :
    (e₀).repr C.noncompactShift (.inl i) = (δ : ℂ) + (rowContribution y (x i) : ℂ) := by
  rw [orientedElement_coordinate P hθ D hD s,single_left,
    oriented_trace P hθ D Q C hD s x y hg,
    rectangle_real_positive_first_plane x y hy i hi 1,
    Fintype.card_fin,Complex.ofReal_one,mul_one]
  simp only [rowContribution,lower,equal]
  push_cast
  ring

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem planeContribution_bottom (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim x y i)
    (j : Fin b) (hj : 0 < y j) :
    (e₀).repr C.noncompactShift (.inr j) = (ε : ℂ) + (rowContribution x (y j) : ℂ) := by
  rw [orientedElement_coordinate P hθ D hD s,single_right,
    oriented_trace P hθ D Q C hD s x y hg,
    rectangle_real_positive_second_plane x hx y j hj 1,
    Fintype.card_fin,Complex.ofReal_one,mul_one]
  simp only [rowContribution,lower,equal]
  push_cast
  ring

end ClassicalFPP.SectionSix
