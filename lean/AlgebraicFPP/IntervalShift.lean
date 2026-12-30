import AlgebraicFPP.OrientedDeterminant
import AlgebraicFPP.IntervalOrders
import ClassicalFPP.SectionSixPlaneShiftCounts

/-! Coordinates of the noncompact determinant on the unitary block. -/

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

private theorem single_left (i : Fin a) :
    (Pi.single (.inl i) 1 : Idx → ℝ) = Sum.elim (Pi.single i 1) (fun _ ↦ 0) := by
  funext j
  cases j <;> simp [Pi.single_apply]

private theorem single_right (j : Fin b) :
    (Pi.single (.inr j) 1 : Idx → ℝ) = Sum.elim (fun _ ↦ 0) (Pi.single j 1) := by
  funext i
  cases i <;> simp [Pi.single_apply]

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem intervalShift_top (R₁ : IntervalRow x r) (R₂ : IntervalRow y r')
    (hy : ∀ j, 0 ≤ y j)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim x y i)
    (i : Fin p) :
    (e₀).repr C.noncompactShift (.inl (r i)) =
      (δ : ℂ) + 2 * planesBelow y + q := by
  rw [orientedElement_coordinate P hθ D hD s, single_left,
    oriented_trace P hθ D Q C hD s x y hg,
    rectangle_real_positive_first_plane x y hy (r i)
      (by rw [R₁.grade_one]; norm_num) 1, R₁.grade_one, R₂.card, Fintype.card_fin,
    Complex.ofReal_one,mul_one]
  rfl

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem intervalShift_bottom (R₁ : IntervalRow x r) (R₂ : IntervalRow y r')
    (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim x y i)
    (j : Fin q) :
    (e₀).repr C.noncompactShift (.inr (r' j)) =
      (ε : ℂ) + 2 * planesBelow x + p := by
  rw [orientedElement_coordinate P hθ D hD s, single_right,
    oriented_trace P hθ D Q C hD s x y hg,
    rectangle_real_positive_second_plane x hx y (r' j)
      (by rw [R₂.grade_one]; norm_num) 1, R₂.grade_one, R₁.card, Fintype.card_fin,
    Complex.ofReal_one,mul_one]
  rfl

end ClassicalFPP.SectionSix
