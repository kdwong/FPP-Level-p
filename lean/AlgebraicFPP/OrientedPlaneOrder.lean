import AlgebraicFPP.UnitaryPlaneOrder
import AlgebraicFPP.OrientedBottom

/-! The permitted signs of the terminal coordinates preserve the
order needed for upper triangularity on a unitary block. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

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
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)


theorem RowSigns.descending {n ι : ℕ} (w : RowSigns n ι) :
    Antitone (fun i ↦ (w.unit i • ((n - i.val : ℕ) : ℂ)).re) := by
  intro i j hij
  rcases hij.eq_or_lt with h | h
  · rw [h]
  have hi : w.flip i ≠ true := fun he ↦ by have := (w.terminal i he).2; omega
  have hp := descendingNatCoordinate_pos j
  have hlt := descendingNatCoordinate_strictAnti n h
  change (((n - j.val : ℕ) : ℂ)).re < (((n - i.val : ℕ) : ℂ)).re at hlt
  cases hj : w.flip j
  · simpa [RowSigns.unit,hi,hj,Units.smul_def] using hlt.le
  have hneg := (neg_nonpos.mpr hp.le).trans (hp.trans hlt).le
  simpa [RowSigns.unit,hi,hj,Units.smul_def] using hneg

theorem oriented_unitary_plane_order
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    {p q : ℕ} (l : Fin p ↪o Fin a) (r : Fin q ↪o Fin b)
    (f : Q.l →ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (hf : ∀ H, f (Q.leviPair.inclusion (C.tangent H)) =
      Matrix.diagonal (planeUnitaryDiagonal (e₀) l r H)) :
    UnitaryPlaneMatrices C f (e₀) l r := by
  apply unitaryPlaneMatrices_of_diagonal C (e₀) l r f hf
  · simpa only [PlaneSigns.apply,hpos,signatureChosenCompactDualBasis_apply,
      signatureChosenCompactWeight_on_positiveElement,signaturePositivePlaneCoordinate,
      PlaneSigns.units,Sum.elim_inl] using s.top.descending
  simpa only [PlaneSigns.apply,hpos,signatureChosenCompactDualBasis_apply,
    signatureChosenCompactWeight_on_positiveElement,signaturePositivePlaneCoordinate,
    PlaneSigns.units,Sum.elim_inr] using s.bottom.descending

end ClassicalFPP.SectionSix
