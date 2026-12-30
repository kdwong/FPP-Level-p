import AlgebraicFPP.OrthogonalPairedCut
import AlgebraicFPP.OrthogonalLevelProjection
import AlgebraicFPP.OrientedPlaneSupport
import AlgebraicFPP.UnitaryPlaneOrder

/-! The unitary summand is the eigenspace of the interval grading
with eigenvalue one. Its compact Cartan restriction uses the selected
planes in the given order. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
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

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val

local notation "S₁" => intervalSupport (d₀)
local notation "L₁" => block (φ) (S₁) (X₀)
local notation "L₂" => block (φ) (S₁)ᶜ (X₀)
local notation "ho" => orthogonalCompactOpposite_involutive (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
local notation "F₁" => PairedLevel (opp) (S₁) (d₀) (1 : ℂ) (s.unitaryAxis R)
local notation "hdiag" => signature_paired_grading P hθ D Q C hD

theorem signature_interval_level (U : PositiveInterval α β ε δ t R.top R.bottom)
    (hα : Antitone α) (hβ : Antitone β)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim U.x U.y i) :
    F₁ := by
  refine PositiveInterval.paired s (R := R) (basis₀) C.compactGrading U hα hβ ?_
  intro i
  exact Complex.ext (by rw [Complex.ofReal_re]; exact hg i)
    (by rw [Complex.ofReal_im]; exact signature_oriented_grading_real P hθ D Q C hD s i)

theorem signature_projection_diagonal
    (E : F₁)
    (L : ((L₁) × (L₂)) ≃ₗ⁅ℂ⁆ Q.l)
    (hL : ∀ (x : L₁) (y : L₂), (L (x,y)).val = x.val + y.val)
    (T : D.h) :
    E.equiv (φ) (X₀) (hdiag) (L.symm (Q.leviPair.inclusion (C.tangent T))).1 =
      Matrix.diagonal (planeUnitaryDiagonal (e₀) R.top R.bottom T) := by
  have hi : ((φ) (Q.leviPair.inclusion (C.tangent T)).val).val =
      Matrix.diagonal ((dC) (fun i ↦ (basis₀) i T)) := by
    rw [C.tangent_eq]
    exact signature_compact_diagonal P hθ D hD T
  rw [E.first_diagonal (φ) (X₀) (hdiag) L hL _ _ hi]
  apply congrArg Matrix.diagonal
  funext i
  rw [Function.comp_apply,s.unitaryAxis_eval R (basis₀) T i]
  unfold planeUnitaryDiagonal
  rw [Function.comp_apply]
  cases finSumFinEquiv.symm i <;> rfl

end ClassicalFPP.SectionSix
