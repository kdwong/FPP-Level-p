import AlgebraicFPP.OrthogonalPlaneSelection
import AlgebraicFPP.OrthogonalAxisScale
import AlgebraicFPP.IsotropicNormalization

/-! In the selected eigenspace we normalize the two possible
isotropic basis vectors to equal Hermitian length. The Cartan
coordinates are unchanged under this diagonal conjugation. -/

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

open IsotropicRescaling
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "w₀" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "σ" => complexificationConjugation
  (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))
local notation "θ" => complexificationLieEquiv P.theta

def normalizedPlaneFactor (E : F₁) : (L₁) ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q :=
  (E.equiv (φ) (X₀) (hdiag)).trans (matrixLie ((w₀) ∘ s.unitaryAxis R))

local notation "f₁" E:arg => normalizedPlaneFactor P hθ D Q C hD s (R := R) E

theorem normalizedPlaneFactor_entry (E : F₁) (x : L₁) (i j : Fin (p + q)) :
    (f₁ E) x i j =
      rescale (w₀) ((φ) x.val).val (s.unitaryAxis R i) (s.unitaryAxis R j) := rfl

theorem normalizedPlaneFactor_diagonal
    (E : F₁)
    (L : ((L₁) × (L₂)) ≃ₗ⁅ℂ⁆ Q.l)
    (hL : ∀ (x : L₁) (y : L₂), (L (x,y)).val = x.val + y.val)
    (T : D.h) :
    (f₁ E) (L.symm (Q.leviPair.inclusion (C.tangent T))).1 =
      Matrix.diagonal (planeUnitaryDiagonal (e₀) R.top R.bottom T) := by
  unfold normalizedPlaneFactor
  rw [LieEquiv.trans_apply,signature_projection_diagonal P hθ D Q C hD s E L hL T,
    matrixLie_diagonal]

theorem normalizedPlaneFactor_theta (E : F₁) (x y : L₁) (he : y.val = (θ) x.val) :
    (f₁ E) y = matrixTheta ((c₀) ∘ s.unitaryAxis R) ((f₁ E) x) := by
  have ht : ((φ) y.val).val = matrixTheta (c₀) ((φ) x.val).val := by
    rw [he,hθ]
    exact signaturePairedComplexificationEquiv_theta _ _ _ _ _
  have hm := (congrArg (matrixLie (w₀)) ht).trans
    (matrixLie_theta (w₀) (c₀) ((φ) x.val).val)
  exact congrArg (fun m ↦ Matrix.submatrix m (s.unitaryAxis R) (s.unitaryAxis R)) hm

end ClassicalFPP.SectionSix
