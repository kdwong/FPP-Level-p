import ClassicalFPP.CartanEigenspaces
import AlgebraicFPP.OrientedUnitaryAxes
import AlgebraicFPP.NormalizedPlaneFactor
import AlgebraicFPP.OrthogonalRealMatrix

/-! Real conjugation on the unitary Lie algebra cut out by an
interval of positive orthogonal planes. -/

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

open SectionFour Matrix
local notation "f₁" E:arg => normalizedPlaneFactor P hθ D Q C hD s (R := R) E
local notation "y₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "y₂" => (fun j : Fin q ↦ finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q))
local notation "j₀" => s.unitaryAxis R
local notation "c₁" => ((c₀) ∘ (j₀))

private theorem unitary_submatrix_real {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (c : J → Bool) (j : I → J)
    (S : Matrix I I ℂ) (hS : S = diagonal (fun i ↦ rowSign (c (j i))))
    (A B : Matrix J J ℂ) (hB : B = -(matrixTheta c A).conjTranspose) :
    B.submatrix j j = -(S * (A.submatrix j j).conjTranspose * S) := by
  rw [hS,hB]
  ext i k
  simp only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.conjTranspose_apply, matrixTheta, star_mul]
  have hr (b : Bool) : star (rowSign b) = rowSign b := by
    cases b <;> simp [rowSign]
  rw [hr,hr]
  ring

theorem normalizedPlaneFactor_real (E : F₁) (x y : L₁) (he : y.val = (σ) x.val) :
    (f₁ E) y = -(unitarySignatureMatrix p q * ((f₁ E) x).conjTranspose *
      unitarySignatureMatrix p q) := by
  have hm := (congrArg (fun z ↦ rescale (w₀) ((φ) z).val) he).trans
    (signature_normalized_conjugation (Fin ε) (Fin a) (Fin δ) (Fin b) x.val)
  exact unitary_submatrix_real (c₀) (j₀) _ (s.unitaryAxis_signature R)
    (rescale (w₀) ((φ) x.val).val) (rescale (w₀) ((φ) y.val).val) hm

theorem normalizedPlaneFactor_blocks (E : F₁) (x : L₁) (hx : x.val ∈ P.k) :
    (f₁ E) x = unitaryBlockDiagonal (fun i j ↦ (f₁ E) x ((y₁) i) ((y₁) j))
      (fun i j ↦ (f₁ E) x ((y₂) i) ((y₂) j)) := by
  apply s.unitaryAxis_blocks R
  exact (normalizedPlaneFactor_theta P hθ D Q C hD s E x x
    ((cartan_compact_iff_complexTheta_fixed P x.val).mp hx).symm).symm

end ClassicalFPP.SectionSix
