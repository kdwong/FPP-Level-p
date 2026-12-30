import AlgebraicFPP.NormalizedPlaneFactor
import AlgebraicFPP.OrthogonalRefinedAxes
import AlgebraicFPP.OrthogonalRefinedOrder
import AlgebraicFPP.RefinedBlockParabolic
/-! Projection of the finer orthogonal parabolic to the normalized
unitary block of the coarser Levi. -/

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

variable {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
  (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation] (C' : BottomLayerCartan D Q')
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  {F : UnitarySignatureContext P' p q} {N : UnitaryMatrixCoordinates F}
  {D' L : Type} [CommRing D'] [HopfAlgebra ℂ D'] [CommRing L] [HopfAlgebra ℂ L]
  {d : UnitaryBlockDatum p q} {r : ℝ}
  (U : PositiveInterval α β ε δ t R.top R.bottom)
local notation "d₁" => (dC) (fun i ↦ (basis₀) i C'.compactGrading)
local notation "f₁" E:arg => normalizedPlaneFactor P hθ D Q C hD s (R := R) E

theorem normalizedPlaneFactor_refinement
    (ht : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim U.x U.y i)
    (hv : ∀ i, ((e₀) i C'.compactGrading).re =
      intervalRefinement U.lower U.upper (compactPlaneContent α β ε δ t i))
    (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
    (hd : d.IsValid) (hm : R.Matches d r)
    (T : N.BlockInductionCoordinates d D' L) (E : F₁)
    (x : L₁) (y : L₂) (X : g') (hX : N.lie X = (f₁ E) x) :
    (x.val + y.val ∈ Q'.q ↔ X ∈ T.parabolic) ∧
    (x.val + y.val ∈ Q'.l ↔ X ∈ T.levi) ∧
    (x.val + y.val ∈ Q'.u ↔ X ∈ T.radical ∧ y = 0) := by
  let v : Idx → ℝ := fun i ↦ ((d₁) i).re
  have hneg (i) : v ((opp) i) = -v i := by
    dsimp only [v]
    rw [signatureCartanDiagonalCoordinate_opposite,Complex.neg_re]
  have hfix := refined_axis_complement s (basis₀) C.compactGrading C'.compactGrading
    (R := R) U ht hv (signature_oriented_grading_real P hθ D Q C hD s)
  have he : ((φ) Q'.grading.val).val = Matrix.diagonal (fun i ↦ (v i : ℂ)) := by
    rw [signature_paired_grading P hθ D Q' C' hD]
    congr 1
    funext i
    exact Complex.ext rfl (s.real_diagonal (basis₀) C'.compactGrading
      (signature_oriented_grading_real P hθ D Q' C' hD s) i)
  have ho' := refined_axis_order s (basis₀) C'.compactGrading
    (R := R) U hα hβ hz hd hm hv
  refine refined_block_parabolic Q' (φ) (X₀) E (hdiag) v hneg hfix he ho'
    T (w₀) x y X ?_
  intro i k
  rw [hX,normalizedPlaneFactor_entry]

end ClassicalFPP.SectionSix
