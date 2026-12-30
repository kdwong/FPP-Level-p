import AlgebraicFPP.AngularMatrixSummand
import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalRefinedCompactType
import AlgebraicFPP.OrthogonalFibreAxes
import AlgebraicFPP.MatrixSummandCoefficient
import AlgebraicFPP.UnitaryAngularLine
/-! A single lowest compact vector realizes the angular character
on the entire refined unitary Levi. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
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
  {d : UnitaryBlockDatum p q} (T : N.BlockInductionCoordinates d D' L)
local notation "d₁" => (dC) (fun i ↦ (basis₀) i C'.compactGrading)
local notation "f₁" E:arg => normalizedPlaneFactor P hθ D Q C hD s (R := R) E
local notation "L₃" => block (φ) (S₁) Q'.grading.val
local notation "L₄" => block (φ) (S₁)ᶜ Q'.grading.val
local notation "a₀" => fun i : Fin (p + q) ↦ planeAxes (e₀) (R.inclusion (finSumFinEquiv.symm i))
local notation "c₁" => (c₀) ∘ s.unitaryAxis R
local notation "j₀" => LieSubalgebra.inclusion Q'.cartan_le_levi
local notation "J₀" d':arg l':arg => OrthogonalRefinement.product d' T.levi l'
local notation "j₁" d':arg l':arg => (J₀ d' l').toLieHom.comp (LieHom.inl ℂ T.levi (L₄))
open Matrix SectionFour

open PolarRestriction

theorem signature_refined_line
    (E : F₁) (O : OrthogonalRefinement Q Q' (φ) (S₁)) (e : (L₃) ≃ₗ⁅ℂ⁆ T.levi)
    (he : ∀ x, N.lie (e x).val = (f₁ E) (LieSubalgebra.inclusion O.left x))
    (U : Representations.{0} Q'.leviPair) (τ : LeviCompactType B')
    (ζ : Dual ℂ D.h) (hτ : C'.IsLeviLowest U τ ζ) (u : ℝ)
    (hw : ∀ i, (e₀).repr ζ (R.inclusion i) = (d.angularWeight i : ℂ) - (u : ℂ)) :
    T.HasAngularLine u (U.action.comp (j₁ O e)) := by
  letI : IsLieAbelian Q'.C.h := signature_full_abelian P hθ D Q' C' hD
  have hw' : (ζ ∘ (a₀)) =
      (fun i : Fin (p + q) ↦ (d.angularWeight (finSumFinEquiv.symm i) : ℂ) - (u : ℂ)) := by
    funext i
    exact (planeAxes_apply (e₀) ζ _).trans (hw _)
  exact T.angular_of_matrix_summand C' (J₀ O e) (a₀)
    (signature_refined_axis P hθ D Q C hD s (R := R) Q' C' T E O e he)
    U τ ζ hτ u hw'
    (signature_refined_angular_equal P hθ D Q C hD s (R := R) Q' T E O e he)
    (signature_refined_compact_mem P hθ D Q C hD s (R := R) Q' T E O e he)

end ClassicalFPP.SectionSix
