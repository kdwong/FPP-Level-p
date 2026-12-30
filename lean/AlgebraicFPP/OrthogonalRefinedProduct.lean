import AlgebraicFPP.OrthogonalRefinedAxis
import AlgebraicFPP.OrientedUnitAxis
import AlgebraicFPP.NormalizedPlaneFactor
import AlgebraicFPP.OrthogonalRefinedCompact
import AlgebraicFPP.UnitaryBlockFibre
/-! The axes of the unitary block correspond to actual axes of
the compact Cartan in the refined orthogonal centralizer. -/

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
  (Q' : ProperThetaStableParabolic P B') (C' : BottomLayerCartan D Q')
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

private theorem refined_axis_entry
    (E : F₁) (O : OrthogonalRefinement Q Q' (φ) (S₁)) (i : Fin (p + q)) :
    ∃ z : L₃, (f₁ E) (LieSubalgebra.inclusion O.left z) = Matrix.single i i 1 ∧
      ((j₀) (C'.includeCompact ((a₀) i))).val = z.val := by
  let X := (j₀) (C'.includeCompact ((a₀) i))
  let u := (dC) (fun k ↦ (basis₀) k ((a₀) i))
  have hX : ((φ) X.val).val = diagonal u := by
    change ((φ) (C'.includeCompact ((a₀) i)).val).val = _
    rw [C'.include_eq]
    exact signature_compact_diagonal P hθ D hD _
  have hm : X.val ∈ L₃ := by
    refine ⟨?_,(OrthogonalCut.mem_levi Q' _).mp X.property⟩
    rw [hX]
    exact s.axis_supported R (basis₀) C.compactGrading E _ ⟨finSumFinEquiv.symm i,rfl⟩
  let z : L₃ := ⟨X.val,hm⟩
  refine ⟨z,?_,rfl⟩
  have ht := congrArg (fun A ↦ (matrixLie (w₀) A).submatrix (s.unitaryAxis R)
    (s.unitaryAxis R)) hX
  exact ht.trans (s.unitary_axis_single R (basis₀) (w₀) E.injective i)

theorem signature_refined_axis
    (E : F₁) (O : OrthogonalRefinement Q Q' (φ) (S₁)) (e : (L₃) ≃ₗ⁅ℂ⁆ T.levi)
    (he : ∀ x, N.lie (e x).val = (f₁ E) (LieSubalgebra.inclusion O.left x))
    (i : Fin (p + q)) :
    ∃ x : T.levi, T.blockRealization.matrix x = Matrix.single i i 1 ∧
      (j₀) (C'.includeCompact ((a₀) i)) = (J₀ O e) (x,0) :=
  O.first_axis T.levi e T.blockRealization.matrix
    (fun z ↦ (f₁ E) (LieSubalgebra.inclusion O.left z)) he
    ((j₀) (C'.includeCompact ((a₀) i))) (Matrix.single i i 1)
    (refined_axis_entry P hθ D Q C hD s (R := R) Q' C' E O i)

end ClassicalFPP.SectionSix
