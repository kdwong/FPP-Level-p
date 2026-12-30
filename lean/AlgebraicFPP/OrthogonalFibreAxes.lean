import AlgebraicFPP.PairedLevelCompact
import AlgebraicFPP.OrientedPositiveFibre
import AlgebraicFPP.OrthogonalPlaneCartan
import AlgebraicFPP.Symplectic.RowSlots
import ClassicalFPP.SectionSixOriginalFullCartan

/-! Diagonal units of the positive matrix factor on the actual compact Cartan. -/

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


variable {w : Fin a ⊕ Fin b → ℝ} {x : ℝ} {n : ℕ}
  (f : Fin n ≃ {i // w i = x})
local notation "S₀" => fibreSupport (d₀) x
local notation "F₀" => PairedLevel (opp) (S₀) (d₀) (x : ℂ) (s.fibreAxis f)
local notation "hdiag" => signature_paired_grading P hθ D Q C hD
local notation "L₀" E:arg => PairedLevel.matrixProduct E (φ) (X₀) (hdiag) Q.l
  (OrthogonalCut.mem_levi Q)
local notation "A₀'" => planeAxes (e₀)
local notation "j₀" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "c₁" => ((c₀) ∘ s.fibreAxis f)

theorem signature_fibre_axis (E : F₀) (i : Fin n) :
    (j₀) (C.includeCompact ((A₀') (f i).val)) = (L₀ E) (Matrix.single i i 1,0) := by
  have he := signature_compact_diagonal P hθ D hD ((A₀') (f i).val)
  have hm : ((φ) ((j₀) (C.includeCompact ((A₀') (f i).val))).val).val =
      Matrix.diagonal ((dC) (fun k ↦ (basis₀) k ((A₀') (f i).val))) := by
    change ((φ) (C.includeCompact _).val).val = _
    rw [C.include_eq]
    exact he
  apply E.matrixProduct_axis (φ) (X₀) (hdiag) Q.l (OrthogonalCut.mem_levi Q)
  · rw [hm]
    exact s.fibreAxis_supported f (basis₀) C.compactGrading E i
  intro l r
  rw [hm]
  exact s.fibreAxis_entry f (basis₀) i l r

theorem signature_fibre_color (i : Fin n) :
    (c₁) i = SectionFive.Rows.side (f i).val := by
  rw [Function.comp_apply,PlaneSigns.fibreAxis,PlaneSigns.positiveAxis,s.color]
  cases (f i).val <;> rfl

include hθ C hD in
theorem signature_full_abelian : IsLieAbelian Q.C.h := by
  rw [signature_bottomLayer_fullCartan_eq (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD]
  exact signatureAmbientCompactCentralizer_isLieAbelian (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ

end ClassicalFPP.SectionSix
