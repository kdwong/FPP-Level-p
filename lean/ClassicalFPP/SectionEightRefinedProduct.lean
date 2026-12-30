import ClassicalFPP.SectionEightRefinedAxes
import ClassicalFPP.SectionEightRefinedLevi
import AlgebraicFPP.UnitaryBlockFibre

/-! The matrix direct summand of the refined Levi and its compact Cartan axes. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n)
open SectionFour SectionSeven ABPTV RationalComodule

namespace StarCoordinates
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} [Q.ambientPair.Presentation] (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "Π₁" => Sites.componentSupport S a
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "U₁" => CompactFactor.summandTangents Q (StarCoordinates.phi C) (Π₁)
local notation "U₂" => CompactFactor.summandTangents Q (StarCoordinates.phi C) (Π₁)ᶜ
local notation "A₁" => CompactFactor.coordinate (U₁)
local notation "A₂" => CompactFactor.coordinate (U₂)
local notation "f₁" => StarCoordinates.unitaryLie C V S hg a ha

variable [P.pairCoordinates.Presentation] [Nontrivial (Fin n)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  (hD : D.HasKillingNorm) (K : CompactRealization A)
  (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
  (p : DefiningProjection P C.phi) (hr : C.IsRealMatrix)
variable {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'} [Q'.ambientPair.Presentation]
  (V' : BottomLayerCartan D Q') (N₀ : NestedNormalizedParabolicData Q' Q)
  {B D₀ : Type} [CommRing B] [HopfAlgebra ℝ B] [CommRing D₀] [HopfAlgebra ℂ D₀]
local notation "L₃" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q') : 𝔤)
local notation "U₃" => CompactFactor.summandTangents Q' (StarCoordinates.phi C) (Π₁)
local notation "A₃" => CompactFactor.coordinate (U₃)
variable (hf : V'.compactGrading = C.diagonalElement (S.componentGrade a))
  {T : UnitarySignatureContext P' (Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)) (Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a)))} (E : UnitaryMatrixCoordinates T)
  {d : UnitaryBlockDatum (Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)) (Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a)))} (R : E.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D₀)
  (hR : C.ComponentParabolic V S hg a ha E R Q')
local notation "i₃" => LieSubalgebra.inclusion (StarCoordinates.refined_component_le C V S hg a V' hf)
local notation "L₄" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q') : 𝔤)
local notation "e₃" => StarCoordinates.refinedLeviEquiv C V S hg a ha V' hf E R hR
local notation "j₀" => LieSubalgebra.inclusion Q'.cartan_le_levi
local notation "a₀" => StarCoordinates.componentAxes C S a
local notation "j₁" => Sites.componentAxis S a
local notation "i₁" => (fun i : Fin (p₀ + q₀) ↦ Sites.componentIndex S a (finSumFinEquiv.symm i))

/-- The refined Levi, written as the ordinary block Levi on the chosen
component and the unchanged orthogonal complement. -/
def refinedProduct (hD : D.HasKillingNorm) : (R.levi × (L₄)) ≃ₗ⁅ℂ⁆ Q'.l :=
  let O := C.componentCut S a V' hf hD
  LieEquiv.ofBijective
    (join C.phi (Π₁) Q'.grading.val Q'.l (OrthogonalCut.mem_levi Q') (e₃).symm)
    (join_bijective C.phi (Π₁) Q'.grading.val Q'.l (OrthogonalCut.mem_levi Q') (e₃).symm
      O.involutive O.opposite O.eigenvalue O.diagonal O.separate)

local notation "J" => StarCoordinates.refinedProduct C V S hg a ha V' hf E R hR hD

theorem refinedProduct_apply (x : R.levi) (y : L₄) :
    ((J) (x,y)).val = ((e₃).symm x).val + y.val := rfl

theorem refined_axis (i : Fin (p₀ + q₀)) :
    ∃ x : R.levi, R.blockRealization.matrix x = single i i 1 ∧
      (j₀) (V'.includeCompact ((a₀) i)) = (J) (x,0) := by
  let h := (j₀) (V'.includeCompact ((a₀) i))
  have hm : (C.phi h.val).val =
      (orthogonalPairingRootVector (opposite (n := n)) opposite_twice ((j₁) i) ((j₁) i)).val := by
    change (C.phi (V'.includeCompact _).val).val = _
    rw [V'.include_eq,C.component_axis_matrix S a ha i]
  have hx : h.val ∈ (L₃) := by
    refine ⟨?_,(OrthogonalCut.mem_levi Q' _).mp h.property⟩
    rw [hm]
    exact (S.componentLevel a ha).supported_unit i i
  let z : L₃ := ⟨_,hx⟩
  refine ⟨(e₃) z,?_,Subtype.ext ?_⟩
  · change E.lie ((e₃) z).val = _
    rw [C.refinedLeviEquiv_apply,E.lie.apply_symm_apply]
    change (C.phi h.val).val.submatrix (j₁) (j₁) = _
    rw [hm]
    exact (S.componentLevel a ha).restrict_unit i i
  rw [C.refinedProduct_apply,LieEquiv.symm_apply_apply]
  exact (add_zero _).symm

end StarCoordinates

end ClassicalFPP.SectionEight
