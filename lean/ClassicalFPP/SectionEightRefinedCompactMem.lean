import ClassicalFPP.SectionEightRefinedProduct
import ClassicalFPP.SectionEightComponentCompactRange

/-! The embedding of the compact subalgebra on the refined component. -/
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
local notation "J" => StarCoordinates.refinedProduct C V S hg a ha V' hf E R hR hD
local notation "v₀" => DiagonalChamber.entry (Sites.componentGrade S a)
open PolarRestriction

local notation "L" => (J).toLieHom.comp (LieHom.inl ℂ R.levi (L₄))

/-- The compact part of the unitary inducing Levi belongs to the
compact part of the refined orthogonal Levi under the same inclusion. -/
theorem refined_compact_mem (x : R.levi)
    (b : Matrix (Fin p₀) (Fin p₀) ℂ) (c : Matrix (Fin q₀) (Fin q₀) ℂ)
    (hx : E.lie x.val = unitaryBlockDiagonal b c) :
    ((J) (x,0)).val ∈ P.k := by
  let z := (i₃) ((e₃).symm x)
  let O := C.unitaryCut hD V S hg a
  let y : L₀ := ⟨complexificationLieEquiv P.theta z.val,O.cartan_block z.val z.property⟩
  have hz : E.lie x.val = (f₁) z := by
    have h := C.refinedLeviEquiv_apply V S hg a ha V' hf E R hR ((e₃).symm x)
    rw [LieEquiv.apply_symm_apply] at h
    exact (congrArg E.lie h).trans (E.lie.apply_symm_apply _)
  have hy : y = z := by
    apply (f₁).injective
    change (f₁) y = (f₁) z
    rw [C.component_theta V S hg a ha z y rfl,← hz,hx,S.component_fixed]
  rw [C.refinedProduct_apply,show (0 : L₄).val = (0 : 𝔤) from rfl,add_zero]
  exact (cartan_compact_iff_complexTheta_fixed P z.val).mpr (congrArg Subtype.val hy)

end StarCoordinates

end ClassicalFPP.SectionEight
