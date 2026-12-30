import ClassicalFPP.SectionEightRefinedProduct
import ClassicalFPP.SectionEightRefinedShift
import ClassicalFPP.SectionEightFineMatching

/-! The compact character is constant on each compact block of the selected summand. -/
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

/-- The matrix projection of the refined product is the literal
restriction to the chosen positive axes. -/
theorem refinedProduct_entry (X : Q'.l) (i j : Fin (p₀ + q₀)) :
    R.blockRealization.matrix ((J).symm X).1 i j =
      (C.phi X.val).val ((j₁) i) ((j₁) j) := by
  have hs : Function.Surjective (fun z ↦ (J) z) := (J).surjective
  obtain ⟨⟨x,y⟩,rfl⟩ := hs X
  rw [(J).symm_apply_apply,C.refinedProduct_apply,map_add]
  have hz : (C.phi y.val).val ((j₁) i) ((j₁) j) = 0 := by
    by_contra hn
    have h := (y.property.1 _ _ hn).1
    exact h (((S.componentLevel a ha).support _).mpr (.inl ((S.componentLevel a ha).eigen _)))
  have he : E.lie x.val = (f₁) ((i₃) ((e₃).symm x)) := by
    have h := C.refinedLeviEquiv_apply V S hg a ha V' hf E R hR ((e₃).symm x)
    rw [LieEquiv.apply_symm_apply] at h
    exact (congrArg E.lie h).trans (E.lie.apply_symm_apply _)
  change E.lie x.val i j =
    (C.phi ((e₃).symm x).val).val _ _ + (C.phi y.val).val _ _
  rw [hz,add_zero,he]
  rfl

include ha hf in
theorem refined_compact_equal (ho : StrictAnti S.val)
    (ξ : Module.Dual ℂ D.h)
    (he : ξ + 2 • V'.leviRhoCompact = C.weight S.val - 2 • (Q'.rhoU.comp V'.includeCompact))
    (X : Q'.l) (hx : X.val ∈ P.k) (i j : Fin (p₀ + q₀))
    (hn : (C.phi X.val).val ((j₁) i) ((j₁) j) ≠ 0) :
    ξ ((a₀) i) = ξ ((a₀) j) := by
  have hi (k : Fin (p₀ + q₀)) : |S.unitaryGrade ((i₁) k)| = a :=
    (S.componentIndex_range a ha _).mp ⟨_,rfl⟩
  have hc := (centralizer_coordinates C.phi Q'.grading.val (fun k ↦ ((v₀) k : ℂ))
    (C.component_diagonal S a V' hf) X.val).mp ((OrthogonalCut.mem_levi Q' _).mp X.property)
  have ht := Complex.ofReal_injective ((commute_diagonal_iff _ _).mp hc _ _ hn)
  rw [S.axis_component_entry a ha,S.axis_component_entry a ha] at ht
  have hs : side ((j₁) i) = side ((j₁) j) := by
    by_contra h
    exact hn ((matrixTheta_eq_self_iff side _).mp (C.compact_fixed ⟨_,hx⟩) _ _ h)
  rw [S.componentAxis_fine a ha i,S.componentAxis_fine a ha j] at hs
  rw [componentAxes,componentAxes,C.refined_lowest V' S a hf ξ he _ (hi i),
    C.refined_lowest V' S a hf ξ he _ (hi j)]
  exact S.orientedLowest_same ho _ _ ht hs

end StarCoordinates

end ClassicalFPP.SectionEight
