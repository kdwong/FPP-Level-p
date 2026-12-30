import ClassicalFPP.SectionEightComponentEntries
import ClassicalFPP.SectionEightRefinedBlockOrder
import ClassicalFPP.SectionEightComponentRefinement
import ClassicalFPP.SectionEightComponentInducing
import AlgebraicFPP.GradedMatrixParabolic

/-! The fine parabolic on one component, in the original compact coordinates. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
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

local notation "j₀" => Sites.componentAxis S a
local notation "v" => DiagonalChamber.entry (Sites.componentGrade S a)

/-- The root-space definitions of the three subalgebras give the
ordinary block order, with zero radical on the complementary summand. -/
theorem component_parabolic
    (hf : V'.compactGrading = C.diagonalElement (S.componentGrade a))
    (ξ : Module.Dual ℂ D.h)
    (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (u : ℝ) {T : UnitarySignatureContext P' p₀ q₀} (E : UnitaryMatrixCoordinates T)
    {d : UnitaryBlockDatum p₀ q₀} (hd : d.IsValid)
    (hw : d.lowestWeight = C.componentWeight S a ξ u)
    (R : E.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D₀) :
    C.ComponentParabolic V S hg a ha E R Q' := by
  have h := C.component_diagonal S a V' hf
  have ho := S.refined_block_order a ha d hd (S.componentTrace a ha - u)
    (C.unitary_top_site V S hg a ha ξ he u d hw)
    (C.unitary_bottom_site V S hg a ha ξ he u d hw)
  have heq (i j) : (v) ((j₀) i) = (v) ((j₀) j) ↔ d.coordinateBlock i = d.coordinateBlock j := by
    simp only [le_antisymm_iff,← not_lt,ho]
  intro x y
  refine ⟨?_,?_,?_⟩
  · rw [Q'.parabolic_matrix_iff C.defining C.defining_injective (v) h,
      R.parabolic_entries,E.lie.apply_symm_apply]
    simpa only [sub_neg,ho,lt_self_iff_false,false_implies,and_true] using
      C.component_entries V S hg a ha (fun t ↦ t < 0) x y
  · rw [Q'.levi_matrix_iff C.defining C.defining_injective (v) h,
      R.levi_entries,E.lie.apply_symm_apply]
    simpa only [ne_eq,sub_eq_zero,heq,not_true_eq_false,false_implies,and_true] using
      C.component_entries V S hg a ha (fun t ↦ t ≠ 0) x y
  rw [Q'.nilradical_matrix_iff C.defining C.defining_injective (v) h,
    R.radical_entries,E.lie.apply_symm_apply]
  simpa only [sub_pos,ho,lt_self_iff_false,not_false_eq_true,true_implies] using
    C.component_entries V S hg a ha (fun t ↦ ¬ 0 < t) x y

end StarCoordinates

end ClassicalFPP.SectionEight
