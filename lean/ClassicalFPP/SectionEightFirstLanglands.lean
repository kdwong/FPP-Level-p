import ClassicalFPP.SectionEightComponentFirstQuotient
import ClassicalFPP.SectionEightRefinedBlockCharacter
import ClassicalFPP.SectionEightRefinedAngularLine
import AlgebraicFPP.UnitaryLanglandsQuotient

/-! The unitary Langlands assertion on the refined component. -/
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

theorem refined_inclusion (x : R.levi) :
    (L) x = C.componentInclusion (Q := Q') S a ((e₃).symm x) := by
  apply Subtype.ext
  change ((J) (x,0)).val = _
  rw [C.refinedProduct_apply]
  exact add_zero _

include hD in
/-- The ordinary principal series question depends only on the
unitary blocks of the selected summand, with their scalar compact
character and their individually labelled infinitesimal characters. -/
theorem first_of_langlands (hm : E.BlockLanglandsMaps) (ho : StrictAnti S.val)
    (ξ : Module.Dual ℂ D.h)
    (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (u : ℝ) (hd : d.IsValid) (hw : d.lowestWeight = C.componentWeight S a ξ u)
    (U : Representations.{0} Q'.leviPair) (τ : LeviCompactType F')
    (ζ : Module.Dual ℂ D.h) (hτ : V'.IsLeviLowest U τ ζ)
    (he' : ζ + 2 • V'.leviRhoCompact = C.weight S.val - 2 • (Q'.rhoU.comp V'.includeCompact))
    (φ : Module.Dual ℂ Q'.C.h) (hχ : Q'.HasLeviInfinitesimalCharacter U φ)
    (h : d.InducingCharacter u (fun j ↦
      (C.fineBasis V' S).dualBasis.repr φ (S.componentIndex a j))) :
    C.ComponentFirstQuotient V S hg a ha V' hf E R hR u U := by
  intro M W γ _ _ _ Y hY f hi hj hp
  letI := W
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₃)) :=
    FiniteDimensional.of_injective M.inclusion.toLinearMap W.injective
  have heq : (fun x : L₃ ↦ -(u : ℂ) * ((f₁) ((i₃) x)).trace) =
      (fun x : L₃ ↦ -(u : ℂ) * (E.lie ((e₃) x).val).trace) := by
    funext x
    rw [C.refinedLeviEquiv_apply,E.lie.apply_symm_apply]
  rw [heq]
  refine hm.quotient R hd u (e₃) (inCoordinates W Y) (generated_connected (U₃))
    ((inCoordinates_simple W Y).mp hY) ?_ ?_
  · have ha' := C.refined_angular_line V S hg a ha hD V' hf E R hR ho ξ he u hd hw
      U τ ζ hτ he' φ h
    refine R.angular_line_of_projections ?_ ha'
    intro v hv
    obtain ⟨p,hp₁,hp₂⟩ := hp v hv
    refine ⟨p,hp₁,fun x w ↦ ?_⟩
    change p (U.action ((L) x) w) = _
    rw [C.refined_inclusion]
    exact hp₂ _ w
  have hχ' := C.refined_block_character V S hg a ha hD V' hf E R hR U φ hχ u h
  refine R.block_character_of_injection f hi ?_ hχ'
  intro x v
  change _ = U.action ((L) x) (f v)
  rw [C.refined_inclusion]
  exact hj _ v

end StarCoordinates

end ClassicalFPP.SectionEight
