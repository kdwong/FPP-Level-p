import ClassicalFPP.SectionEightRefinedProduct
import AlgebraicFPP.MatrixSummandCharacter
import AlgebraicFPP.UnitaryLeviCharacter
import AlgebraicFPP.UnitaryInducingCharacter

/-! The labelled central character of each ordinary unitary block. -/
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

open UnitaryMatrixCoordinates.BlockInductionCoordinates
local notation "L" => (J).toLieHom.comp (LieHom.inl ℂ R.levi (L₄))

/-- The character of the intermediate inducing module restricts to the
individual matrix factors in the prescribed order, before taking the
ordinary principal series quotient. -/
theorem refined_block_character
    (U : Representations.{0} Q'.leviPair) (φ : Module.Dual ℂ Q'.C.h)
    (hχ : Q'.HasLeviInfinitesimalCharacter U φ) (u : ℝ)
    (h : d.InducingCharacter u (fun j ↦
      (C.fineBasis V' S).dualBasis.repr φ (S.componentIndex a j))) :
    R.HasBlockCharacter u (U.action.comp (L)) := by
  letI := C.full_abelian V'
  obtain ⟨σ,hs,hσ⟩ := h
  refine ⟨σ,hs,fun k ↦ ?_⟩
  let b := blockAxes σ k hs
  have ht := R.blockRealization.summand_character V' (J) (a₀)
    (C.refined_axis V S hg a ha hD V' hf E R hR) b U φ hχ
  have hw (i : Fin ((d.block k).topSize + (d.block k).bottomSize)) :
      φ (V'.includeCompact ((a₀) (b i).val)) =
        (d.leviContent k : ℂ) + (d.splitExponent ⟨k,i⟩ : ℂ) - (u : ℂ) := by
    have h' := hσ ⟨k,i⟩
    dsimp only at h'
    rw [Module.Basis.dualBasis_repr,C.fineBasis_apply] at h'
    change φ (V'.includeCompact (C.fineCompact S
      (S.componentIndex a (finSumFinEquiv.symm (finSumFinEquiv (σ ⟨k,i⟩)))))) = _
    rw [Equiv.symm_apply_apply]
    exact h'
  simp only [hw] at ht
  exact ht

end StarCoordinates

end ClassicalFPP.SectionEight
