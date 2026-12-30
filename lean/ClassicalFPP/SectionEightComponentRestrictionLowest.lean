import ClassicalFPP.SectionEightComponentLowest
import ClassicalFPP.SectionEightComponentMatrixCover
import ClassicalFPP.SectionEightOrdinaryPacket
import AlgebraicFPP.TranslatedTensorFactor
import AlgebraicFPP.UnitaryShiftTrace
import AlgebraicFPP.OrthogonalTensorFactors
import AlgebraicFPP.CoveredTensorIso

/-! The actual Levi restriction determines the lowest weight of each translated ordinary constituent. -/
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

include hD K hk p hr in
theorem lowest_of_component_map
    (Z : Representations.{0} Q.leviPair) (hi : Z.IsIrreducible) (hc : Z.IsHarishChandra)
    (θ : LeviCompactType F) (ξ : Module.Dual ℂ D.h) (hθ : V.IsLeviLowest Z θ ξ)
    (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (u : ℝ) {T : UnitarySignatureContext P' p₀ q₀} (E : UnitaryMatrixCoordinates T)
    (hE : E.HasStandardCompactTypes) (X : Representations.{0} P') (hX : X.IsIrreducible)
    (J : X.V →ₗ[ℂ] Z.V) (hJ : J ≠ 0)
    (hj : ∀ x v, J (X.action (E.lie.symm ((f₁) x)) v) + (-(u : ℂ) * ((f₁) x).trace) • J v =
      Z.action (C.componentInclusion (Q := Q) S a x) (J v)) :
    T.IsLowestOnModule X (C.componentWeight S a ξ u) := by
  let O := C.unitaryCut hD V S hg a
  obtain ⟨M,R₁,γ₁,k₁,N,R₂,γ₂,k₂,Y,W,L,hY,_,_,hl,ht,_,hσ,h₂⟩ :=
    O.tensor_decomposition K V.realAdjoint hk Z hi hc
  letI := R₁
  letI := R₂
  obtain ⟨π,hπ⟩ := C.component_cover hD V S hg a ha K hk p hr M ht γ₁ hσ E
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)) :=
    FiniteDimensional.of_injective M.inclusion.toLinearMap R₁.injective
  have hj₀ (x : L₀) : L.map.lie (x,0) = C.componentInclusion (Q := Q) S a x := by
    apply Subtype.ext
    rw [hl]
    exact add_zero _
  obtain ⟨χ,hχ,_,⟨e⟩⟩ := L.translated_factor π (generated_connected (U₁))
    X hX ((inCoordinates_simple R₁ Y).mp hY)
    (E.shiftTrace π u) (E.shiftTrace_skew π u) J hJ (by
      intro x v
      rw [E.shiftTrace_apply,hπ,hj₀]
      have hp : E.lie.symm ((f₁) x) = π.lie x := by rw [← hπ,E.lie.symm_apply_apply]
      rw [← hp]
      exact hj x v)
  exact C.component_lowest V S hg a ha k₁ k₂ (generated_connected (U₁))
    (generated_connected (U₂)) R₁.injective h₂
    (LieEquiv.refl : L₀ ≃ₗ⁅ℂ⁆ L₀) (LieEquiv.refl : L₂ ≃ₗ⁅ℂ⁆ L₂)
    E hE π χ u hπ (fun x ↦ by rw [hχ,E.shiftTrace_apply,hπ] <;> rfl)
    X (L.replaceFirst e) (by rw [L.replaceFirst_lie e]; exact hl)
    hi θ ξ hθ he _ rfl

end StarCoordinates

end ClassicalFPP.SectionEight
