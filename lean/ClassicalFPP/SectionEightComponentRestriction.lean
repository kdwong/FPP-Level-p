import ClassicalFPP.SectionEightComponentCharacter
import ClassicalFPP.SectionEightComponentMatrixCover
import ClassicalFPP.SectionEightOrdinaryPacket
import AlgebraicFPP.OrthogonalTensorFactors
import AlgebraicFPP.CoverOrdinaryRestriction
import AlgebraicFPP.HCObject

/-! An ordinary Harish-Chandra summand of a positive component of the star Levi. -/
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
/-- Existence of a simple ordinary Harish-Chandra summand in the restriction, after the common trace shift. -/
theorem exists_component_map
    (Z : Representations.{0} Q.leviPair) (hi : Z.IsIrreducible) (hc : Z.IsHarishChandra)
    (θ : LeviCompactType F) (ξ : Module.Dual ℂ D.h) (hθ : V.IsLeviLowest Z θ ξ)
    (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (u : ℝ) {T : UnitarySignatureContext P' p₀ q₀} (E : UnitaryMatrixCoordinates T)
    (hE : E.HasStandardCompactTypes) (w : UnitaryWeight p₀ q₀)
    (hw : w = C.componentWeight S a ξ u) (hdom : w.IsDominantIntegral) :
    ∃ X : Representations.{0} P', X.IsIrreducible ∧ X.IsHarishChandra ∧
      ∃ J : X.V →ₗ[ℂ] Z.V, J ≠ 0 ∧ ∀ x v,
        J (X.action (E.lie.symm ((f₁) x)) v) + (-(u : ℂ) * ((f₁) x).trace) • J v =
          Z.action (C.componentInclusion (Q := Q) S a x) (J v) := by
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
  obtain ⟨χ,hχ,_,ho⟩ := C.component_character V S hg a ha L k₁ k₂
    (generated_connected (U₁)) (generated_connected (U₂)) R₁.injective h₂
    (LieEquiv.refl : L₀ ≃ₗ⁅ℂ⁆ L₀) (LieEquiv.refl : L₂ ≃ₗ⁅ℂ⁆ L₂) hl
    θ ξ hθ.1 hθ.2.1 he u w hw hdom E hE π hπ
  obtain ⟨X,hX,hh,J,hJ,hj⟩ := L.first_ordinary π (generated_connected (U₁)) χ
    (T.compactType w hdom) ho ((inCoordinates_simple R₁ Y).mp hY) (inCoordinates_hc R₁ Y) hi.1
  refine ⟨X,hX,hh,J,hJ,?_⟩
  intro x v
  have hx := hj x v
  rw [hχ,E.shiftTrace_apply,hπ,hj₀] at hx
  have h : E.lie.symm ((f₁) x) = π.lie x := by rw [← hπ,E.lie.symm_apply_apply]
  rw [h]
  exact hx

end StarCoordinates

end ClassicalFPP.SectionEight
