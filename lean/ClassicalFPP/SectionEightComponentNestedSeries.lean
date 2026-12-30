import ClassicalFPP.SectionEightComponentRefinement
import AlgebraicFPP.UnitaryLeviSeries
import AlgebraicFPP.OrthogonalFixedTensor
import AlgebraicFPP.HCObject

/-! The ordinary induction series of a translated summand in the star Levi. -/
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

include hD K hk p hr V' in
/-- A constituent of the relative induction restricts, after removing
the common trace differential, to the indicated ordinary unitary series. -/
theorem series_of_component_map
    (Z : Representations.{0} Q.leviPair) (hi : Z.IsIrreducible) (hc : Z.IsHarishChandra)
    (U : Representations.{0} Q'.leviPair)
    (hs : Representations.IsSubquotient Z
      ((N₀.relative.rightInductionFunctor Q.levi_preservesBracket N₀.relative.degree).obj U))
    (u : ℝ) {T : UnitarySignatureContext P' p₀ q₀} (E : UnitaryMatrixCoordinates T)
    {d : UnitaryBlockDatum p₀ q₀} (hd : d.IsValid)
    (R : E.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D₀)
    (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    (hR : C.ComponentParabolic V S hg a ha E R Q')
    (hU : C.ComponentPrincipalQuotient V S hg a ha E R u U)
    (X : Representations.{0} P') (hX : X.IsIrreducible)
    (J : X.V →ₗ[ℂ] Z.V) (hJ : J ≠ 0)
    (hj : ∀ x v, J (X.action (E.lie.symm ((f₁) x)) v) + (-(u : ℂ) * ((f₁) x).trace) • J v =
      Z.action (C.componentInclusion (Q := Q) S a x) (J v)) :
    E.InInducedSeries d X := by
  let O := C.unitaryCut hD V S hg a
  obtain ⟨M,R₁,γ₁,ht,hγ,hσ⟩ := O.factor K V.realAdjoint hk
  obtain ⟨N,R₂,γ₂,ht₂,hγ₂,hσ₂⟩ := O.complement.factor K V.realAdjoint hk
  letI := R₁
  letI := R₂
  obtain ⟨Y,W,L,hY,hw,_,hl⟩ := O.tensor_on_factors K V.realAdjoint hk
    M γ₁ N γ₂ ht hγ hσ ht₂ hγ₂ hσ₂ Z hi hc
  obtain ⟨π,hπ⟩ := C.component_cover hD V S hg a ha K hk p hr M ht γ₁ hσ E
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)) :=
    FiniteDimensional.of_injective M.inclusion.toLinearMap R₁.injective
  have hπ' (x) : E.lie.symm ((f₁) x) = π.lie x := by rw [← hπ,E.lie.symm_apply_apply]
  have hj₀ (x : L₀) : L.map.lie (x,0) = C.componentInclusion (Q := Q) S a x := by
    apply Subtype.ext
    rw [hl]
    exact add_zero _
  obtain ⟨χ,hχ,_,⟨e⟩⟩ := L.translated_factor π (generated_connected (U₁))
    X hX ((inCoordinates_simple R₁ Y).mp hY)
    (E.shiftTrace π u) (E.shiftTrace_skew π u) J hJ (by
      intro x v
      rw [E.shiftTrace_apply,hπ,hj₀,← hπ']
      exact hj x v)
  letI := CompactFactor.finite_type (U₁)
  letI := CompactFactor.finite_type (U₂)
  refine R.first_of_levi_cover N N₀ π V' V (CompactFactor.compact K (U₁)) (CompactFactor.compact K (U₂))
    (Q'.compactLevi_connected hk) hB (generated_connected (U₂)) (generated_connected (U₁))
    hγ χ (L.replaceFirst e) ?_ ?_ ?_ hd hX hw.1 ?_ hi hs
  · intro x y
    rw [L.replaceFirst_lie e,hl,← hπ']
    exact (hR x y).1
  · intro x y
    rw [L.replaceFirst_lie e,hl,← hπ']
    exact (hR x y).2.1
  · intro x y
    rw [L.replaceFirst_lie e,hl,← hπ']
    exact (hR x y).2.2
  · have h₁ : (fun x : L₀ ↦ E.lie.symm ((f₁) x)) = π.lie := funext hπ'
    have h₂ : (fun x : L₀ ↦ -(u : ℂ) * ((f₁) x).trace) = χ.differential := by
      funext x
      rw [hχ,E.shiftTrace_apply,hπ]
    have h := hU N γ₂ ht₂ hγ₂ hσ₂
    rw [h₁,h₂] at h
    rw [L.replaceFirst_lie e]
    simpa only [hl] using h

end StarCoordinates

end ClassicalFPP.SectionEight
