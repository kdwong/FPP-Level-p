import ClassicalFPP.SectionEightComponentFirstQuotient
import AlgebraicFPP.UnitaryBlockSubquotient

/-! Tensoring the angular subquotient with the complementary summands. -/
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
local notation "L₃" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q') : 𝔤)
local notation "U₃" => CompactFactor.summandTangents Q' (StarCoordinates.phi C) (Π₁)
local notation "A₃" => CompactFactor.coordinate (U₃)
variable (hf : V'.compactGrading = C.diagonalElement (S.componentGrade a))
  {T : UnitarySignatureContext P' (Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)) (Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a)))} (E : UnitaryMatrixCoordinates T)
  {d : UnitaryBlockDatum (Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)) (Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a)))} (R : E.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D₀)
  (hR : C.ComponentParabolic V S hg a ha E R Q')
local notation "i₃" => LieSubalgebra.inclusion (StarCoordinates.refined_component_le C V S hg a V' hf)

open CategoryTheory

/-- The entire finer representation is obtained as a subquotient
after taking the tensor product with the complementary representation. -/
def ComponentPrincipalSubquotient {T : UnitarySignatureContext P' p₀ q₀}
    (E : UnitaryMatrixCoordinates T) {d : UnitaryBlockDatum p₀ q₀}
    (R : E.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D₀)
    (u : ℝ) (U : Representations.{0} Q'.leviPair) : Prop :=
  ∀ (N : GKCoordinates (ℂ ⊗[ℝ] A₂) (L₂)) [N.Presentation] (γ : PairConjugation N),
    (∀ t, (N.inclusion t).val = P.inclusion (coordinateTangentMap (restrict (U₂)) t)) →
    γ.coordinate = CoordinateConjugation.complexification (A₂) →
    (∀ x, (γ.lie x).val = complexificationConjugation g x.val) →
    R.BlockSubquotient N (fun x : L₀ ↦ E.lie.symm ((f₁) x))
      (fun x ↦ -(u : ℂ) * ((f₁) x).trace) (fun x y ↦ x.val + y.val) U

/-- The translated angular constituent on the chosen summand. -/
def ComponentFirstSubquotient (u : ℝ) (U : Representations.{0} Q'.leviPair) : Prop :=
  ∀ (M : GKCoordinates (ℂ ⊗[ℝ] A₃) (L₃)) [W : M.Presentation] (γ : PairConjugation M),
    (∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (restrict (U₃)) t)) →
    γ.coordinate = CoordinateConjugation.complexification (A₃) →
    (∀ x, (γ.lie x).val = complexificationConjugation g x.val) →
    ∀ (Y : HC.{0} W.pair), Simple Y →
      ∀ (J : (inCoordinates W Y).V →ₗ[ℂ] U.V), Function.Injective J →
      (∀ x v, J ((inCoordinates W Y).action x v) =
        U.action (C.componentInclusion (Q := Q') S a x) (J v)) →
      (∀ v : U.V, v ≠ 0 → ∃ f : U.V →ₗ[ℂ] (inCoordinates W Y).V, f v ≠ 0 ∧
        ∀ x w, f (U.action (C.componentInclusion (Q := Q') S a x) w) =
          (inCoordinates W Y).action x (f w)) →
      R.ShiftedPrincipalSubquotient (C.refinedLeviEquiv V S hg a ha V' hf E R hR)
        (fun x ↦ -(u : ℂ) * ((f₁) ((i₃) x)).trace) (inCoordinates W Y)

include hD K hk in
/-- No quotient hypothesis is required on the complementary factor. -/
theorem principal_subquotient_of_first (u : ℝ) (U : Representations.{0} Q'.leviPair)
    (hi : U.IsIrreducible) (hc : U.IsHarishChandra)
    (h : C.ComponentFirstSubquotient V S hg a ha V' hf E R hR u U) :
    C.ComponentPrincipalSubquotient V S hg a ha E R u U := by
  intro N R₂ γ₂ ht₂ hγ₂ hσ₂
  let O := C.componentCut S a V' hf hD
  obtain ⟨M,W,γ,Y,Z,L,ht,hγ,hσ,hY,hZ,hh,hL⟩ :=
    O.tensor_with_complement K V'.realAdjoint hk (L₂)
      (C.refined_complement V S hg a V' hf) N γ₂ ht₂ hγ₂ hσ₂ U hi hc
  letI := W
  obtain ⟨J,hJ,hj⟩ := L.first_factor_injection hZ.1
  have he (x : L₃) : L.map.lie (x,0) = C.componentInclusion (Q := Q') S a x := by
    apply Subtype.ext
    rw [hL]
    exact add_zero _
  have h₁ := h M γ ht hγ hσ Y hY J hJ (by
    intro x v
    rw [← he]
    exact hj x v) (by
      intro v hv
      obtain ⟨f,hf,hx⟩ := L.first_factor_separates v hv
      refine ⟨f,hf,fun x w ↦ ?_⟩
      rw [← he]
      exact hx x w)
  refine R.block_subquotient_of_first N L _ _ _ _ _ ?_ hh h₁
  intro x hx
  have hx' := (C.in_refined_levi V S hg a ha E R hR x).mpr hx
  let z : L₃ := ⟨x.val,hx'⟩
  refine ⟨z,Subtype.ext ?_,?_,fun y ↦ hL z y⟩
  · rw [C.refinedLeviEquiv_apply]
    rfl
  rfl

end StarCoordinates

end ClassicalFPP.SectionEight
