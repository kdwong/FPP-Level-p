import ClassicalFPP.SectionEightRefinedCut
import ClassicalFPP.SectionEightComponentRefinement

/-! The finer centralizer on the chosen pair of levels. -/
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

include hR in
theorem in_refined_levi (x : L₀) :
    x.val ∈ (L₃) ↔ E.lie.symm ((f₁) x) ∈ R.levi := by
  have h := (hR x 0).2.1
  rw [show (0 : L₂).val = (0 : 𝔤) by rfl,add_zero,OrthogonalCut.mem_levi] at h
  exact ⟨fun hx ↦ h.mp hx.2,fun hx ↦ ⟨x.property.1,h.mpr hx⟩⟩

/-- The restriction to the supported summand identifies the finer
centralizer with the block diagonal Lie algebra of the unitary Levi. -/
def refinedLeviEquiv : (L₃) ≃ₗ⁅ℂ⁆ R.levi := by
  let e := (f₁).trans E.lie.symm
  let f := e.toLieHom.comp (i₃)
  have he (x : L₀) : x.val ∈ (L₃) ↔ e x ∈ R.levi :=
    C.in_refined_levi V S hg a ha E R hR x
  let m : (L₃) →ₗ⁅ℂ⁆ R.levi :=
    { toFun x := ⟨f x,(he ((i₃) x)).mp x.property⟩
      map_add' x y := Subtype.ext (map_add f x y)
      map_smul' c x := Subtype.ext (map_smul f c x)
      map_lie' {x y} := Subtype.ext (f.map_lie x y) }
  apply LieEquiv.ofBijective m
  constructor
  · intro x y hxy
    have h : (i₃) x = (i₃) y := e.injective (congrArg Subtype.val hxy)
    exact Subtype.ext (congrArg (fun z : L₀ ↦ z.val) h)
  intro y
  let x := e.symm y.val
  have hx : e x = y.val := e.apply_symm_apply _
  have hm : x.val ∈ (L₃) := (he x).mpr (hx.symm ▸ y.property)
  refine ⟨⟨x.val,hm⟩,Subtype.ext ?_⟩
  exact hx

theorem refinedLeviEquiv_apply (x : L₃) :
    (C.refinedLeviEquiv V S hg a ha V' hf E R hR x).val = E.lie.symm ((f₁) ((i₃) x)) := rfl

end StarCoordinates

end ClassicalFPP.SectionEight
