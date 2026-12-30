import ClassicalFPP.SectionFourNormalizedStagesInput
import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.ParabolicConjugation
import ClassicalFPP.ParabolicLeviReductive

/-! A graded direct summand of the Levi at a coarser grading. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ B₀ B B₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁]
  [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P B₀} [R.ambientPair.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
variable {I A l : Type} [CommRing I] [HopfAlgebra ℝ I]
  [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} [S.Presentation]
  {N : NestedNormalizedParabolicData R Q}
  {U : ProperThetaStableParabolic P₁ B₁} [U.ambientPair.Presentation]
open RationalComodule SectionTen
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "H" => ℂ ⊗[ℝ] g₁
local notation "C" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A)
local notation "PP" => productPairCoordinates P₁.pairCoordinates S

/-- Let the finer grading be the sum of the coarser grading and a
grading on the first ideal of its centralizer. There is no assumption
on the parabolic subalgebra or the projection inside that centralizer. -/
structure GradedSummand (R : ProperThetaStableParabolic P B₀)
    (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (U : ProperThetaStableParabolic P₁ B₁)
    (S : GKCoordinates (ℂ ⊗[ℝ] A) l) [S.Presentation] where
  group : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A))
  lie : ((ℂ ⊗[ℝ] g₁) × l) ≃ₗ⁅ℂ⁆ Q.l
  full : Identifies (A := B) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A))
    (g := Q.l) (h := (ℂ ⊗[ℝ] g₁) × l) Q.leviPair
    (productPairCoordinates (A₁ := A₁) (A₂ := A) P₁.pairCoordinates S) group lie
  difference : (lie (U.grading.val,0)).val = R.grading.val - Q.grading.val

namespace GradedSummand
variable (d : GradedSummand R Q U S)

/-- The full Lie map into the ambient Lie algebra. -/
def incl : ((H) × l) →ₗ⁅ℂ⁆ (G) := Q.l.incl.comp d.lie.toLieHom

theorem incl_injective : Function.Injective d.incl :=
  Subtype.val_injective.comp d.lie.injective

theorem ad (x : H) (y : l) :
    ⁅R.grading.val,d.incl (x,y)⁆ = d.incl (⁅U.grading.val,x⁆,0) := by
  have hz : ⁅Q.grading.val,d.incl (x,y)⁆ = 0 :=
    Q.grading_centralizes_levi (d.lie (x,y))
  have ht : ⁅d.incl (U.grading.val,0),d.incl (x,y)⁆ =
      d.incl (⁅U.grading.val,x⁆,0) := by
    rw [← LieHom.map_lie]
    exact congrArg d.incl (Prod.ext rfl (zero_lie y))
  have he : d.incl (U.grading.val,0) = R.grading.val - Q.grading.val := d.difference
  rwa [he,sub_lie,hz,sub_zero] at ht

theorem levi_iff (x : H) (y : l) : d.incl (x,y) ∈ R.l ↔ x ∈ U.l := by
  rw [R.mem_levi_iff_grading_lie_eq_zero,U.mem_levi_iff_grading_lie_eq_zero,d.ad]
  constructor
  · intro h
    exact congrArg Prod.fst (d.incl_injective (h.trans (map_zero d.incl).symm))
  · intro h
    rw [h]
    exact map_zero d.incl

theorem maps_part (s : Set ℂ) (x : H) (hx : x ∈ U.gradingPart s) :
    d.incl (x,0) ∈ R.gradingPart s := by
  let f := d.incl.toLinearMap.comp (LinearMap.inl ℂ (H) l)
  have hm : U.gradingPart s ≤ (R.gradingPart s).comap f := by
    refine iSup_le fun z ↦ iSup_le fun hz y hy ↦ ?_
    change d.incl (y,0) ∈ R.gradingPart s
    apply (le_iSup_of_le z (le_iSup_of_le hz le_rfl) :
      R.gradingAction.eigenspace z ≤ R.gradingPart s)
    have e : ⁅U.grading.val,y⁆ = z • y := Module.End.mem_eigenspace_iff.mp hy
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅R.grading.val,d.incl (y,0)⁆ = z • d.incl (y,0)
    rw [d.ad,e,← map_smul]
    exact congrArg d.incl (Prod.ext rfl (smul_zero z).symm)
  exact hm hx

theorem radical (x : H) (hx : x ∈ U.u) : d.incl (x,0) ∈ R.u := by
  change x ∈ U.u.toSubmodule at hx
  change _ ∈ R.u.toSubmodule
  rw [U.radical_eq_gradingPart] at hx
  rw [R.radical_eq_gradingPart]
  exact d.maps_part _ x hx

theorem opposite (x : H) (hx : x ∈ U.oppositeRadical) :
    d.incl (x,0) ∈ R.oppositeRadical := by
  change x ∈ U.oppositeRadical.toSubmodule at hx
  change _ ∈ R.oppositeRadical.toSubmodule
  rw [U.oppositeRadical_eq_gradingPart] at hx
  rw [R.oppositeRadical_eq_gradingPart]
  exact d.maps_part _ x hx

end GradedSummand
end ClassicalFPP.SectionFour
