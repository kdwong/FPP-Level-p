import AlgebraicFPP.UnitaryCompactCoordinates
import AlgebraicFPP.RationalWeightedTrace
import AlgebraicFPP.UnitaryAngularIntegrality

/-! The angular character of the full compact block Levi. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- The prescribed scalar angular weight on each definite row
integrates to a rational character of the compact block Levi. -/
theorem angular_character (hd : d.IsValid) :
    ∃ c : GroupLike ℂ B, ∀ T : AlgebraicGroupLieAlgebra ℂ B,
      tangentFunctional B T (c : B) =
        d.angularTrace 0 (C.lie (Q.leviPair.inclusion T).val) := by
  choose a ha using d.angular_integral hd
  let m (i : Fin (p+q)) := a (finSumFinEquiv.symm i)
  have hs (i j : Fin (p+q)) (h : m i ≠ m j) : Q.definingMatrix i j = 0 := by
    apply Q.defining_support
    rw [ha,ha]
    exact fun he ↦ h (Int.cast_injective (α := ℝ) he)
  obtain ⟨c,hc⟩ := exists_trace_character Q.leviPairPresentation.separates
    Q.definingMatrix Q.defining_one Q.defining_mul m hs
  refine ⟨c,fun T ↦ ?_⟩
  rw [hc,← Q.defining_tangent]
  simp [UnitaryBlockDatum.angularTrace,PolarRestriction.weightedTrace,ha,m]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
