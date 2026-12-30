import AlgebraicFPP.UnitaryAngularFactor
import AlgebraicFPP.FibreDecomposition

/-! The labelled summands commute and exhaust the unitary inducing algebra. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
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

open ABPTV.CompactCharacter UnitarySection
variable (σ : d.SplitSlot ≃ (Fin p ⊕ Fin q))
  (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1)
  (u : ℝ) (k : Fin d.length)

theorem angularFactor_orthogonal (i j : Fin d.length) (hne : i ≠ j) :
    (Q.angularFactor σ hs u i).Orthogonal (Q.angularFactor σ hs u j) := by
  intro X Y
  have h : (i.val : ℝ) ≠ (j.val : ℝ) :=
    fun he ↦ hne (Fin.ext (Nat.cast_injective (R := ℝ) he))
  exact Q.blockRealization.distinct_commute (blockAxes σ i hs) (blockAxes σ j hs) h X Y

theorem angularFactor_span (X : Q.levi) :
    ∃ a : ∀ i, (Q.angularFactor σ hs u i).g, ∑ i, (Q.angularFactor σ hs u i).incl (a i) = X := by
  refine ⟨fun i ↦ Q.blockRealization.project (blockAxes σ i hs) X,?_⟩
  exact Q.blockRealization.sum_inclusion (κ := Fin d.length)
    (a := fun i ↦ (i.val : ℝ))
    (T := fun i ↦ Fin ((d.block i).topSize + (d.block i).bottomSize))
    (fun i ↦ blockAxes σ i hs)
    (fun _ _ h ↦ Fin.ext (Nat.cast_injective (R := ℝ) h))
    (fun i ↦ ⟨d.coordinateBlock i,rfl⟩) X

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
