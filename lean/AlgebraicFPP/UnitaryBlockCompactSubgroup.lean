import AlgebraicFPP.UnitaryRealProduct
import AlgebraicFPP.Symplectic.UnitaryRealRestrictions

/-! The compact real form of the block diagonal subgroup. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate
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

open SectionSix ABPTV CompactMultiplicity SectionTen
open scoped Topology

/-- The real points of the compact inducing Levi are a closed
subgroup of the standard product of compact unitary groups. Their
regular functions separate the complex coordinate algebra. -/
theorem block_compact_subgroup :
    ∃ H : Subgroup (compactProduct p q).K, IsClosed (H : Set (compactProduct p q).K) ∧
      ∃ u : H →* WithConv (B →ₐ[ℂ] ℂ), (∀ b, Continuous fun k ↦ (u k).ofConv b) ∧
        SeparatingPointFamily (fun k ↦ (u k).ofConv) ∧ ∀ k, Q.realLevi.point (u k) = u k := by
  let K := compactProduct p q
  let φ := C.compact.coordinateChange (compactUnitaryFactorCoordinates p q)
  let r := Q.restriction.comp φ.symm.toBialgHom
  have hr : ∀ x, Q.realLevi.equiv (r x) =
      r ((CoordinateConjugation.complexification (CompactUnitaryFactorAlgebra p q)).equiv x) := by
    intro x
    obtain ⟨y,rfl⟩ := φ.surjective x
    change Q.realLevi.equiv (Q.restriction (φ.symm (φ y))) =
      Q.restriction (φ.symm ((CoordinateConjugation.complexification
        (CompactUnitaryFactorAlgebra p q)).equiv (φ y)))
    rw [φ.symm_apply_apply,Q.realLevi_apply,C.real_product_change y,φ.symm_apply_apply]
  have hs : Function.Surjective r := by
    intro b
    obtain ⟨x,rfl⟩ := Q.restriction_surjective b
    exact ⟨φ x,congrArg Q.restriction (φ.symm_apply_apply _)⟩
  obtain ⟨H,hH,u,hc,hsep,hf,_⟩ := closed_real_subgroup
    (CoordinateConjugation.complexification (CompactUnitaryFactorAlgebra p q)) Q.realLevi
    K.complexPoints K.regular K.separating
    (fun k ↦ complexificationConjugation_fixed_realPoint (K.point k).ofConv)
    K.complexPoints_onto r hr hs Q.leviPairPresentation.separates
  exact ⟨H,hH,u,hc,hsep,hf⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
