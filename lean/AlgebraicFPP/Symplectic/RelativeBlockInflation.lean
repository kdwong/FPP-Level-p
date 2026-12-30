import AlgebraicFPP.Symplectic.RelativeBlockDeterminant

/-! Normalization by the determinant after restriction to a block parabolic. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour SectionTen RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

variable {A₀ B₀ g₀ l : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing g₀] [LieAlgebra ℂ g₀]
  [LieRing l] [LieAlgebra ℂ l] {P₀ : GKCoordinates A₀ g₀} [P₀.Presentation]
  {L : GKCoordinates B₀ l} [L.Presentation] {a : A₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)}
  {j : g ≃ₗ⁅ℂ⁆ g₀} {u : Identifies P₀ P a j} {N : RelativeNormalizedInductionData P₀ L}
  {Q : C.BlockInductionCoordinates d B D}

namespace RelativeCoordinates
variable (r : Q.RelativeCoordinates N u)

open Representations

private theorem shift_map (e : B₀ ≃ₐc[ℂ] B) (V : Type) [AddCommGroup V] [Module ℂ V]
    (z : B₀) :
    (e.toBialgHom.toCoalgHom.toLinearMap.lTensor V).comp (shift V z) =
      (shift V (e z)).comp (e.toBialgHom.toCoalgHom.toLinearMap.lTensor V) := by
  apply TensorProduct.ext'
  intro v b
  change v ⊗ₜ[ℂ] e (b * z) = v ⊗ₜ[ℂ] (e b * e z)
  rw [map_mul]

theorem normalized (hB : AlgebraicPointsSeparate B) (Z : Representations.{0} L) :
    Q.IsNormalizedInflation (r.on_levi.pull hB Z)
      (r.on_parabolic.pull hB (N.normalizedInflationFunctor.obj Z)) := by
  let T := restrictLieFunctor N.projection N.projection_inclusion N.projection_adjoint
  refine ⟨LinearEquiv.refl ℂ Z.V,?_,?_⟩
  · intro x v
    let y : Z.V := v
    change (pairCharacterTwist N.determinant (T.obj Z)).action (r.parabolic x) v =
      Z.action (r.levi (Q.projection x)) y +
        LinearMap.trace ℂ Q.radical (Q.radicalAction x) • y
    rw [pairCharacterTwist_action,← r.projection,r.radical_trace]
    unfold RelativeNormalizedInductionData.determinant
    rw [pairDeterminantCharacter_one_apply] <;> rfl
  · let b := r.subgroup.toBialgHom.toCoalgHom.toLinearMap
    rw [r.on_parabolic.coact,r.on_levi.coact]
    change ((b.lTensor Z.V).comp (pairCharacterTwist N.determinant (T.obj Z)).coact).comp
        LinearMap.id = (shift Z.V Q.determinantCharacter).comp ((b.lTensor Z.V).comp Z.coact)
    rw [LinearMap.comp_id,pairCharacterTwist_coact,r.determinant]
    dsimp only [T,b]
    rw [restrictLieFunctor_coact,← LinearMap.comp_assoc,← LinearMap.comp_assoc]
    exact congrArg (fun f ↦ f.comp Z.coact) (shift_map r.subgroup Z.V (N.determinant.value : B₀))

end RelativeCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
