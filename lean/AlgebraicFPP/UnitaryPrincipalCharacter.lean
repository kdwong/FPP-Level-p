import AlgebraicFPP.UnitaryMatchedAxes
import AlgebraicFPP.UnitarySplitCharacter
import AlgebraicFPP.UnitaryBlockReindex

/-! The labelled infinitesimal character of every translated principal quotient. -/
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

/-- The principal series itself has the prescribed central character
on each labelled summand. Conjugation from the reversed split basis
back to the defining axes acts trivially on the enveloping center. -/
theorem translated_character (u : ℝ) (Z : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z) :
    Q.HasBlockCharacter u (Q.translated u Z) := by
  obtain ⟨σ,hs⟩ := Q.exists_block_axes
  refine ⟨σ,hs,fun k ↦ ?_⟩
  let n := (d.block k).topSize + (d.block k).bottomSize
  let s := Q.changeBlockBasis k σ hs
  let g₀ := conjugateBasis s
  let χ := matrixShiftedCartanCharacter n (lowerCartanProjection n) (principalRow d k u)
  have h := (Q.split_character k σ hs u Z hZ).comp_lieEquiv g₀
  have hχ : χ.comp (envelopingCenterMapOfLieEquiv g₀) = χ := by
    ext z
    apply congrArg χ
    apply Subtype.ext
    exact matrixInner_envelopingCenter_fixed n s⁻¹ g₀.toLieHom
      (fun X ↦ by
        rw [inv_inv,Matrix.GeneralLinearGroup.coe_inv]
        rfl) z
  have he : ((Q.translated u Z).comp (Q.splitInclusion k σ hs)).comp g₀.toLieHom =
      (Q.translated u Z).comp (Q.blockInclusion σ k hs) := by
    apply LieHom.ext
    intro X
    change Q.translated u Z (Q.blockInclusion σ k hs (g₀.symm (g₀ X))) = _
    rw [g₀.symm_apply_apply]
    rfl
  rw [he] at h
  change HasInfinitesimalCharacter ((Q.translated u Z).comp (Q.blockInclusion σ k hs)) χ
  rw [← hχ]
  exact h

theorem quotient_character {V : Type} [AddCommGroup V] [Module ℂ V]
    (u : ℝ) (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z)
    (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) (π : Z.V →ₗ[ℂ] V) (hπ : Function.Surjective π)
    (he : ∀ x y, π (Z.action x y) + (-(u : ℂ) * (C.lie x.val).trace) • π y = ρ x (π y)) :
    Q.HasBlockCharacter u ρ := by
  obtain ⟨σ,hs,hχ⟩ := Q.translated_character u Z hZ
  refine ⟨σ,hs,fun k ↦ ?_⟩
  let a := Q.blockInclusion σ k hs
  have ht (x v) : π (((Q.translated u Z).comp a) x v) = (ρ.comp a) x (π v) := by
    rw [LieHom.comp_apply,Q.translated_apply,map_add,map_smul,he]
    rfl
  dsimp only
  intro z v
  obtain ⟨y,rfl⟩ := hπ v
  rw [← SectionThree.intertwines_enveloping_lift ((Q.translated u Z).comp a)
    (ρ.comp a) π ht,hχ k z y,map_smul]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
