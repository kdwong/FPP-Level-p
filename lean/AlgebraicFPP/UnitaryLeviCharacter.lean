import AlgebraicFPP.UnitaryBlockFibre
import ClassicalFPP.MatrixLowerCartanProjection
import ClassicalFPP.SectionFourMatrixShiftedCharacter
import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner

/-! The labelled infinitesimal character on a unitary Levi. -/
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

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Infinitesimal character on each general linear summand of the
inducing Levi. The enumeration may permute the axes of a summand.
The real number u is the common determinant translation. -/
def HasBlockCharacter (u : ℝ) (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ (σ : d.SplitSlot ≃ (Fin p ⊕ Fin q))
    (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1), ∀ k : Fin d.length,
    let n := (d.block k).topSize + (d.block k).bottomSize
    HasInfinitesimalCharacter (ρ.comp (Q.blockInclusion σ k hs))
      (matrixShiftedCartanCharacter n (lowerCartanProjection n)
        (fun i ↦ (d.leviContent k : ℂ) + (d.splitExponent ⟨k,i⟩ : ℂ) - (u : ℂ)))

theorem block_character_of_injection {u : ℝ}
    {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V} {ρ' : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ W}
    (J : V →ₗ[ℂ] W) (hi : Function.Injective J)
    (hj : ∀ x v, J (ρ x v) = ρ' x (J v)) (h : Q.HasBlockCharacter u ρ') :
    Q.HasBlockCharacter u ρ := by
  obtain ⟨σ,hs,hχ⟩ := h
  refine ⟨σ,hs,fun k ↦ ?_⟩
  let f := Q.blockInclusion σ k hs
  have he (x v) : J ((ρ.comp f) x v) = (ρ'.comp f) x (J v) := hj (f x) v
  dsimp only
  intro z v
  apply hi
  rw [SectionThree.intertwines_enveloping_lift (ρ.comp f) (ρ'.comp f) J he,
    hχ k z (J v),map_smul]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
