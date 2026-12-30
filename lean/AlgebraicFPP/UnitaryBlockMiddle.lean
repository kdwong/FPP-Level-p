import AlgebraicFPP.UnitaryBlockExact
import AlgebraicFPP.InductionStageMiddle

/-! Exactness of degree-S block induction at the middle term. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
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

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q


theorem block_exact_middle (S : ShortComplex (Representations.{0} Q.leviPair))
    (hS : S.ShortExact) :
    ∃ (f : Q.induceBlock S.X₁ ⟶ Q.induceBlock S.X₂)
      (g' : Q.induceBlock S.X₂ ⟶ Q.induceBlock S.X₃),
      (linearMap f).range = (linearMap g').ker := by
  letI : Q.inflateBlock.PreservesZeroMorphisms := ⟨fun _ _ ↦ Representations.hom_ext rfl⟩
  let S' := S.map Q.inflateBlock
  have hS' : S'.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (shortComplex_exact_iff_range S').mpr ((shortComplex_exact_iff_range S).mp hS.exact)
    · letI : Mono S.f := hS.mono_f
      exact mono_of_injective S'.f (injective_of_mono S.f)
    · letI : Epi S.g := hS.epi_g
      exact epi_of_surjective S'.g (surjective_of_epi S.g)
  exact Q.stage.exact_middle S' hS' d.inductionDegree

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
