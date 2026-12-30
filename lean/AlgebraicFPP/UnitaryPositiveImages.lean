import AlgebraicFPP.UnitaryStandardImages
import AlgebraicFPP.UnitaryZeroExponent
import AlgebraicFPP.SimpleSummandProjection

/-! Reduction of the quotient assertion to positive ordinary exponents. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}

/-- The standard-module assertion restricted to inducing parameters
having at least one strictly positive real exponent. -/
def PositiveStandardImages (C : UnitaryMatrixCoordinates F) : Prop :=
  ∀ {d : UnitaryBlockDatum p q} (hd : d.IsValid),
    (∃ k i, 0 < (d.block k).exponent i) →
    (∀ k, Antitone (fun i : Fin ((d.block k).topSize + (d.block k).bottomSize) ↦
      d.splitExponent ⟨k,i⟩)) →
    ∀ {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
      (Q : C.BlockInductionCoordinates d B D) (Z : Representations.{0} Q.leviPair),
      Q.IsPrincipalSeries Z → Nonempty (Q.LowestLineImages hd Z)

/-- At vanishing exponent, the compact integral and projection onto
a simple summand replace the standard-module assertion. -/
theorem PositiveStandardImages.cyclic (h : C.PositiveStandardImages) :
    C.CyclicBlockQuotients := by
  apply cyclic_of_lowest_images
  intro d hd B D _ _ _ _ Q Z hZ v hv
  by_cases hp : ∃ k i, 0 < (d.block k).exponent i
  · obtain ⟨S⟩ := h hd hp (d.split_antitone hd) Q Z hZ
    exact S.simple_map hv
  push Not at hp
  have he : ∀ k i, (d.block k).exponent i = 0 :=
    fun k i ↦ le_antisymm (hp k i) ((hd.1 k).2.2.2 i)
  have hzero : ∀ i, d.splitExponent i = 0 := by
    intro i
    simp [UnitaryBlockDatum.splitExponent,he]
  obtain ⟨Y,f,hY,hf⟩ := (Q.principal_semisimple_zero hzero Z hZ).simple_projection v hv.1
  exact ⟨Y,linearMap f,hY,Langlands.HarishChandra.GK.lie f,hf⟩

theorem PositiveStandardImages.langlands_maps (h : C.PositiveStandardImages) :
    C.BlockLanglandsMaps := CyclicBlockQuotients.langlands_maps (C := C) (PositiveStandardImages.cyclic h)

end UnitaryMatrixCoordinates

end ClassicalFPP
