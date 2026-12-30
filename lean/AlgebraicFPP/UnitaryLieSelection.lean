import AlgebraicFPP.UnitaryLieComparison
import AlgebraicFPP.UnitaryShiftTrace
import AlgebraicFPP.InfinitesimalTranslation
import AlgebraicFPP.UnitaryCoverSelection

/-! A Lie comparison with the unitary constituent determines the compact character translation and the required isomorphism on a connected covering. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation]
  {p q : ℕ} {F : UnitarySignatureContext P p q} {γ : PairConjugation Q}

namespace UnitaryMatrixCoordinates
variable (C : UnitaryMatrixCoordinates F)
  (f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q) (u : ℝ) (d : UnitaryBlockDatum p q)
  (Y : Representations.{0} Q)

theorem selection_of_lie_comparison (hY : Y.IsIrreducible)
    (hd : d.IsValid) (std : C.IsStandard) (inputs : F.ChainSigns)
    (hm : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce
      (F.representation d).coaction)
    (L : PairCover F.conjugation γ) (he : ∀ x, C.lie (L.lie x) = f x)
    (hc : ∀ a : ℂ ⊗[ℝ] B, a*a = a → a = 0 ∨ a = 1)
    (pts : SectionFive.CompactRealization γ) (ht : C.HasLieComparison f u d Y) :
    UnitaryFactorSelection γ f u d hd Y := by
  haveI : FiniteDimensional ℂ h :=
    FiniteDimensional.of_injective f.toLinearMap f.injective
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)) :=
    FiniteDimensional.of_injective Q.inclusion.toLinearMap
      (inferInstance : Q.Presentation).injective
  obtain ⟨T,hT,ht⟩ := ht
  have hj (x : h) : C.lie.symm (f x) = L.lie x := by
    rw [← he,C.lie.symm_apply_apply]
  have htr (x : h) : C.shiftTrace L u x = -(u : ℂ) * (f x).trace := by
    rw [shiftTrace_apply,he]
  obtain ⟨χ,hχ,hunit,hi⟩ := CompactFactor.translation_of_lie_map hc γ
    (C.shiftTrace L u) (C.shiftTrace_skew L u) (L.pull (F.representation d)) Y
    (L.pull_simple _ (F.irreducible d hd)) hY T hT (by
      intro x v
      have hv := ht x v
      rw [hj] at hv
      rw [htr]
      exact hv)
  exact F.selection_on_cover L χ C std inputs pts hunit f he u
    (fun x ↦ by rw [hχ,htr]) d hd hm Y hi

end UnitaryMatrixCoordinates

end ClassicalFPP
