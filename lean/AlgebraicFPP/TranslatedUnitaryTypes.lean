import AlgebraicFPP.UnitaryOccurrenceLabel
import AlgebraicFPP.CoveringDescent
import AlgebraicFPP.CoveringCompactHighest

/-! Correspondence of all compact types in a translated representation of a connected unitary cover. -/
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

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) l} [Q.Presentation]
  {p q : ℕ} {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
  {γ : PairConjugation Q} (L : PairCover F.conjugation γ)
  (χ : PairCharacter Q)
local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B

namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable (f : l ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
  (hf : ∀ x, C.lie (L.lie x) = f x) (u : ℝ)
  (ht : ∀ x, χ.differential x = -(u : ℂ) * (f x).trace)
  (hc : C.HasStandardCompactTypes)

include hf ht hc in
theorem translated_label (X : Representations.{0} P) (τ : CompactType B)
    (ho : τ.Occurs (L.shifted χ X).coaction) :
    ∃ (w : UnitaryWeight p q) (hw : w.IsDominantIntegral),
      (F.compactType w hw).Occurs X.coaction ∧
      UnitaryCompactHighest (p := p) (q := q) (fun t ↦ f (Q.inclusion t)) u τ w := by
  obtain ⟨δ,hδ,rfl⟩ := L.descend_shifted χ X τ ho
  obtain ⟨w,hw,h₁,h₂⟩ := C.occurring_highest hc X δ hδ
  have h := L.shiftedType_highest χ C.lie u (fun x ↦ by rw [hf,ht]) δ w h₂
  simp only [hf] at h
  exact ⟨w,hw,h₁,h⟩

include hf ht hc in
theorem translated_highest (w : UnitaryWeight p q) (hw : w.IsDominantIntegral) :
    UnitaryCompactHighest (p := p) (q := q) (fun t ↦ f (Q.inclusion t)) u
      (L.shiftedType χ (F.compactType w hw)) w := by
  have h := L.shiftedType_highest χ C.lie u (fun x ↦ by rw [hf,ht])
    _ w (C.compact_highest hc w hw)
  simp only [hf] at h
  exact h

end UnitaryMatrixCoordinates

end ClassicalFPP
