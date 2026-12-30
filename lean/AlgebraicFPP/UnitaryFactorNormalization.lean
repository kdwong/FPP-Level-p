import AlgebraicFPP.SimpleCompactNormalization
import ClassicalFPP.SectionSevenCoveredForms
import ClassicalFPP.SectionThreeUnitaryLocal

/-! Normalization of the Hermitian form on a prescribed unitary tensor factor. -/
noncomputable section
open Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.UnitarySignatureContext

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {W : Representations.{0} P₂}
  {p q : ℕ} (F : UnitarySignatureContext P₁ p q)

theorem normalized_of_factor (pts : SectionFive.CompactRealization F.conjugation)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (h₀ : F.IsLowest d d.lowestWeight)
    (hm : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce (F.representation d).coaction)
    (L : SectionSeven.LeviCover Γ F.conjugation γ₂ Z (F.representation d) W)
    (hZ : Z.IsIrreducible)
    (b : Z.InvariantHermitianForm Γ) (hb : b.toForm.Nondegenerate) :
    ∃ H, F.Normalized d H := by
  have hn : b.toForm ≠ 0 := by
    intro h
    letI := hZ.1
    obtain ⟨v,hv⟩ := exists_ne (0 : Z.V)
    exact hv (hb.1 v (fun w ↦ by rw [h]; rfl))
  have hi := F.irreducible d hd
  obtain ⟨G,hG⟩ := L.factor_form b hn hi
    ((F.representation d).admissible (F.harishChandra d hd)) pts
  obtain ⟨h,ho,hmin⟩ := h₀
  obtain ⟨H,hH,_,hp⟩ := G.normalize_on_simple_type pts hi hG
    (F.compactType d.lowestWeight h) ho hm
  exact ⟨H,hH,⟨h,ho,hmin⟩,h,ho,hp⟩

end ClassicalFPP.UnitarySignatureContext
