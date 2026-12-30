import AlgebraicFPP.UnitaryRelativeRadical
import AlgebraicFPP.Symplectic.CompactBlockDegree

/-! The compact middle degree in the presence of a second summand. -/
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
  {A₀ D₀ l l₀ h : Type}
  [CommRing A₀] [HopfAlgebra ℂ A₀] [CommRing D₀] [HopfAlgebra ℂ D₀]
  [LieRing l] [LieAlgebra ℂ l] [LieRing l₀] [LieAlgebra ℂ l₀] [LieRing h] [LieAlgebra ℂ h]
  {T : GKCoordinates A₀ l} [T.Presentation] {T₀ : GKCoordinates D₀ l₀} [T₀.Presentation]
  {N : RelativeNormalizedInductionData T T₀} {Q : C.BlockInductionCoordinates d B D}

namespace RelativeProduct
variable (r : Q.RelativeProduct N h)

theorem degree (hd : d.IsValid)
    (hk : ∀ x, r.first x ∈ LinearMap.range T.inclusion.toLinearMap ↔
      x ∈ LinearMap.range P.inclusion.toLinearMap) :
    N.degree = d.inductionDegree := by
  have hm : Q.compactRadical.map r.first =
      LinearMap.range N.radicalEmbedding ⊓ LinearMap.range T.inclusion.toLinearMap := by
    rw [r.radical_range]
    apply le_antisymm
    · rintro _ ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(hk x).mpr h⟩
    rintro _ ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,(hk x).mp h⟩,rfl⟩
  exact ((Submodule.equivMapOfInjective r.first r.first_injective Q.compactRadical).trans
    (LinearEquiv.ofEq _ _ hm)).finrank_eq.symm.trans (Q.compactRadical_finrank hd)

end RelativeProduct
end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
