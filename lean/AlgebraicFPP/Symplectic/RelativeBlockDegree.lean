import AlgebraicFPP.Symplectic.CompactBlockDegree
import AlgebraicFPP.Symplectic.RelativeBlockRadical
import AlgebraicFPP.Symplectic.CoordinatePull

/-! The compact middle degree of a relative normalized induction. -/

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

include u in
private theorem map_compact :
    (LinearMap.range P.inclusion.toLinearMap).map j.toLinearEquiv.toLinearMap =
      LinearMap.range P₀.inclusion.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨coordinateTangentMap a.toBialgHom t,(u.tangent t).symm⟩
  · rintro _ ⟨t,rfl⟩
    let x := coordinateTangentMap a.symm.toBialgHom t
    have he : j.symm (P₀.inclusion t) = P.inclusion x := u.reverse.tangent t
    exact ⟨P.inclusion x,⟨x,rfl⟩,(congrArg j he.symm).trans (j.apply_symm_apply _)⟩

include r in
theorem degree (hd : d.IsValid) : N.degree = d.inductionDegree := by
  have hm : Q.compactRadical.map j.toLinearEquiv.toLinearMap =
      LinearMap.range N.radicalEmbedding ⊓ LinearMap.range P₀.inclusion.toLinearMap := by
    unfold compactRadical
    rw [Submodule.map_inf j.toLinearEquiv.toLinearMap j.toLinearEquiv.injective,r.radical_map,map_compact (u := u)]
  exact (j.toLinearEquiv.ofSubmodules _ _ hm).finrank_eq.symm.trans (Q.compactRadical_finrank hd)

end RelativeCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
