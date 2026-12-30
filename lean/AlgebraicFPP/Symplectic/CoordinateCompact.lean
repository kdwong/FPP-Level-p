import AlgebraicFPP.Symplectic.CoordinatePull
import ClassicalFPP.ProductCompactLieAlgebra

/-! The compact Lie subalgebra under an isomorphism of pairs. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {S : CartanPair B h} [S.pairCoordinates.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "H" => ℂ ⊗[ℝ] h
local notation "K" => ℂ ⊗[ℝ] A
local notation "L" => ℂ ⊗[ℝ] B


namespace SectionTen.Identifies

variable {a : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B)} {j : (ℂ ⊗[ℝ] h) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)}
  (u : Identifies P.pairCoordinates S.pairCoordinates a j)

include u in
theorem compact_map : S.k.map j.toLieHom = P.k := by
  rw [← show P.inclusion.range = P.k from P.range_eq_fixed,
    ← show S.inclusion.range = S.k from S.range_eq_fixed]
  apply le_antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨coordinateTangentMap a.toBialgHom t,(u.tangent t).symm⟩
  · rintro _ ⟨t,rfl⟩
    let x := coordinateTangentMap a.symm.toBialgHom t
    have he : j.symm (P.inclusion t) = S.inclusion x := u.reverse.tangent t
    exact ⟨S.inclusion x,⟨x,rfl⟩,(congrArg j he.symm).trans (j.apply_symm_apply _)⟩

def compactLie : S.k ≃ₗ⁅ℂ⁆ P.k := j.ofSubalgebras _ _ u.compact_map

theorem compactLie_val (Y : S.k) : (u.compactLie Y).val = j Y.val := rfl

theorem compact_tangent (Y : S.k) :
    coordinateTangentMap a.toBialgHom ((compactTangentEquiv S).symm Y) =
      (compactTangentEquiv P).symm (u.compactLie Y) := by
  let t := (compactTangentEquiv S).symm Y
  have he : (compactTangentEquiv P) (coordinateTangentMap a.toBialgHom t) =
      u.compactLie ((compactTangentEquiv S) t) := Subtype.ext (u.tangent t).symm
  rw [show (compactTangentEquiv S) t = Y from (compactTangentEquiv S).apply_symm_apply Y] at he
  exact ((compactTangentEquiv P).symm_apply_apply _).symm.trans
    (congrArg (compactTangentEquiv P).symm he)

end SectionTen.Identifies
end ClassicalFPP
