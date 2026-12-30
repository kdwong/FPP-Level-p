import SharedGK.Modules.Basic
import SharedGK.CharacterTwists.Twist
import SharedGK.HermitianForms.Hermitian
import AlgebraicFPP.ReflectionPair
import ClassicalFPP.GroupLikePointCharacter

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J : Type} [Group K] [Group J]

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]

namespace ReflectionPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} (C : ReflectionPair H Q)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The character of the two components is algebraic and its
differential is zero. -/
theorem sign_character :
    ∃ χ : PairCharacter (standard Q), χ.differential = 0 ∧
      ∀ k, Q.group.point k χ.value.val = C.cosets.det k := by
  obtain ⟨b,hb⟩ := C.regular
  let e := (standardPresentation Q).pointsEquiv
  have he (k : J) : (e k).ofConv b = C.cosets.det k := hb k
  have hg : IsGroupLikeElem ℂ b := by
    apply groupLike_of_point_character (standardPresentation Q).separates b
    · exact (congrArg (fun t ↦ t.ofConv b) (map_one e)).symm.trans
        ((he 1).trans (map_one _))
    · intro k l
      obtain ⟨x,rfl⟩ := e.surjective k
      obtain ⟨y,rfl⟩ := e.surjective l
      rw [← map_mul,he,he,he,map_mul]
  have h2 : b ^ 2 = 1 := by
    apply Q.group.separates
    intro k
    rw [map_pow,hb,map_one]
    rcases C.cosets.signs k with h|h <;> simp [h]
  have hz (Y : AlgebraicGroupLieAlgebra ℂ Q.group.Coord) :
      tangentFunctional Q.group.Coord Y b = 0 := by
    let z : GroupLike ℂ Q.group.Coord := ⟨b,hg⟩
    have h := tangentFunctional_groupLike_pow z Y 2
    have h₀ := tangentFunctional_groupLike_pow z Y 0
    change tangentFunctional _ Y (b ^ 2) = (↑(2 : ℕ) : ℂ) * tangentFunctional _ Y b at h
    simp only [pow_zero, Nat.cast_zero, zero_mul] at h₀
    rw [h2,h₀,Nat.cast_ofNat] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  refine ⟨⟨⟨b,hg⟩,0,?_,fun Y ↦ (hz Y).symm⟩,rfl,hb⟩
  intro x
  change (0 : l →ₗ[ℂ] ℂ).rTensor Q.group.Coord _ = (0 : ℂ) ⊗ₜ[ℂ] (1 : Q.group.Coord)
  simp

end ReflectionPair
end ABPTV
end ClassicalFPP
