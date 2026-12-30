import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleCharacterIdeal
import AlgebraicFPP.ScalarCircleWeightGeneration
import ClassicalFPP.GroupLikePointCharacter
import SharedGK.RationalRepresentations.ComplexPoints

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups
local notation "L₁" => DiagonalLaurentCoordinate (Fin 1)
variable {K J : Type} [Group K] [Group J] (G : ComplexAffineGroup K)
  (F : ComplexAffineGroup J) (q : K × ℂˣ →* J)
  (s : F.Coord →ₐc[ℂ] L₁)

/-- A regular multiplicative function with values in the nonzero
complex numbers is represented by a group-like element. -/
theorem character_element (det : J →* ℂˣ)
    (hr : F.Regular fun j ↦ (det j : ℂ)) :
    ∃ χ : GroupLike ℂ F.Coord, ∀ j, F.point j χ = (det j : ℂ) := by
  obtain ⟨b,hb⟩ := hr
  change ∀ j, F.point j b = (det j : ℂ) at hb
  have hF : AlgebraicPointsSeparate F.Coord := by
    intro a c e
    exact F.separates (fun j ↦ e (F.point j))
  have hp : Function.Surjective (ABPTV.points F) := by
    intro p
    obtain ⟨j,hj⟩ := F.point.surjective p.ofConv
    exact ⟨j,WithConv.ext hj⟩
  refine ⟨⟨b,groupLike_of_point_character hF b ?_ ?_⟩,hb⟩
  · rw [← (ABPTV.points F).map_one]
    exact (hb 1).trans (by rw [map_one,Units.val_one])
  · intro p u
    obtain ⟨j,rfl⟩ := hp p
    obtain ⟨k,rfl⟩ := hp u
    rw [← map_mul]
    change F.point (j*k) b = F.point j b * F.point k b
    rw [hb,hb,hb,map_mul,Units.val_mul]

/-- For a closed subgroup specified on complex points by the
determinant-one equation, both the scheme-theoretic kernel condition
and generation by scalar weights follow from the group equations. -/
def determinantOfPoints (n : ℕ) (det : J →* ℂˣ)
    (hv : F.Regular fun j ↦ (det j : ℂ))
    (hd : ∀ k t, det (q (k,t)) = t ^ n)
    (he : ∀ j, det j = 1 → ∃ k, q (k,1) = j)
    (r : F.Coord →ₐc[ℂ] G.Coord) (hr : Function.Surjective r)
    (hi : ∀ k b, G.point k (r b) = F.point (q (k,1)) b)
    (hs : ∀ (z : Fin 1 → ℂˣ) b, SectionFour.diagonalLaurentEvaluation 1 z (s b) =
      F.point (q (1,z 0)) b) : Determinant G F q n := by
  let χ := (character_element F det hv).choose
  have hχ : ∀ j, F.point j χ = (det j : ℂ) := (character_element F det hv).choose_spec
  letI := F.finiteType
  refine ⟨det,GroupLike.toUnits ℂ χ,hχ,hd,r,hr,hi,?_,s,hs,
    {b | Homogeneous F q b},adjoin_homogeneous F q s hs,fun _ h ↦ h⟩
  intro x hx
  refine divisible_by_character_sub_one χ x ?_
  intro f hf
  obtain ⟨j,rfl⟩ := F.point.surjective f
  rw [hχ] at hf
  obtain ⟨k,rfl⟩ := he j (Units.ext hf)
  rw [← hi,hx,map_zero]

end ABPTV.ScalarCircle
end ClassicalFPP
