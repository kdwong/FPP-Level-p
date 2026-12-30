import SharedGK.Modules.Basic
import AlgebraicFPP.AffineOrdinaryInduction

noncomputable section

open CategoryTheory Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 275000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{u} L)

local notation "p" => N.parabolicData.parabolic

variable {a : Type u} [AddCommGroup a] [Module ℂ a]

/-- Translation along a complex line of split parameters. -/
theorem affine_split_line
    (S : SplitData N a) (ν z : Module.Dual ℂ a)
    (hspan : (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ Y : p, Y.val ∈ P.inclusion.range →
      Y ∈ N.parabolicData.parabolicPair.inclusion.range)
    {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : N.CompactAlong hP Z (fun t ↦ S.character (ν + t • z))) :
    N.AffineAlong hP Z S z (fun t ↦ S.character (ν + t • z)) :=
  N.affine_from_compact_identification hP Z S z hspan hi κ hκ
    (fun t ↦ S.character (ν + t • z)) (fun t Y ↦ by
      rw [S.differential,S.differential]
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        zero_mul,add_zero,add_sub_cancel_left]) hc

end ClassicalFPP.OrdinaryInduction.NormalizedData
