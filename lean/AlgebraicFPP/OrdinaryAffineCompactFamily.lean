import SharedGK.Modules.Basic
import AlgebraicFPP.NormalizedAffineRay
import AlgebraicFPP.OrdinaryAffineFamilyAssertion

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 63000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)


open TauCeti.Comodule
local notation "A" => ℂ ⊗[ℝ] A₀

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
variable {a : Type u} [AddCommGroup a] [Module ℂ a] (S : OrdinaryInduction.SplitData N a)

open WithConv

/-- The compact identification of a split family makes its Lie action
affine, with linear term computed on the inducing fibre. -/
theorem affine_compact_family
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (Z : Representations.{u} M) (ν z : Module.Dual ℂ a)
    (hCompact : P.CompactIdentification M N Z (fun t : ℂ ↦ S.character (ν + t • z)) 0) :
    P.HasAffineCompactFamily M N S Z ν z := by
  have hspan' : (p).toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [P.range_eq_fixed]
    exact hspan
  have hI (Y : p) (hY : Y.val ∈ P.pairCoordinates.inclusion.range) :
      Y ∈ (N).parabolicData.parabolicPair.inclusion.range := by
    apply hinter
    change Y.val ∈ P.inclusion.range at hY
    rwa [P.range_eq_fixed] at hY
  exact N.affine_split_line P.preservesBracket Z S ν z hspan' hI κ hκ
    hCompact

end ClassicalFPP.CartanPair
