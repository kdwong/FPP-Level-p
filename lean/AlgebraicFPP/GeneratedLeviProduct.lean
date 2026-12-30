import AlgebraicFPP.GeneratedLeviMap
import AlgebraicFPP.GeneratedCommutation
import ClassicalFPP.PairCoordinateAdjointTransport

/-! Multiplication and tangent complementarity of the two Levi factors. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] F}
  {U V : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))}

local notation "C₁" => ℂ ⊗[ℝ] coordinate U
local notation "C₂" => ℂ ⊗[ℝ] coordinate V

namespace LeviMap
variable (a : LeviMap r U) (b : LeviMap r V)
  (hr : Function.Surjective r)

include hr in
theorem commute (h : ∀ D ∈ U, ∀ E ∈ V, ⁅D,E⁆ = 0)
    (p : WithConv ((C₁) →ₐ[ℂ] ℂ)) (q : WithConv ((C₂) →ₐ[ℂ] ℂ)) :
    Commute (pointPullback a.hom p) (pointPullback b.hom q) := by
  have hi : Function.Injective (pointPullback r (F := ℂ)) := by
    intro u v he
    apply WithConv.ext
    apply AlgHom.ext
    intro z
    obtain ⟨x,rfl⟩ := hr z
    exact congrArg (fun y : WithConv ((B) →ₐ[ℂ] ℂ) ↦ y.ofConv x) he
  unfold Commute SemiconjBy
  apply hi
  rw [map_mul,map_mul,a.point,b.point]
  exact (subgroups_commute U V h p q).eq

include hr in
/-- Complementarity can be checked in the original ambient Lie algebra. -/
theorem complementary
    (hu : ∀ X, (∃ Y, coordinateTangentMap (restrict U) Y = X) ↔ X ∈ U)
    (hv : ∀ X, (∃ Y, coordinateTangentMap (restrict V) Y = X) ↔ X ∈ V)
    (hd : ∀ X ∈ U, X ∈ V → X = 0)
    (hs : ∀ D, ∃ Y ∈ U, ∃ Z ∈ V, Y + Z = coordinateTangentMap r D) :
    IsCompl (coordinateTangentMap a.hom).range.toSubmodule
      (coordinateTangentMap b.hom).range.toSubmodule := by
  have hi := SectionFour.coordinateTangentMap_injective_of_surjective r hr
  constructor
  · rw [Submodule.disjoint_def]
    intro X hx hy
    obtain ⟨Y,hY⟩ := hx
    obtain ⟨Z,hZ⟩ := hy
    apply hi
    rw [map_zero]
    exact hd _ ((hu _).mp ⟨Y,(a.tangent Y).symm.trans (congrArg (coordinateTangentMap r) hY)⟩)
      ((hv _).mp ⟨Z,(b.tangent Z).symm.trans (congrArg (coordinateTangentMap r) hZ)⟩)
  rw [codisjoint_iff_le_sup]
  intro X _
  obtain ⟨Y,hY,Z,hZ,he⟩ := hs X
  obtain ⟨y,rfl⟩ := (hu Y).mpr hY
  obtain ⟨z,rfl⟩ := (hv Z).mpr hZ
  refine Submodule.mem_sup.mpr ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,hi ?_⟩
  change coordinateTangentMap r (coordinateTangentMap a.hom y +
    coordinateTangentMap b.hom z) = coordinateTangentMap r X
  rw [map_add,a.tangent,b.tangent]
  exact he

end LeviMap

end ClassicalFPP.CompactFactor
