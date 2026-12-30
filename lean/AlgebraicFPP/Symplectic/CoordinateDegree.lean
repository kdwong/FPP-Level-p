import AlgebraicFPP.Symplectic.CoordinateCompact
import AlgebraicFPP.Symplectic.CoordinateParabolic

/-! Preservation of the middle degree of induction. -/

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

variable {A B I J g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing I] [HopfAlgebra ℂ I] [CommRing J] [HopfAlgebra ℂ J]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {S : CartanPair B h} [S.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P I} [R.ambientPair.Presentation]
  {U : ProperThetaStableParabolic S J} [U.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "H" => ℂ ⊗[ℝ] h
local notation "K" => ℂ ⊗[ℝ] A
local notation "L" => ℂ ⊗[ℝ] B

namespace ParabolicCoordinates
variable (d : ParabolicCoordinates R U)


theorem radical_map : U.u.map d.lie.toLieHom = R.u := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact (d.radical_eq ⟨y,hy⟩).symm ▸ (d.radical ⟨y,hy⟩).property
  · intro y hy
    obtain ⟨z,hz⟩ := d.radical.surjective ⟨y,hy⟩
    exact ⟨z.val,z.property,(d.radical_eq z).trans (congrArg Subtype.val hz)⟩

include d in
theorem degree : U.degree = R.degree := by
  have hm : (U.u ⊓ S.k).map d.lie.toLieHom = R.u ⊓ P.k := by
    refine Eq.trans ?_ (congrArg₂ (fun V W : LieSubalgebra ℂ G ↦ V ⊓ W)
      d.radical_map d.full.compact_map)
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.map_inf d.lie.toLinearEquiv.toLinearMap
      (p := U.u.toSubmodule) (q := S.k.toSubmodule) d.lie.injective
  exact (d.lie.ofSubalgebras _ _ hm).toLinearEquiv.finrank_eq

end ParabolicCoordinates
end ClassicalFPP
