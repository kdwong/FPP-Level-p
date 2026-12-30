import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.ZuckermanDerived

/-! Isomorphisms of modules under a change of coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}
namespace Identifies
variable (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)
def mapIso {X Y : Representations.{0} P} (e : X ≅ Y) : u.pull hB X ≅ u.pull hB Y :=
  (u.equivalence hB).functor.mapIso e

end Identifies

section

variable {U k I : Type} [CommRing U] [HopfAlgebra ℝ U] [CommRing I] [HopfAlgebra ℂ I]
  [LieRing k] [LieAlgebra ℝ k] [FiniteDimensional ℝ k] [IsSemisimple ℝ k]
  [IsKilling ℂ (ℂ ⊗[ℝ] k)] {R : CartanPair U k} [R.pairCoordinates.Presentation]
  (T : ProperThetaStableParabolic R I) [T.ambientPair.Presentation]

/-- Uniqueness of the coinduced module with a prescribed normalized inflation. -/
theorem normalized_iso {Z : Representations.{0} T.leviPair} {W : Representations.{0} T.parabolicPair}
    {M : Representations.{0} T.ambientPair} (hw : T.IsNormalizedInflation Z W)
    (hm : Representations.IsCoinduced T.q.incl W M) :
    Nonempty (M ≅ T.normalizedCoinduced.{0,0,0} Z) := by
  obtain ⟨E⟩ := T.normalizedInflation_nonempty_iso hw (T.normalizedParabolic_isNormalizedInflation Z)
  exact Representations.IsCoinduced.nonempty_iso hm (T.normalizedCoinduced_isCoinduced.{0,0,0} Z) E

end
end ClassicalFPP.SectionTen
