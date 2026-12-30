import AlgebraicFPP.MixedSubquotients
import AlgebraicFPP.OrdinaryAdmissible

/-! The criterion for the common selected constituent of two ordinary inductions. -/

noncomputable section

open CategoryTheory (Simple)

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open Langlands.HarishChandra ClassicalFPP.ABPTV ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

variable (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
  (K : CompactRealization A₀) (X : HC.{0} ρX.pair)

local notation "U" => J.data.ordinaryFrom Z (-ν)
local notation "S" => J.data.ordinaryFrom Z ν
local notation "V" => ABPTV.inCoordinates (P := P.pairCoordinates) ρX X
local notation "θK" => cartanEquivariant_of_connected (P := P) C.ambientConnected
local notation "kpt" => K.complexPoints

/-- A mixed invariant pairing of the ordinary modules at ν and −ν
suffices. The simple module may be an arbitrary subquotient on both
sides. The only compact multiplicity hypothesis is checked before
ordinary induction. -/
theorem hermitian_iff_of_opposite_parameters (hs : Simple X)
    (hZ : Z.CompactAdmissible) (hx : Representations.IsSubquotient (V) (S))
    (hu : Representations.IsSubquotient (V) (twisted (θK) (U)))
    (δ : CompactType A₀) (ho : δ.Occurs (V).coaction)
    (hm : CartanPair.InducingMultiplicityOne J.leviPair
      J.data.outer.parabolicData.compact.coordinate Z δ.action)
    (b : (U).V →ₗ⋆[ℂ] (S).V →ₗ[ℂ] ℂ) (hb : b.SeparatingLeft)
    (hk : ∀ k v w, b (atPoint ((kpt) k).ofConv (U).coaction v)
      (atPoint ((kpt) k).ofConv (S).coaction w) = b v w)
    (hl : ∀ (x : g₀) v w, b ((U).action (1 ⊗ₜ[ℝ] x) v) w +
      b v ((S).action (1 ⊗ₜ[ℝ] x) w) = 0) :
    IsIsomorphicToCartanTwist (P := P) ρX X ↔ IsHermitian (P := P) ρX X :=
  hermitian_iff_of_mixed_subquotients X C.realAdjoint (θK) K (S) (U) hs
    (J.ordinaryFrom_compactAdmissible Z hZ ν) hx hu δ ho
    (J.outerMultiplicityOne Z δ.action hm ν) b hb hk hl

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
