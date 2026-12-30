import AlgebraicFPP.OrdinaryOppositeParameters
import AlgebraicFPP.OppositeIntertwinerCriterion

/-! The real-parameter Hermitian criterion via ordinary induction. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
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
local notation "ι₀" => TensorProduct.mk ℝ ℂ g₀ 1

/-- The Hermitian criterion follows from a positive invariant compact
integral at parameter zero and an intertwiner to the twisted opposite
induction nonzero on the selected type. The character may be singular,
and the image of the intertwiner may be reducible. -/
theorem hermitian_iff_of_real_ordinary_data (hs : Simple X)
    (hZ : Z.CompactAdmissible) (hx : Representations.IsSubquotient (V) (S))
    (δ : CompactType A₀) (ho : δ.Occurs (V).coaction)
    (hm : CartanPair.InducingMultiplicityOne J.leviPair
      J.data.outer.parabolicData.compact.coordinate Z δ.action)
    (op : (S) ⟶ twisted (θK) (U))
    (hn : letI := δ.action; letI := (S).coaction
      ∃ (a : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) (S).V)
        (t : Fin δ.dim → ℂ), Representations.linearMap op (a t) ≠ 0)
    (hν : ∀ (H : G.splitSpace) (Y : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] Y → (ν H).im = 0)
    (h₀ : J.data.outer.HasPositiveEvaluationForm P.preservesBracket Z K.complexPoints (ι₀)
      (J.data.outerSplit.character 0)) :
    IsIsomorphicToCartanTwist (P := P) ρX X ↔ IsHermitian (P := P) ρX X :=
  J.data.outer.hermitian_iff_of_evaluation_intertwiner Z K J.data.outerSplit ν
    C.realAdjoint (θK) X hs (J.ordinaryFrom_compactAdmissible Z hZ ν)
    hx δ ho (J.outerMultiplicityOne Z δ.action hm ν) op hn
    (J.hasOppositeEvaluationPairing Z ν K hν h₀)

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
