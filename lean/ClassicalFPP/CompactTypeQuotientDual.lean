import ClassicalFPP.CompactOppositeCoinvariantDual

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.Representations ClassicalFPP.LieCochain
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "ρT" => LinearMap.comp (LieHom.toLinearMap (Representations.action (OT)))
  (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical)))
local notation "pT" => Submodule.mkQ (actionCoinvariantRelations (ρT))

local instance quotientDualTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

/-- The established contragredient-invariant identification is the transpose
of the ACTUAL nilradical quotient, including its prescribed restriction isomorphism. -/
theorem compactOppositeTypeCoinvariantDualEquiv_evaluation
    (φ : Module.Dual ℂ (QT)) (t : T.V) :
    Module.Dual.eval ℂ T.V t
      (Q.compactOppositeTypeCoinvariantDualEquiv hC hB T φ).val = φ ((pT) t) := by
  let restrictionIso := Q.compactOppositeTypeDualIso hC hB T
  let η := Q.compactOppositeFiniteDualInvariantsEquiv hC hB (OT) φ
  have hvalue : (Q.compactOppositeTypeCoinvariantDualEquiv hC hB T φ).val =
      linearMap restrictionIso.inv η.val := by
    with_unfolding_all rfl
  have hinverse : linearMap restrictionIso.hom (linearMap restrictionIso.inv η.val) = η.val := by
    simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_id, LinearMap.id_apply]
      using congrArg (fun k ↦ linearMap k η.val) restrictionIso.inv_hom_id
  have hforward : linearMap restrictionIso.hom (linearMap restrictionIso.inv η.val) =
      linearMap restrictionIso.inv η.val := by
    with_unfolding_all rfl
  have hident : linearMap restrictionIso.inv η.val = η.val := hforward.symm.trans hinverse
  exact (congrArg (Module.Dual.eval ℂ T.V t) (hvalue.trans hident)).trans (by rfl)

end ClassicalFPP.ProperThetaStableParabolic
