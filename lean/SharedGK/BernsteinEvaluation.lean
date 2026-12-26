import SharedGK.Compact
import SharedGK.Evaluation
import ClassicalFPP.BernsteinFunctor
import ClassicalFPP.PairHeckeEquivariant

/-! Evaluation of the tensor formula in a chosen system of coefficients.
The comparison acts as the identity on pure tensors. -/

noncomputable section
set_option quotPrecheck false
open CategoryTheory Langlands.HarishChandra ClassicalFPP ClassicalFPP.ABPTV
open scoped TensorProduct

namespace Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g} (r : J.CompactMap H)

local notation "D" => GK.blocks H
local notation "S" => GK.blocks J
local instance evalAmbientIndices : DecidableEq (D).Index := (D).decidable
local instance evalSubgroupIndices : DecidableEq (S).Index := (S).decidable
local notation "d" => (standardPresentation H).preservesBracket
local notation "s" => (standardPresentation J).preservesBracket
local notation "A" => GK.heckeAlgebra H
local notation "B" => GK.heckeAlgebra J
local notation "R" => r.rightAction
local notation "F" => GKModule.evaluation (P := standard J) (standardPresentation J)
local notation "G" => GKModule.evaluation (P := standard H) (standardPresentation H)

private theorem evaluated_hecke (X : GKModule.{0} (standard H)) :
    ((G).obj X).heckeAction = PairHecke.action (D).summand (D).internal (D).finite d X := by
  have ec : ((G).obj X).coaction = X.coaction :=
    (rational_iff_unique_coaction.mp ((G).obj X).isGK.1).unique
      (GK.coaction_action _) (GK.action_eq H _).symm
  have same (c : TauCeti.Comodule ℂ H.group.Coord X.V) (hc : (standard H).Equations c X.action)
      (e : c = X.coaction) :
      PairHecke.Raw.action (D).summand (D).internal (D).finite d X.action c hc =
        PairHecke.action (D).summand (D).internal (D).finite d X := by
    subst c
    rfl
  exact same _ ((G).obj X).coaction_equations ec

local notation "Ind" => PairHecke.bernsteinFunctor (D).summand (D).internal (D).finite
  (S).summand (S).internal (S).finite r.restriction d s
local notation "act" => PairHecke.bernsteinAction (D).summand (D).internal (D).finite
  (S).summand (S).internal (S).finite r.restriction d s
local notation "localUnitFix" => PairHecke.bernstein_localUnit (D).summand (D).internal (D).finite
  (S).summand (S).internal (S).finite r.restriction d s

variable (X : GKModule.{0} (standard J))

private def coefficientOperators : B →ₗ[ℂ] Module.End ℂ X.V :=
  let a := PairHecke.action (S).summand (S).internal (S).finite s X
  { toFun := a, map_add' := map_add a, map_smul' := map_smul a }

private theorem operators_equal : coefficientOperators X = sourceAction ((F).obj X) :=
  LinearMap.ext (fun k ↦ (DFunLike.congr_fun (evaluated_hecke X) k).symm)

set_option maxHeartbeats 550000 in
private theorem evaluated_tensor_action :
    ((G).obj ((Ind).obj X)).heckeAction = act X :=
  (evaluated_hecke ((Ind).obj X)).trans
    (PairHecke.recoverGKModule_action (D).summand (D).internal (D).finite d (act X) (localUnitFix X))

local notation "l" => coefficientOperators X
local notation "m" => sourceAction ((F).obj X)
local notation "inputTensor" => (G).obj ((Ind).obj X)
local notation "outputTensor" => r.bernsteinSpace ((F).obj X)

private theorem map_identity (k : B) (v : X.V) : l k v = m k v :=
  LinearMap.congr_fun (LinearMap.congr_fun (operators_equal X) k) v

private def tensorCongr {T U V : Type} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (a : T →ₗ[ℂ] Module.End ℂ U) (b c : T →ₗ[ℂ] Module.End ℂ V)
    (h : ∀ k v, b k v = c k v) :
    BalancedTensor.Carrier a b ≃ₗ[ℂ] BalancedTensor.Carrier a c :=
  { BalancedTensor.mapRight a b c LinearMap.id (h) with
    invFun := BalancedTensor.mapRight a c b LinearMap.id (fun k v ↦ (h k v).symm)
    left_inv := by
      let u := BalancedTensor.mapRight a b c LinearMap.id (h)
      let v := BalancedTensor.mapRight a c b LinearMap.id (fun k x ↦ (h k x).symm)
      have e : v.comp u = LinearMap.id := BalancedTensor.hom_ext a b (fun _ _ ↦ rfl)
      exact LinearMap.congr_fun e
    right_inv := by
      let u := BalancedTensor.mapRight a b c LinearMap.id (h)
      let v := BalancedTensor.mapRight a c b LinearMap.id (fun k x ↦ (h k x).symm)
      have e : u.comp v = LinearMap.id := BalancedTensor.hom_ext a c (fun _ _ ↦ rfl)
      exact LinearMap.congr_fun e }

private def tensorEquiv : (inputTensor).V ≃ₗ[ℂ] (outputTensor).V :=
  tensorCongr R l m (map_identity X)

set_option maxHeartbeats 680000 in
private def comparisonMap : inputTensor ⟶ outputTensor :=
  (GK.heckeHomEquiv (inputTensor) (outputTensor) (act X) (r.bernsteinAction ((F).obj X))
    (r.evaluated_tensor_action X) (r.bernstein_heckeAction _)).symm
    ⟨(r.tensorEquiv X).toLinearMap, fun a v ↦
      LinearMap.congr_fun (BalancedTensor.mapRight_leftAction R l m (NonUnitalAlgHom.lmul ℂ A)
        r.rightAction_commute LinearMap.id (map_identity X) a) v⟩

set_option maxHeartbeats 680000 in
/-- Evaluation and Bernstein induction give the same balanced tensor on morphisms. -/
def bernsteinEvaluation : (Ind) ⋙ (G) ≅ (F) ⋙ r.bernstein := by
  refine NatIso.ofComponents (fun Y ↦ GK.isoOfLinearEquiv (r.tensorEquiv Y)
    (GK.group (r.comparisonMap Y)) (GK.lie (r.comparisonMap Y))) ?_
  intro Y Z f
  apply GK.hom_ext
  exact BalancedTensor.hom_ext R (coefficientOperators Y) (fun _ _ ↦ rfl)

end Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
