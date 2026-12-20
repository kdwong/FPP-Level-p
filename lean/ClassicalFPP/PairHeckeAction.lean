import ClassicalFPP.HeckeTensorOrder
import ClassicalFPP.PairHecke
import ClassicalFPP.CompactHeckeCross

noncomputable section

open WithConv ClassicalFPP.HeckeOperators
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι g : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : AlgebraicPair C g} (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (X : PairModule P)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "ρU" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "c" => coefficientMap D hD hfin
local notation "𝓣" => ofTensor D hD hfin P hP
local notation "q" => quotient D hD hfin P hP

private abbrev envelopingAction : U →ₐ[ℂ] Module.End ℂ X.V :=
  UniversalEnvelopingAlgebra.lift ℂ X.action

private def compactAction : ℛ →ₗ[ℂ] Module.End ℂ X.V :=
  let _ := X.coaction
  (CompactHecke.comoduleAction X.V).toLinearMap.comp (CompactHecke.algebra D).toSubmodule.subtype

local notation "a" => AlgHom.toLinearMap (envelopingAction X)
local notation "b" => compactAction D X

omit [DecidableEq ι] in
private theorem compactAction_mul (f k : ℛ) : b (f * k) = b f * b k := by
  let _ := X.coaction
  exact (CompactHecke.comoduleAction X.V).map_mul (f : C⋆) (k : C⋆)

private theorem compactAction_envelopingAction (f : ℛ) (u : U) :
    b f * a u = TensorProduct.lift ((LinearMap.mul ℂ _).compl₁₂ a (LinearMap.comp b (c f))) (ρU u) := by
  let _ := X.coaction
  apply LinearMap.ext
  intro v
  have h := CompactHecke.envelopingAction_cross X hP (f : C⋆) u v
  change b f (a u v) =
    TensorProduct.lift a (TensorProduct.map LinearMap.id
      (CompactHecke.contractCoefficient (f : C⋆) (X.coact v)) (ρU u)) at h
  change b f (a u v) = (TensorProduct.lift ((LinearMap.mul ℂ _).compl₁₂ a (LinearMap.comp b (c f))) (ρU u)) v
  rw [h]
  generalize ρU u = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul w k =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.mul_apply', Module.End.mul_apply]
    rfl

local notation "ord" => ordered (R := ℛ) a b
local notation "ℋw" => (weakAlgebra D hD hfin P hP : Type _)

private def actionLinear : ℋw →ₗ[ℂ] Module.End ℂ X.V :=
  LinearMap.comp ord (tensorEquiv D hD hfin P hP).symm.toLinearMap

local notation "L" => actionLinear D hD hfin hP X

private theorem actionLinear_ofTensor (x : U ⊗[ℂ] ℛ) : L (𝓣 x) = ord x :=
  congrArg ord ((tensorEquiv D hD hfin P hP).symm_apply_apply x)

private theorem orderedAction_mul_tmul (u v : U) (f k : ℛ) :
    ord (tensorOperator (R := ℛ) ρU c (u ⊗ₜ[ℂ] f) (v ⊗ₜ[ℂ] k)) =
      ord (u ⊗ₜ[ℂ] f) * ord (v ⊗ₜ[ℂ] k) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (ρU v)
  have hx := compactAction_envelopingAction D hD hfin hP X f v
  rw [hs, map_sum] at hx
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearMap.mul_apply'] at hx
  have hy := tensorOperator_tmul_apply (C := C) (R := ℛ) ρU c u v f k s hs
  have ha (x y : U) : a (x * y) = a x * a y := (envelopingAction X).map_mul x y
  calc
    _ = ∑ i ∈ s, (a u * (a i.1 * b (c f i.2))) * b k := by
      rw [hy, map_sum]
      simp only [ordered_tmul, ha, compactAction_mul, mul_assoc]
    _ = (a u * (∑ i ∈ s, a i.1 * b (c f i.2))) * b k := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [← hx]; simp only [ordered_tmul, mul_assoc]

private theorem orderedAction_mul (x y : U ⊗[ℂ] ℛ) :
    ord (tensorOperator (R := ℛ) ρU c x y) = ord x * ord y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, add_mul, hx, hz]
  | tmul u f =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, mul_add, hy, hz]
    | tmul v k => exact orderedAction_mul_tmul D hD hfin hP X u v f k

private theorem actionLinear_mul (x y : ℋw) : L (x * y) = L x * L y := by
  obtain ⟨x, rfl⟩ := ofTensor_surjective D hD hfin P hP x
  obtain ⟨y, rfl⟩ := ofTensor_surjective D hD hfin P hP y
  let z := tensorOperator (R := ℛ) ρU c x y
  have hxy : 𝓣 z = 𝓣 x * 𝓣 y := ofTensor_mul D hD hfin P hP x y
  have hx := actionLinear_ofTensor D hD hfin hP X x
  have hy := actionLinear_ofTensor D hD hfin hP X y
  calc
    _ = L (𝓣 z) := congrArg L hxy.symm
    _ = ord z := actionLinear_ofTensor D hD hfin hP X z
    _ = ord x * ord y := orderedAction_mul D hD hfin hP X x y
    _ = _ := congrArg₂ (· * ·) hx.symm hy.symm

/-- A pair module carries the ordered action of the enveloping and compact Hecke algebras. -/
def weakAction : ℋw →ₙₐ[ℂ] Module.End ℂ X.V where
  toFun := L
  map_zero' := map_zero L
  map_add' := map_add L
  map_smul' := map_smul L
  map_mul' := actionLinear_mul D hD hfin hP X

theorem weakAction_tmul (u : U) (f : ℛ) :
    weakAction D hD hfin hP X (𝓣 (u ⊗ₜ[ℂ] f)) = a u * b f := by
  change L (𝓣 (u ⊗ₜ[ℂ] f)) = _
  rw [actionLinear_ofTensor, ordered_tmul]

private theorem weakAction_differential (Y : AlgebraicGroupLieAlgebra ℂ C) (f : ℛ) :
    weakAction D hD hfin hP X (differentialRelation D hD hfin P hP Y f) = 0 := by
  let _ := X.coaction
  rw [differentialRelation, map_sub, weakAction_tmul, weakAction_tmul, sub_eq_zero]
  change UniversalEnvelopingAlgebra.lift ℂ X.action (UniversalEnvelopingAlgebra.ι ℂ (P.inclusion Y)) *
      CompactHecke.comoduleAction X.V (f : C⋆) =
    UniversalEnvelopingAlgebra.lift ℂ X.action 1 *
      CompactHecke.comoduleAction X.V (toConv (tangentFunctional C Y) * (f : C⋆))
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, map_one, one_mul, map_mul, CompactHecke.tangentAction_eq X Y]

/-- The Hecke action on a pair module, with its two infinitesimal actions identified. -/
def action : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ X.V :=
  lift D hD hfin P hP (weakAction D hD hfin hP X) (weakAction_differential D hD hfin hP X)

/-- Every vector is fixed by all sufficiently large compact Hecke idempotents. -/
theorem exists_localUnit_pairAction (v : X.V) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      action D hD hfin hP X (q (𝓣 (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t))) v = v := by
  let _ := X.coaction
  obtain ⟨s, hs⟩ := CompactHecke.exists_localUnit_action D hD v
  refine ⟨s, fun t ht ↦ ?_⟩
  rw [action, lift_quotient, weakAction_tmul]
  change ((envelopingAction X) 1 * CompactHecke.comoduleAction X.V
    (CompactHecke.localUnit D hD t : C⋆)) v = v
  rw [map_one, one_mul]
  exact hs t ht

theorem action_tmul (u : U) (f : ℛ) :
    action D hD hfin hP X (q (𝓣 (u ⊗ₜ[ℂ] f))) = a u * b f :=
  (lift_quotient D hD hfin P hP (weakAction D hD hfin hP X)
    (weakAction_differential D hD hfin hP X) _).trans (weakAction_tmul D hD hfin hP X u f)

set_option maxHeartbeats 600000 in
/-- In right order the compact operator is applied after the enveloping operator. -/
theorem action_rightTensorQuotient (u : U) (f : ℛ) :
    letI := X.coaction
    action D hD hfin hP X (rightTensorQuotient D hD hfin P hP (u ⊗ₜ[ℂ] f)) =
      CompactHecke.comoduleAction X.V (f : C⋆) * UniversalEnvelopingAlgebra.lift ℂ X.action u := by
  let T := HeckeOperators.tensorOrderEquiv (C := C) (V := U) (E := ℛ)
    (EnvelopingCoaction.comodule P.adjoint hP) c
    (coefficientMap_comp D hD hfin) (coefficientMap_one D hD hfin)
  change action D hD hfin hP X (q (𝓣 (T (u ⊗ₜ[ℂ] f)))) = b f * a u
  have hq (z : U ⊗[ℂ] ℛ) : action D hD hfin hP X (q (𝓣 z)) = ord z :=
    (lift_quotient D hD hfin P hP (weakAction D hD hfin hP X)
      (weakAction_differential D hD hfin hP X) _).trans (actionLinear_ofTensor D hD hfin hP X z)
  have hm : (ord).comp (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (c f)) =
      TensorProduct.lift ((LinearMap.mul ℂ _).compl₁₂ a (LinearMap.comp b (c f))) := by
    apply TensorProduct.ext'
    intro v k
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, ordered_tmul,
      TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  rw [hq, HeckeOperators.tensorOrderEquiv_tmul]
  exact (LinearMap.congr_fun hm (ρU u)).trans (compactAction_envelopingAction D hD hfin hP X f u).symm


variable {Y : PairModule P} (F : X.V →ₗ[ℂ] Y.V) (hF : X.Intertwines Y F)

include hF in
private theorem envelopingAction_intertwines (u : U) (v : X.V) :
    F (envelopingAction X u v) = envelopingAction Y u (F v) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | «ι» x => simpa only [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.id_apply] using hF.1 x v
  | algebraMap k => rw [(envelopingAction X).commutes, (envelopingAction Y).commutes]; exact F.map_smul k v
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mul x y hx hy => simp only [map_mul, Module.End.mul_apply, hx, hy]

omit [DecidableEq ι] in
include hF in
private theorem compactAction_intertwines (f : ℛ) (v : X.V) :
    F (compactAction D X f v) = compactAction D Y f (F v) := by
  have hv : Y.coact (F v) = TensorProduct.map F LinearMap.id (X.coact v) :=
    LinearMap.congr_fun hF.2 v
  change F (LinearMap.tensorComponent (f : C⋆).ofConv (X.coact v)) =
    LinearMap.tensorComponent (f : C⋆).ofConv (Y.coact (F v))
  rw [hv, LinearMap.tensorComponent_map, LinearMap.comp_id]

private def tensorAction : U ⊗[ℂ] ℛ →ₗ[ℂ] Module.End ℂ X.V :=
  let Q : ℋw →ₗ[ℂ] algebra D hD hfin P hP :=
    { toFun := q, map_add' := map_add q, map_smul' := map_smul q }
  let A := action D hD hfin hP X
  let R : algebra D hD hfin P hP →ₗ[ℂ] Module.End ℂ X.V :=
    { toFun := A, map_add' := map_add A, map_smul' := map_smul A }
  R.comp (Q.comp 𝓣)

include hF in
/-- An intertwining map of pair modules also intertwines their Hecke actions. -/
theorem action_intertwines (k : algebra D hD hfin P hP) (v : X.V) :
    F (action D hD hfin hP X k v) = action D hD hfin hP Y k (F v) := by
  obtain ⟨k, rfl⟩ := quotient_surjective D hD hfin P hP k
  obtain ⟨x, rfl⟩ := ofTensor_surjective D hD hfin P hP k
  let AX := tensorAction D hD hfin hP X
  let AY := tensorAction D hD hfin hP Y
  change F (AX x v) = AY x (F v)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul u f =>
    have hx := congrArg (fun A : Module.End ℂ X.V ↦ A v) (action_tmul D hD hfin hP X u f)
    have hy := congrArg (fun A : Module.End ℂ Y.V ↦ A (F v)) (action_tmul D hD hfin hP Y u f)
    calc
      _ = F (envelopingAction X u (compactAction D X f v)) := congrArg F hx
      _ = envelopingAction Y u (F (compactAction D X f v)) :=
        envelopingAction_intertwines X F hF u _
      _ = envelopingAction Y u (compactAction D Y f (F v)) :=
        congrArg (envelopingAction Y u) (compactAction_intertwines D X F hF f v)
      _ = _ := hy.symm

end ClassicalFPP.PairHecke

