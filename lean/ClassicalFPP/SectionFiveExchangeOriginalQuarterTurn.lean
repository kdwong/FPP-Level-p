import ClassicalFPP.SectionFiveExchangeOriginalCompactMaps
import ClassicalFPP.SectionFiveQuaternionicOrdinaryUntwistedTensorHom
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.ProductRationalTensorDifferential
import ClassicalFPP.SectionFiveQuaternionicMatrixLieAction
import ClassicalFPP.SectionFiveExchangeComplementWeightSpace

/-! The prescribed negative quarter-turn and the original compact exchange action.

The same original group element used in the Frobenius map conjugates the
untwisted diagonal compact tangent to the specified sign-conjugate tangent.
Draft awaiting its first examination.
-/

noncomputable section
open Matrix LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra 2 2
local notation "ε" => ClassicalFPP.SectionSix.signaturePlaneSign (Fin 2) (Fin 2)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair 2 2
local notation "C" => quaternionicSymplecticComplexification ε (ClassicalFPP.SectionSix.signaturePlaneSign_square _ _)
local notation "E" => quaternionicCompactBlockCoordinates (Fin 2) (Fin 2)
local notation "D" => quaternionicCompactProductDefiningLieEquiv 2 2
local notation "Q" => symplecticSignConjugatingElement (Fin 2)

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : CommRing (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2) :=
  inferInstance
private local instance : Algebra ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2) :=
  inferInstance
private local instance : Module ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2) :=
  Algebra.toModule
private local instance : HopfAlgebra ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2) :=
  inferInstance

private local instance : AddCommMonoid (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommMonoid
private local instance : AddCommGroup (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommGroup
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (ClassicalFPP.SectionSix.signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g :=
  isKilling_complexification (L := quaternionicSymplecticRealLie ε)

/-- The untwisted diagonal compact tangent in the same original product. -/
def exchangeOriginalUnsignedCompactTangent (e : Fin 2 ≃ Fin 2) :
    exchangeLie →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ B :=
  (D).symm.toLieHom.comp ((symplecticCoordinateLieEquiv e).toLieHom.prod
    (symplecticCoordinateLieEquiv e).toLieHom)

/-- The fixed original compact point acting by the identity on the
positive factor and by the prescribed quarter-turn on the negative factor. -/
def exchangeOriginalQuarterTurnPoint : WithConv (B →ₐ[ℂ] ℂ) :=
  toConv (quaternionicCompactProductComplexEval 2 2 1 Q)

local notation "k" => exchangeOriginalQuarterTurnPoint

private theorem quarterTurnPoint_blocks :
    (E) (quaternionicCompactProductPoints 2 2 k).val =
      Matrix.fromBlocks 1 0 0 (Q).val := by
  change (E) (rationalDefiningPointMatrix (quaternionicCompactProductDefining 2 2) k) = _
  rw [rationalDefiningPointMatrix_eq, quaternionicCompactProductDefining_coefficients]
  exact quaternionicCompactProductComplexEval_blocks 2 2 1 Q

private theorem original_tangent_blocks
    (Y : LieAlgebra.Symplectic.sp (Fin 2) ℂ × LieAlgebra.Symplectic.sp (Fin 2) ℂ) :
    (E) (((C) (quaternionicCompactOriginalTangentInclusion 2 2 ((D).symm Y))).val) =
      Matrix.fromBlocks Y.1.val 0 0 Y.2.val := by
  rw [quaternionicCompactOriginalTangentInclusion_matrix, AlgEquiv.apply_symm_apply,
    LieEquiv.apply_symm_apply]

private theorem original_tangent_coordinates
    (Y : LieAlgebra.Symplectic.sp (Fin 2) ℂ × LieAlgebra.Symplectic.sp (Fin 2) ℂ) :
    (coordinateTangentMap (productCoordinateInl (quaternionicCompactCoordinateAlgebra 2)
        (quaternionicCompactCoordinateAlgebra 2)) ((D).symm Y),
      coordinateTangentMap (productCoordinateInr (quaternionicCompactCoordinateAlgebra 2)
        (quaternionicCompactCoordinateAlgebra 2)) ((D).symm Y)) =
      ((quaternionicCompactDefiningLieEquiv 2).symm Y.1,
        (quaternionicCompactDefiningLieEquiv 2).symm Y.2) := by
  apply ((quaternionicCompactDefiningLieEquiv 2).toLinearEquiv.prodCongr
    (quaternionicCompactDefiningLieEquiv 2).toLinearEquiv).injective
  change (D) ((D).symm Y) =
    (quaternionicCompactDefiningLieEquiv 2 ((quaternionicCompactDefiningLieEquiv 2).symm Y.1),
      quaternionicCompactDefiningLieEquiv 2 ((quaternionicCompactDefiningLieEquiv 2).symm Y.2))
  simp only [LieEquiv.apply_symm_apply]

private theorem quarterTurn_lie_intertwines (Y : exchangeLie) :
    (Q).val * Y.val = (exchangeSignLieEquiv (Fin 2) Y).val * (Q).val := by
  rw [exchangeSignLieEquiv_val]
  change (Complex.I • symplecticSignMatrix (Fin 2) ℂ) * Y.val =
    (symplecticSignMatrix (Fin 2) ℂ * Y.val * symplecticSignMatrix (Fin 2) ℂ) *
      (Complex.I • symplecticSignMatrix (Fin 2) ℂ)
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [Matrix.mul_assoc, symplecticSignMatrix_square, Matrix.mul_one]

set_option maxRecDepth 2000 in
/-- Conjugation by the exact fixed negative quarter-turn carries the
untwisted diagonal tangent to the original prescribed exchange tangent. -/
theorem exchangeOriginalQuarterTurn_conjugate_tangent
    (e : Fin 2 ≃ Fin 2) (X : exchangeLie) :
    conjugateTangent k (exchangeOriginalUnsignedCompactTangent e X) =
      exchangeOriginalCompactTangent e X := by
  let Y := symplecticCoordinateLieEquiv e X
  let A := (quaternionicCompactProductPoints 2 2 k).val
  let A' := (quaternionicCompactProductPoints 2 2 k⁻¹).val
  let Z := quaternionicCompactOriginalTangentInclusion 2 2
    (exchangeOriginalUnsignedCompactTangent e X)
  let Z' := quaternionicCompactOriginalTangentInclusion 2 2
    (exchangeOriginalCompactTangent e X)
  have hA : (E) A = Matrix.fromBlocks 1 0 0 (Q).val := quarterTurnPoint_blocks
  have hZ : (E) ((C) Z).val = Matrix.fromBlocks Y.val 0 0 Y.val :=
    original_tangent_blocks (Y, Y)
  have hZ' : (E) ((C) Z').val =
      Matrix.fromBlocks Y.val 0 0 (exchangeSignLieEquiv (Fin 2) Y).val :=
    original_tangent_blocks (Y, exchangeSignLieEquiv (Fin 2) Y)
  have hAZ : A * ((C) Z).val = ((C) Z').val * A := by
    apply (E).injective
    rw [map_mul, map_mul, hA, hZ, hZ']
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, quarterTurn_lie_intertwines]
  have hAA' : A * A' = 1 := by
    change ((quaternionicCompactProductPoints 2 2 k) *
      (quaternionicCompactProductPoints 2 2 k⁻¹)).val = 1
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hcov := (P).pairCoordinates.inclusion_conjugateTangent
    (P).preservesBracket (P).adjoint_differential
    (LieAlgebra.center_eq_bot (R := ℂ) (L := g)) k
    (exchangeOriginalUnsignedCompactTangent e X)
  apply quaternionicCompactOriginalTangentInclusion_injective 2 2
  change (P).pairCoordinates.inclusion
    (conjugateTangent k (exchangeOriginalUnsignedCompactTangent e X)) = Z'
  rw [← hcov]
  apply (C).injective
  apply Subtype.ext
  have hmat : A * ((C) Z).val * A' = ((C) Z').val := by
    rw [hAZ, Matrix.mul_assoc, hAA', Matrix.mul_one]
  exact (quaternionicCompactOriginalAdjoint_atPoint 2 2 k Z).trans hmat

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The untwisted restriction of the original rational compact differential. -/
def exchangeOriginalUnsignedCompactAction (c : TauCeti.Comodule ℂ B V)
    (e : Fin 2 ≃ Fin 2) : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ V :=
  letI := c
  (lieAction V).comp (exchangeOriginalUnsignedCompactTangent e)

/-- The same fixed quarter-turn on every original rational compact module. -/
def exchangeOriginalQuarterTurn (c : TauCeti.Comodule ℂ B V) : V ≃ₗ[ℂ] V where
  __ := atPoint (k).ofConv c
  invFun := atPoint (k⁻¹).ofConv c
  left_inv v := by
    change atPoint (k⁻¹).ofConv c (atPoint (k).ofConv c v) = v
    rw [← atPoint_convMul c k⁻¹ k, inv_mul_cancel, atPoint_convOne]
  right_inv v := by
    change atPoint (k).ofConv c (atPoint (k⁻¹).ofConv c v) = v
    rw [← atPoint_convMul c k k⁻¹, mul_inv_cancel, atPoint_convOne]

/-- The original compact differential is intertwined by the prescribed
quarter-turn, by the existing rational tangent-conjugation theorem. -/
theorem exchangeOriginalQuarterTurn_action (c : TauCeti.Comodule ℂ B V)
    (e : Fin 2 ≃ Fin 2) (X : exchangeLie) (v : V) :
    exchangeOriginalCompactAction c e X (exchangeOriginalQuarterTurn c v) =
      exchangeOriginalQuarterTurn c (exchangeOriginalUnsignedCompactAction c e X v) := by
  letI := c
  have h := lieAction_conjugate_atPoint c k (exchangeOriginalUnsignedCompactTangent e X) v
  have ht := congrArg (fun T : AlgebraicGroupLieAlgebra ℂ B ↦
    lieAction V T (atPoint (k).ofConv c v))
    (exchangeOriginalQuarterTurn_conjugate_tangent e X)
  exact ht.symm.trans h

set_option maxHeartbeats 540000 in
/-- An original rational compact map, composed with the same fixed
quarter-turn, intertwines the untwisted exchange differential with the
specified original ambient action. -/
theorem exchangeOriginalCompactMap_untwisted
    (c : TauCeti.Comodule ℂ B V) (S : Representations (P).pairCoordinates)
    (j : letI := c; letI := S.coaction; Hom ℂ B V S.V)
    (e : Fin 2 ≃ Fin 2) (X : exchangeLie) (v : V) :
    S.action (exchangeOriginalLieHom e X.val) (j (exchangeOriginalQuarterTurn c v)) =
      j (exchangeOriginalQuarterTurn c (exchangeOriginalUnsignedCompactAction c e X v)) := by
  letI := c
  letI : TauCeti.Comodule ℂ B S.V := S.coaction
  have h := exchangeOriginalCompactMap_intertwines S j e X (exchangeOriginalQuarterTurn c v)
  exact h.trans (congrArg j.toLinearMap (exchangeOriginalQuarterTurn_action c e X v))

/-- On the original external tensor, the constructed comparison is
exactly the negative-factor map occurring in the established untwisted
Frobenius map, with no new conjugating element or choice. -/
theorem exchangeOriginalQuarterTurn_tensor
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (a : RationalRepresentation (quaternionicCompactCoordinateAlgebra 2) U)
    (b : RationalRepresentation (quaternionicCompactCoordinateAlgebra 2) W)
    (w : U ⊗[ℂ] W) :
    exchangeOriginalQuarterTurn (productRationalTensor a b) w =
      TensorProduct.map LinearMap.id (quaternionicCompactSymplecticRepresentation 2 b Q) w := by
  change atPoint (quaternionicCompactProductComplexEval 2 2 1 Q)
    (productRationalTensor a b) w = _
  simpa only [map_one, Module.End.one_eq_id] using
    quaternionicTensor_at_symplectic_point 2 2 a b 1 Q w

set_option maxHeartbeats 400000 in
/-- The untwisted tangent differentiates to the exact sum of the two
original matrix actions, by the established product differentiation theorem. -/
theorem exchangeOriginalUnsignedCompactTangent_tensor_tmul
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (a : RationalRepresentation (quaternionicCompactCoordinateAlgebra 2) U)
    (b : RationalRepresentation (quaternionicCompactCoordinateAlgebra 2) W)
    (e : Fin 2 ≃ Fin 2) (X : exchangeLie) (u : U) (w : W) :
    (letI := productRationalTensor a b; lieAction (U ⊗[ℂ] W))
        (exchangeOriginalUnsignedCompactTangent e X) (u ⊗ₜ[ℂ] w) =
      quaternionicCompactMatrixLieHom 2 a (symplecticCoordinateLieEquiv e X) u ⊗ₜ[ℂ] w +
        u ⊗ₜ[ℂ] quaternionicCompactMatrixLieHom 2 b (symplecticCoordinateLieEquiv e X) w := by
  letI := a
  letI := b
  letI := productRationalTensor a b
  let Y := symplecticCoordinateLieEquiv e X
  have h : coactComponent
        (tangentFunctional B (exchangeOriginalUnsignedCompactTangent e X)) (u ⊗ₜ[ℂ] w) =
      coactComponent (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2)
        (coordinateTangentMap (productCoordinateInl (quaternionicCompactCoordinateAlgebra 2)
          (quaternionicCompactCoordinateAlgebra 2)) (exchangeOriginalUnsignedCompactTangent e X))) u
        ⊗ₜ[ℂ] w +
      u ⊗ₜ[ℂ] coactComponent (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2)
        (coordinateTangentMap (productCoordinateInr (quaternionicCompactCoordinateAlgebra 2)
          (quaternionicCompactCoordinateAlgebra 2)) (exchangeOriginalUnsignedCompactTangent e X))) w := by
    exact pushed_tensor_differential
      (B₁ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2)
      (B₂ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2)
      («C» := B) (U := U) (V := W) a b
      (productCoordinateInl (quaternionicCompactCoordinateAlgebra 2)
        (quaternionicCompactCoordinateAlgebra 2))
      (productCoordinateInr (quaternionicCompactCoordinateAlgebra 2)
        (quaternionicCompactCoordinateAlgebra 2))
      (exchangeOriginalUnsignedCompactTangent e X) u w
  have hcoord :
      (coordinateTangentMap (productCoordinateInl (quaternionicCompactCoordinateAlgebra 2)
          (quaternionicCompactCoordinateAlgebra 2)) (exchangeOriginalUnsignedCompactTangent e X),
        coordinateTangentMap (productCoordinateInr (quaternionicCompactCoordinateAlgebra 2)
          (quaternionicCompactCoordinateAlgebra 2)) (exchangeOriginalUnsignedCompactTangent e X)) =
        ((quaternionicCompactDefiningLieEquiv 2).symm Y,
          (quaternionicCompactDefiningLieEquiv 2).symm Y) :=
    original_tangent_coordinates (Y, Y)
  have hl := congrArg
    (fun T : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2) ↦
      coactComponent (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2) T) u)
    (congrArg Prod.fst hcoord)
  have hr := congrArg
    (fun T : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2) ↦
      coactComponent (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2) T) w)
    (congrArg Prod.snd hcoord)
  have hsum := congrArg₂ (fun a : U ↦ fun b : W ↦ a ⊗ₜ[ℂ] w + u ⊗ₜ[ℂ] b) hl hr
  simpa only [Y, quaternionicCompactMatrixLieHom, LieHom.comp_apply,
    LieEquiv.coe_toLieHom, lieAction_apply] using
    h.trans hsum

/-- The prescribed quarter-turn intertwines the complete untwisted
tensor action used in the local classification with the original compact
exchange action. The equality holds on the whole tensor product. -/
theorem exchangeOriginalQuarterTurn_tensor_action
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (a : RationalRepresentation (quaternionicCompactCoordinateAlgebra 2) U)
    (b : RationalRepresentation (quaternionicCompactCoordinateAlgebra 2) W)
    (e : Fin 2 ≃ Fin 2) (X : exchangeLie) (w : U ⊗[ℂ] W) :
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin 2) ℂ) U :=
      LieRingModule.compLieHom U (quaternionicCompactMatrixLieHom 2 a)
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin 2) ℂ) U :=
      LieModule.compLieHom U (quaternionicCompactMatrixLieHom 2 a)
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin 2) ℂ) W :=
      LieRingModule.compLieHom W (quaternionicCompactMatrixLieHom 2 b)
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin 2) ℂ) W :=
      LieModule.compLieHom W (quaternionicCompactMatrixLieHom 2 b)
    exchangeOriginalCompactAction (productRationalTensor a b) e X
        (exchangeOriginalQuarterTurn (productRationalTensor a b) w) =
      exchangeOriginalQuarterTurn (productRationalTensor a b)
        (exchangeTensorCompactAction (p := 1) (q := 1) (V := U) (W := W)
          (symplecticCoordinateLieEquiv e X, symplecticCoordinateLieEquiv e X) w) := by
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin 2) ℂ) U :=
    LieRingModule.compLieHom U (quaternionicCompactMatrixLieHom 2 a)
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin 2) ℂ) U :=
    LieModule.compLieHom U (quaternionicCompactMatrixLieHom 2 a)
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin 2) ℂ) W :=
    LieRingModule.compLieHom W (quaternionicCompactMatrixLieHom 2 b)
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin 2) ℂ) W :=
    LieModule.compLieHom W (quaternionicCompactMatrixLieHom 2 b)
  rw [exchangeOriginalQuarterTurn_action]
  apply congrArg (exchangeOriginalQuarterTurn (productRationalTensor a b))
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => exact exchangeOriginalUnsignedCompactTangent_tensor_tmul a b e X u v

end ClassicalFPP.SectionFive
