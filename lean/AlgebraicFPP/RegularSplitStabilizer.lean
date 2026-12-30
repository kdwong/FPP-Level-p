import AlgebraicFPP.OrdinarySplitInduction
import AlgebraicFPP.RegularCentralizerPoint
import AlgebraicFPP.ConnectedCompactCenter

/-! The full algebraic compact stabilizer of a regular split element
acts trivially on its Lie centralizer. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule ABPTV InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H
local notation "O" => compactPair P (u)
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

variable [P.pairCoordinates.Presentation] (K : CompactRealization A) [PreconnectedSpace K.K]
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)
local notation "M" => splitLevi P H

include P hc in
theorem regular_split_abelian (X Y : Z) : ⁅X,Y⁆ = 0 := by
  have hreg : H ∈ regularSet C.h := hc ▸ positive_regular C
  let x : C.h := ⟨X.val,(regular_centralizer C.h hreg _).mpr X.property⟩
  let y : C.h := ⟨Y.val,(regular_centralizer C.h hreg _).mpr Y.property⟩
  exact Subtype.ext (congrArg (fun z : C.h ↦ z.val) (LieModule.IsTrivial.trivial x y))

include K hc in
theorem regular_split_centralizes (p : (B) →ₐ[ℂ] ℂ) (X : Z) :
    atPoint p (M).adjoint X = X := by
  let r := p.comp (u).toAlgHom
  let e := atPointLieEquiv r P.adjoint P.preservesBracket
  have he : e H = H := (atPointLieEquiv_apply _ _ _ _).trans (stabilizer_point P H p)
  have hX : e X.val = X.val :=
    centralizer_pointwise C e (compact_fixesCenter P K r) hc he X.val X.property
  have h := atPoint_natural p (Z).incl.toLinearMap
    (levi_adjoint P (u) H (stabilizer_separates P H) (stabilizer_fixes P H)) X
  apply Subtype.ext
  refine h.symm.trans ?_
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map LinearMap.id (u).toCoalgHom.toLinearMap (P.adjoint.coact X.val)) = X.val
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply]
  exact (atPointLieEquiv_apply r P.adjoint P.preservesBracket X.val).symm.trans hX

include K hc in
theorem regular_split_coaction (X : Z) : (M).adjoint.coact X = X ⊗ₜ[ℂ] (1 : B) := by
  apply tensor_eq_of_separating_functionals (fun p : (B) →ₐ[ℂ] ℂ ↦ p.toLinearMap)
    (stabilizer_separates P H)
  intro p
  rw [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
  exact regular_split_centralizes P H K C hc p X

end ClassicalFPP.OrdinaryGrading
