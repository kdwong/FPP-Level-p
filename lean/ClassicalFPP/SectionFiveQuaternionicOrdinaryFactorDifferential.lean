import ClassicalFPP.SectionFiveQuaternionicOrdinaryLineLift
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFullCoefficientCoordinates
import ClassicalFPP.SectionFiveQuaternionicSymmetricTensorPrimitive

/-! The independent Levi operators are the previously prescribed compact sl2 operators. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

private theorem symmetricPowerComodule_derivation
    {B V : Type*} [CommRing B] [Bialgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : TauCeti.Comodule ℂ B V) (hB : AlgebraicPointsSeparate B)
    (k : ℕ) (D : AlgebraicGroupLieAlgebra ℂ B) (z : Sym[ℂ]^k V) :
    letI := d
    let T := coactComponent (M := V) (tangentFunctional B D)
    letI := symmetricPowerComodule d hB k
    coactComponent (tangentFunctional B D) z = symmetricPowerDerivation T k z := by
  letI := d
  let T := coactComponent (M := V) (tangentFunctional B D)
  letI := symmetricPowerComodule d hB k
  letI := SymmetricAlgebraCoaction.comodule d
  let f : Hom ℂ B (Sym[ℂ]^k V) (SymmetricAlgebra ℂ V) :=
    ⟨SymmetricPowerAlgebra.inclusion k, symmetricPowerComodule_inclusion d hB k⟩
  apply SymmetricPowerAlgebra.inclusion_injective k
  exact (differential_natural D f z).symm.trans
    ((symmetricAlgebra_differential d D _).trans
      (symmetricPowerDerivation_inclusion T k z).symm)

private theorem symmetricPowerDerivation_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (k : ℕ) (z : Sym[ℂ]^k V) :
    symmetricPowerDerivation (0 : Module.End ℂ V) k z = 0 := by
  apply SymmetricPowerAlgebra.inclusion_injective k
  rw [symmetricPowerDerivation_inclusion, map_zero]
  exact DFunLike.congr_fun (SymmetricAlgebraDerivation.lieHom (V := V)).map_zero _

namespace SectionFive

attribute [local instance] LieRing.ofAssociativeRing

local notation "a" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "B₀" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1

/-- The two defining coordinates of the already prescribed compact sl2 action. -/
def quaternionicCompactLineDefiningMatrix (X : a) : Matrix (Fin 2) (Fin 2) ℂ :=
  let Y := (minusculeLineLieHom (0 : Fin 1) X).val
  !![Y (.inl 0) (.inl 0), Y (.inl 0) (.inr 0);
     Y (.inr 0) (.inl 0), Y (.inr 0) (.inr 0)]

/-- The old compact symmetric-power action is the symmetric differential
of precisely its original two-dimensional defining matrix. -/
theorem quaternionicCompactLineSymmetricLieAction_derivation
    (k : ℕ) (X : a) (z : Sym[ℂ]^k (ℂ × ℂ)) :
    quaternionicCompactLineSymmetricLieAction k X z =
      symmetricPowerDerivation ((LinearEquiv.finTwoArrow ℂ ℂ).conj
        (Matrix.toLinAlgEquiv' (quaternionicCompactLineDefiningMatrix X))) k z := by
  letI := quaternionicCompactLineDefining
  have hdef : coactComponent (M := ℂ × ℂ)
      (tangentFunctional B₀ (quaternionicCompactLineTangentHom X)) =
      (LinearEquiv.finTwoArrow ℂ ℂ).conj
        (Matrix.toLinAlgEquiv' (quaternionicCompactLineDefiningMatrix X)) := by
    apply LinearMap.ext
    intro v
    rw [quaternionicCompactLineDefining_differential]
    simp only [quaternionicCompactLineTangentHom, LieHom.comp_apply,
      LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
    simp [quaternionicCompactLineDefiningMatrix, symplecticLinePairAction,
      LinearEquiv.conj_apply, Matrix.toLinAlgEquiv'_apply, Matrix.toLin'_apply,
      Matrix.mulVec, Fin.sum_univ_two]
  have he := symmetricPowerComodule_derivation quaternionicCompactLineDefining
    (quaternionicCompactAlgebraicPointsSeparate 1) k (quaternionicCompactLineTangentHom X) z
  change quaternionicCompactLineSymmetricLieAction k X z =
    symmetricPowerDerivation _ k z at he
  exact he.trans (congrArg (fun T ↦ symmetricPowerDerivation T k z) hdef)

/-- Each lifted original Levi operator acts on its own symmetric line
by the old compact sl2 action and acts by zero on every other line. -/
theorem quaternionicOrdinaryLineLift_rawLineDifferential
    (s m : ℕ) (i j : Fin s) (k : ℕ) (X : a) (z : Sym[ℂ]^k (ℂ × ℂ)) :
    quaternionicResidualOrdinaryRawLineDifferential s m j k
      (quaternionicOrdinaryLineLift s m i (quaternionicCompactLineDefiningMatrix X)) z =
        if j = i then quaternionicCompactLineSymmetricLieAction k X z else 0 := by
  classical
  rw [quaternionicResidualOrdinaryRawLineDifferential_apply,
    quaternionicOrdinaryLineLift_positiveLineMatrix]
  by_cases h : j = i
  · rw [if_pos h, if_pos h]
    exact (quaternionicCompactLineSymmetricLieAction_derivation k X z).symm
  · rw [if_neg h, if_neg h]
    have hz : (LinearEquiv.finTwoArrow ℂ ℂ).conj
        (Matrix.toLinAlgEquiv' (0 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by simp
    rw [hz]
    exact symmetricPowerDerivation_zero k z

end SectionFive
end ClassicalFPP
