import ClassicalFPP.SectionFiveQuaternionicRationalLine
import ClassicalFPP.SectionFiveMinusculeLineSurjective

/-! The primitive highest vector and irreducibility of the literal rational line coefficient. -/

noncomputable section
open LieAlgebra LieModule TauCeti.Comodule
open Matrix ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
local notation "a" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "b" => TauCeti.slFinTwoBasis ℂ

/-- The prescribed rank-one tangent homomorphism of the original compact line. -/
def quaternionicCompactLineTangentHom : a →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ B :=
  (quaternionicCompactDefiningLieEquiv 1).symm.toLieHom.comp (minusculeLineLieHom (0 : Fin 1))

theorem quaternionicCompactLineTangentHom_surjective :
    Function.Surjective quaternionicCompactLineTangentHom :=
  (quaternionicCompactDefiningLieEquiv 1).symm.surjective.comp minusculeLineLieHom_rank_one_surjective

/-- The rational defining differential in the prescribed pair coordinates. -/
theorem quaternionicCompactLineDefining_differential (D : AlgebraicGroupLieAlgebra ℂ B)
    (z : ℂ × ℂ) :
    letI := quaternionicCompactLineDefining
    coactComponent (tangentFunctional B D) z =
      symplecticLinePairAction (quaternionicCompactDefiningLieEquiv 1 D).val z := by
  letI := quaternionicCompactDefiningRepresentation 1
  letI := quaternionicCompactBlockDefining 1
  letI := quaternionicCompactLineDefining
  let L := LinearEquiv.funCongrLeft ℂ ℂ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin (1 + 1))
  let e := quaternionicCompactLinePairCoordinates
  let f := (transportHom (quaternionicCompactDefiningRepresentation 1) L.symm).comp
    (transportHom (quaternionicCompactBlockDefining 1) e)
  have hf := differential_natural D f z
  change lieAction (Fin (1 + 1) → ℂ) D (L.symm (e z)) =
    L.symm (e (coactComponent (tangentFunctional B D) z)) at hf
  have hb := quaternionicCompactDefining_lieAction_blocks 1 D (L.symm (e z))
  have hy (w : Fin 1 ⊕ Fin 1 → ℂ) :
      (fun j ↦ L.symm w (finSumFinEquiv j)) = w := L.apply_symm_apply w
  rw [hf, hy, hy] at hb
  apply e.injective
  rw [hb]
  funext j
  rcases j with j | j <;> fin_cases j <;>
    simp [minusculeDefiningLieHom, e, quaternionicCompactLinePairCoordinates,
      symplecticLinePairAction, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]

/-- The standard sl2 action on the original rational symmetric-power coefficient. -/
def quaternionicCompactLineSymmetricLieAction (k : ℕ) :
    a →ₗ⁅ℂ⁆ Module.End ℂ (Sym[ℂ]^k (ℂ × ℂ)) :=
  letI := quaternionicCompactLineSymmetric k
  (lieAction (Sym[ℂ]^k (ℂ × ℂ))).comp quaternionicCompactLineTangentHom

/-- The literal highest tensor is primitive of weight k for the prescribed sl2 triple. -/
theorem quaternionicCompactLineSymmetric_primitive (k : ℕ) :
    quaternionicLineComplexHighest k ≠ 0 ∧
      quaternionicCompactLineSymmetricLieAction k (b 2) (quaternionicLineComplexHighest k) =
        (k : ℂ) • quaternionicLineComplexHighest k ∧
      quaternionicCompactLineSymmetricLieAction k (b 0) (quaternionicLineComplexHighest k) = 0 := by
  letI := quaternionicCompactLineDefining
  have hH : coactComponent (tangentFunctional B (quaternionicCompactLineTangentHom (b 2)))
      ((1, 0) : ℂ × ℂ) = (1 : ℂ) • ((1, 0) : ℂ × ℂ) := by
    rw [quaternionicCompactLineDefining_differential]
    change symplecticLinePairAction
      ((quaternionicCompactDefiningLieEquiv 1)
        ((quaternionicCompactDefiningLieEquiv 1).symm (minusculeLineLieHom 0 (b 2)))).val _ = _
    rw [LieEquiv.apply_symm_apply, minusculeLineLieHom_basis]
    simp [minusculeDiagonal, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
      symplecticLinePairAction]
  have hE : coactComponent (tangentFunctional B (quaternionicCompactLineTangentHom (b 0)))
      ((1, 0) : ℂ × ℂ) = (0 : ℂ) • ((1, 0) : ℂ × ℂ) := by
    rw [quaternionicCompactLineDefining_differential]
    change symplecticLinePairAction
      ((quaternionicCompactDefiningLieEquiv 1)
        ((quaternionicCompactDefiningLieEquiv 1).symm (minusculeLineLieHom 0 (b 0)))).val _ = _
    rw [LieEquiv.apply_symm_apply, minusculeLineLieHom_basis]
    simp [minusculeLongRoot, SectionFour.symplecticUpper, SectionFour.symmetricRoot,
      symplecticLinePairAction]
  refine ⟨quaternionicLineComplexHighest_ne_zero k, ?_, ?_⟩
  · simpa only [quaternionicCompactLineSymmetricLieAction, quaternionicCompactLineSymmetric,
      LieHom.comp_apply, lieAction_apply, quaternionicLineComplexHighest, mul_one] using
      symmetricPower_differential_pure quaternionicCompactLineDefining
        (quaternionicCompactAlgebraicPointsSeparate 1) k
        (quaternionicCompactLineTangentHom (b 2)) (1, 0) 1 hH
  · simpa only [quaternionicCompactLineSymmetricLieAction, quaternionicCompactLineSymmetric,
      LieHom.comp_apply, lieAction_apply, quaternionicLineComplexHighest, mul_zero, zero_smul] using
      symmetricPower_differential_pure quaternionicCompactLineDefining
        (quaternionicCompactAlgebraicPointsSeparate 1) k
        (quaternionicCompactLineTangentHom (b 0)) (1, 0) 0 hE

/-- The literal rational symmetric power is irreducible for the prescribed
sl2 action, in every degree, including zero. -/
theorem quaternionicCompactLineSymmetric_lieIrreducible (k : ℕ) :
    let d := quaternionicCompactLineSymmetricLieAction k
    letI : LieRingModule a (Sym[ℂ]^k (ℂ × ℂ)) := LieRingModule.compLieHom _ d
    letI : LieModule ℂ a (Sym[ℂ]^k (ℂ × ℂ)) := LieModule.compLieHom _ d
    LieModule.IsIrreducible ℂ a (Sym[ℂ]^k (ℂ × ℂ)) := by
  letI := quaternionicCompactLineSymmetric k
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Module.Finite.equiv (quaternionicCompactDefiningLieEquiv 1).toLinearEquiv.symm
  let d := quaternionicCompactLineSymmetricLieAction k
  letI : LieRingModule (AlgebraicGroupLieAlgebra ℂ B) (Sym[ℂ]^k (ℂ × ℂ)) :=
    LieRingModule.compLieHom _ (lieAction (Sym[ℂ]^k (ℂ × ℂ)))
  letI : LieModule ℂ (AlgebraicGroupLieAlgebra ℂ B) (Sym[ℂ]^k (ℂ × ℂ)) :=
    LieModule.compLieHom _ (lieAction (Sym[ℂ]^k (ℂ × ℂ)))
  letI := lieIrreducible_of_simple_of_connected
    (quaternionicCompactAlgebraicPointsSeparate 1) (quaternionicCompactCoordinate_connected 1)
    (quaternionicCompactLineSymmetric_simple k)
  letI : Nontrivial (Sym[ℂ]^k (ℂ × ℂ)) := (quaternionicCompactLineSymmetric_simple k).1
  letI : LieRingModule a (Sym[ℂ]^k (ℂ × ℂ)) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ a (Sym[ℂ]^k (ℂ × ℂ)) := LieModule.compLieHom _ d
  apply LieModule.IsIrreducible.mk
  intro N hN
  let S : LieSubmodule ℂ (AlgebraicGroupLieAlgebra ℂ B) (Sym[ℂ]^k (ℂ × ℂ)) :=
    { N.toSubmodule with
      lie_mem := by
        intro D v hv
        obtain ⟨X, rfl⟩ := quaternionicCompactLineTangentHom_surjective D
        exact N.lie_mem (x := X) hv }
  rcases eq_bot_or_eq_top S with hs | hs
  · have he : S.toSubmodule = ⊥ := congrArg
      (fun T : LieSubmodule ℂ (AlgebraicGroupLieAlgebra ℂ B) (Sym[ℂ]^k (ℂ × ℂ)) ↦ T.toSubmodule) hs
    exact (hN (LieSubmodule.toSubmodule_injective he)).elim
  · have he : S.toSubmodule = ⊤ := congrArg
      (fun T : LieSubmodule ℂ (AlgebraicGroupLieAlgebra ℂ B) (Sym[ℂ]^k (ℂ × ℂ)) ↦ T.toSubmodule) hs
    exact LieSubmodule.toSubmodule_injective he

end ClassicalFPP.SectionFive
