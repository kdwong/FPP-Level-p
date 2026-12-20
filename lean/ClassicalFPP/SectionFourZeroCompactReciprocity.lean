import ClassicalFPP.OrdinaryCompactReciprocity
import ClassicalFPP.SectionFourMovingSignEvaluation
import ClassicalFPP.RationalCompactPairModule

/-! Compact reciprocity for the actual minimal real symplectic parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- For the actual minimal real parabolic, evaluation at the identity
identifies every compact multiplicity space with the space of maps from
the compact type to the prescribed finite Cartan representation. -/
theorem zeroPrincipal_exists_evaluationEquiv {V : Type} [AddCommGroup V] [Module ℂ V]
    {n : ℕ}
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra n : Type)) V)
    (Z : PairModule (zeroSignCartanPair n)) (ν : Module.Dual ℂ (Fin n → ℂ)) :
    let N := originalZeroFinePrincipalData n
    let X := N.principal Z ν
    let _ := c
    let _ := X.coaction
    let _ : TauCeti.Comodule ℂ (ZeroSignCoordinateAlgebra n) V :=
      Corestrict (zeroSignRestriction n).toCoalgHom
    let _ := Z.coaction
    ∃ F : Hom ℂ (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra n : Type)) V X.V ≃ₗ[ℂ]
        Hom ℂ (ZeroSignCoordinateAlgebra n) V Z.V,
      ∀ f v, F f v =
        N.induction.parameterEvaluation (originalSymplecticCartanPair n).preservesBracket
          (N.split.character ν) Z (f v) := by
  intro N X
  let K := originalSymplecticCartanPair n
  let I := N.induction
  let χ := N.split.character ν
  let W := pairCharacterTwist χ (I.inflationFunctor.obj Z)
  let A := ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra n : Type)
  let C := ZeroSignCoordinateAlgebra n
  let _ := c
  let _ := X.coaction
  let _ : TauCeti.Comodule ℂ C V := Corestrict (zeroSignRestriction n).toCoalgHom
  let e := I.parameterEvaluationCompactHom K.preservesBracket χ Z c
  have hi : Function.Injective e := by
    apply I.parameterEvaluationCompactHom_injective
    change (zeroSplitParabolic n).toSubmodule ⊔ K.inclusion.range.toSubmodule = ⊤
    rw [K.range_eq_fixed]
    exact zeroSplitParabolic_tangent_sum
  have hs : Function.Surjective e := by
    let hA := compactCoordinateAlgebraicPointsSeparate n
    let U := K.compactRationalModule hA c
    have hinter (x : zeroSplitParabolic n) (hx : x.val ∈ K.k) :
        x ∈ (zeroSplitParabolicPair n).inclusion.range := by
      have hz : x.val = 0 := Submodule.disjoint_def.mp zeroSplitParabolic_tangent_disjoint
        x.val x.property hx
      have h : x = 0 := Subtype.ext hz
      exact ⟨0, (map_zero _).trans h.symm⟩
    exact I.parameterEvaluationCompactHom_surjective K.preservesBracket χ Z
      K.k (K.compactLiePair hA) U (K.compactLiePair_inclusion hA) (K.compactLiePair_adjoint hA)
      K.adjoint_differential (zeroSign_algebraicPointsSeparate n)
      zeroSplitParabolic_tangent_sum hinter
  have he : ∃ F : let _ := W.coaction; Hom ℂ A V X.V ≃ₗ[ℂ] Hom ℂ C V W.V,
      ∀ f v, F f v = I.parameterEvaluation K.preservesBracket χ Z (f v) :=
    ⟨LinearEquiv.ofBijective e ⟨hi, hs⟩, fun _ _ ↦ rfl⟩
  have hc : W.coaction = Z.coaction :=
    I.parameterFibre_coaction_eq χ Z (N.split.compact_trivial ν)
  rw [hc] at he
  exact he

end ClassicalFPP.SectionFour
