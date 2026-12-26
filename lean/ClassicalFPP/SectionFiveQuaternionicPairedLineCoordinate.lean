import ClassicalFPP.ProductCoordinateBialgebra
import ClassicalFPP.SectionFiveQuaternionicLineRestrictionTangent
import ClassicalFPP.SectionFiveQuaternionicCompactProductLeviEvaluation
import ClassicalFPP.SectionFourRationalProductTangent
import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights

/-! Rational restriction to the same prescribed line in the two original factors. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra

variable (p q : ℕ) (i : Fin p) (j : Fin q)
local notation "C₁" => quaternionicCompactCoordinateAlgebra p
local notation "C₂" => quaternionicCompactCoordinateAlgebra q
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The paired line restriction is the established rational product
restriction of the two original coordinate-line inclusions. -/
def quaternionicPairedLineCoordinate :
    (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐc[ℂ] B :=
  productCoordinateLift C₁ C₂ (quaternionicCompactLineRestriction p i)
    (quaternionicCompactLineRestriction q j)

theorem quaternionicPairedLineCoordinate_left :
    (quaternionicPairedLineCoordinate p q i j).comp (productCoordinateInl C₁ C₂) =
      quaternionicCompactLineRestriction p i := by
  apply DFunLike.ext
  intro x
  change quaternionicPairedLineCoordinate p q i j (productCoordinateInl C₁ C₂ x) = _
  rw [← productCoordinateTensorEquiv_inl, quaternionicPairedLineCoordinate,
    productCoordinateLift_tmul, map_one, mul_one]

theorem quaternionicPairedLineCoordinate_right :
    (quaternionicPairedLineCoordinate p q i j).comp (productCoordinateInr C₁ C₂) =
      quaternionicCompactLineRestriction q j := by
  apply DFunLike.ext
  intro x
  change quaternionicPairedLineCoordinate p q i j (productCoordinateInr C₁ C₂ x) = _
  rw [← productCoordinateTensorEquiv_inr, quaternionicPairedLineCoordinate,
    productCoordinateLift_tmul, map_one, one_mul]

/-- At every complex point the paired rational restriction is the
literal pair of prescribed symplectic line inclusions. -/
theorem quaternionicPairedLineCoordinate_point (g : Matrix.symplecticGroup (Fin 1) ℂ) :
    (quaternionicCompactComplexEval 1 g).comp (quaternionicPairedLineCoordinate p q i j).toAlgHom =
      quaternionicCompactProductComplexEval p q
        (symplecticLineInclusion (Fin p) ℂ i g) (symplecticLineInclusion (Fin q) ℂ j g) := by
  let f := (quaternionicCompactComplexEval 1 g).comp (quaternionicPairedLineCoordinate p q i j).toAlgHom
  let h := quaternionicCompactProductComplexEval p q
    (symplecticLineInclusion (Fin p) ℂ i g) (symplecticLineInclusion (Fin q) ℂ j g)
  have hl : f.comp (productCoordinateInl C₁ C₂).toAlgHom =
      h.comp (productCoordinateInl C₁ C₂).toAlgHom := by
    rw [quaternionicCompactProductComplexEval_left]
    change (quaternionicCompactComplexEval 1 g).comp
      ((quaternionicPairedLineCoordinate p q i j).comp (productCoordinateInl C₁ C₂)).toAlgHom = _
    rw [quaternionicPairedLineCoordinate_left,
      quaternionicCompactLineRestriction_toAlgHom, quaternionicCompactLineCoordinate_point,
      quaternionicCompactSymplecticPointHom_eval]
  have hr : f.comp (productCoordinateInr C₁ C₂).toAlgHom =
      h.comp (productCoordinateInr C₁ C₂).toAlgHom := by
    rw [quaternionicCompactProductComplexEval_right]
    change (quaternionicCompactComplexEval 1 g).comp
      ((quaternionicPairedLineCoordinate p q i j).comp (productCoordinateInr C₁ C₂)).toAlgHom = _
    rw [quaternionicPairedLineCoordinate_right,
      quaternionicCompactLineRestriction_toAlgHom, quaternionicCompactLineCoordinate_point,
      quaternionicCompactSymplecticPointHom_eval]
  let E := productCoordinateTensorEquiv C₁ C₂
  have he : f.comp E.toAlgHom = h.comp E.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro x
      change f (E (x ⊗ₜ[ℂ] 1)) = h (E (x ⊗ₜ[ℂ] 1))
      rw [productCoordinateTensorEquiv_inl]
      exact AlgHom.congr_fun hl x
    · apply AlgHom.ext
      intro x
      change f (E (1 ⊗ₜ[ℂ] x)) = h (E (1 ⊗ₜ[ℂ] x))
      rw [productCoordinateTensorEquiv_inr]
      exact AlgHom.congr_fun hr x
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := E.surjective x
  exact AlgHom.congr_fun he y

/-- The positive tangent of the paired restriction is the original
long-root inclusion, with the established normalization. -/
theorem quaternionicPairedLineCoordinate_tangent_left
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    quaternionicCompactDefiningLieEquiv p
      (coordinateTangentMap (productCoordinateInl C₁ C₂)
        (coordinateTangentMap (quaternionicPairedLineCoordinate p q i j)
          (quaternionicCompactLineTangentHom X))) = minusculeLineLieHom i X := by
  have hc := LieHom.congr_fun
    (coordinateTangentMap_comp (productCoordinateInl C₁ C₂) (quaternionicPairedLineCoordinate p q i j))
    (quaternionicCompactLineTangentHom X)
  have he := congrArg (fun t ↦ coordinateTangentMap t (quaternionicCompactLineTangentHom X))
    (quaternionicPairedLineCoordinate_left p q i j)
  exact (congrArg (quaternionicCompactDefiningLieEquiv p) (hc.symm.trans he)).trans
    (quaternionicCompactLineRestriction_tangent p i X)

/-- The negative tangent is the same original long-root inclusion.
No conjugation or change of the rank-one generators is introduced. -/
theorem quaternionicPairedLineCoordinate_tangent_right
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    quaternionicCompactDefiningLieEquiv q
      (coordinateTangentMap (productCoordinateInr C₁ C₂)
        (coordinateTangentMap (quaternionicPairedLineCoordinate p q i j)
          (quaternionicCompactLineTangentHom X))) = minusculeLineLieHom j X := by
  have hc := LieHom.congr_fun
    (coordinateTangentMap_comp (productCoordinateInr C₁ C₂) (quaternionicPairedLineCoordinate p q i j))
    (quaternionicCompactLineTangentHom X)
  have he := congrArg (fun t ↦ coordinateTangentMap t (quaternionicCompactLineTangentHom X))
    (quaternionicPairedLineCoordinate_right p q i j)
  exact (congrArg (quaternionicCompactDefiningLieEquiv q) (hc.symm.trans he)).trans
    (quaternionicCompactLineRestriction_tangent q j X)

/-- On the literal original tensor, differentiation of the paired
rational line action is the sum of the two original long-root actions. -/
theorem quaternionicPairedLineTensor_differential
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (a : RationalRepresentation (quaternionicCompactCoordinateAlgebra p) U)
    (b : RationalRepresentation (quaternionicCompactCoordinateAlgebra q) V)
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (w : U ⊗[ℂ] V) :
    letI := corestrictRationalComodule (quaternionicPairedLineCoordinate p q i j).toCoalgHom
      (productRationalTensor a b)
    coactComponent (tangentFunctional B (quaternionicCompactLineTangentHom X)) w =
      TensorProduct.map (quaternionicCompactMatrixAction p a (minusculeLineLieHom i X))
        LinearMap.id w +
      TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction q b (minusculeLineLieHom j X)) w := by
  let t := quaternionicPairedLineCoordinate p q i j
  let D := quaternionicCompactLineTangentHom X
  letI := a
  letI := b
  letI := corestrictRationalComodule t.toCoalgHom (productRationalTensor a b)
  have hl : coordinateTangentMap (t.comp (productCoordinateInl C₁ C₂)) D =
      (quaternionicCompactDefiningLieEquiv p).symm (minusculeLineLieHom i X) := by
    have hc := LieHom.congr_fun (coordinateTangentMap_comp (productCoordinateInl C₁ C₂) t) D
    have ht := congrArg (quaternionicCompactDefiningLieEquiv p).symm
      (quaternionicPairedLineCoordinate_tangent_left p q i j X)
    have hm : coordinateTangentMap (productCoordinateInl C₁ C₂) (coordinateTangentMap t D) =
        (quaternionicCompactDefiningLieEquiv p).symm (minusculeLineLieHom i X) := by
      simpa only [LieEquiv.symm_apply_apply] using ht
    exact hc.trans hm
  have hr : coordinateTangentMap (t.comp (productCoordinateInr C₁ C₂)) D =
      (quaternionicCompactDefiningLieEquiv q).symm (minusculeLineLieHom j X) := by
    have hc := LieHom.congr_fun (coordinateTangentMap_comp (productCoordinateInr C₁ C₂) t) D
    have ht := congrArg (quaternionicCompactDefiningLieEquiv q).symm
      (quaternionicPairedLineCoordinate_tangent_right p q i j X)
    have hm : coordinateTangentMap (productCoordinateInr C₁ C₂) (coordinateTangentMap t D) =
        (quaternionicCompactDefiningLieEquiv q).symm (minusculeLineLieHom j X) := by
      simpa only [LieEquiv.symm_apply_apply] using ht
    exact hc.trans hm
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, add_zero]
  | add u v hu hv =>
    simp only [map_add, hu, hv]
    abel
  | tmul u v =>
    have ht : coactComponent (tangentFunctional B D) (u ⊗ₜ[ℂ] v) =
        coactComponent (tangentFunctional (ℂ ⊗[ℝ] C₁)
          (coordinateTangentMap (t.comp (productCoordinateInl C₁ C₂)) D)) u ⊗ₜ[ℂ] v +
        u ⊗ₜ[ℂ] coactComponent (tangentFunctional (ℂ ⊗[ℝ] C₂)
          (coordinateTangentMap (t.comp (productCoordinateInr C₁ C₂)) D)) v :=
      SectionFour.transportedProductRationalTensor_tangent
        (A₁ := C₁) (A₂ := C₂) (U := U) (V := V) a b t D u v
    have hleft : coactComponent (tangentFunctional (ℂ ⊗[ℝ] C₁)
        (coordinateTangentMap (t.comp (productCoordinateInl C₁ C₂)) D)) u =
        quaternionicCompactMatrixAction p a (minusculeLineLieHom i X) u :=
      congrArg (fun E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] C₁) ↦
        coactComponent (tangentFunctional (ℂ ⊗[ℝ] C₁) E) u) hl
    have hright : coactComponent (tangentFunctional (ℂ ⊗[ℝ] C₂)
        (coordinateTangentMap (t.comp (productCoordinateInr C₁ C₂)) D)) v =
        quaternionicCompactMatrixAction q b (minusculeLineLieHom j X) v :=
      congrArg (fun E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] C₂) ↦
        coactComponent (tangentFunctional (ℂ ⊗[ℝ] C₂) E) v) hr
    have he := ht.trans (congrArg₂ (fun x y : U ⊗[ℂ] V ↦ x + y)
      (congrArg (fun x : U ↦ x ⊗ₜ[ℂ] v) hleft)
      (congrArg (fun y : V ↦ u ⊗ₜ[ℂ] y) hright))
    simpa only [TensorProduct.map_tmul, LinearMap.id_apply] using he

end ClassicalFPP.SectionFive
