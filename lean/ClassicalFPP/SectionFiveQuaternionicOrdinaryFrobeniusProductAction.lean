import ClassicalFPP.SectionFiveQuaternionicOrdinarySymplecticAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProductRestriction
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The original Frobenius map intertwines the exact prescribed symplectic product. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
  quaternionicLieCentralizerHopfIdeal quaternionicResidualOrdinarySymmetricCoefficient
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "IndCoord" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : CommRing IndCoord := inferInstance
private local instance : Algebra ℂ IndCoord := inferInstance
private local instance : Module ℂ IndCoord := Algebra.toModule
private local instance : HopfAlgebra ℂ IndCoord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- Pullback of an actual inducing product point is the original
product point, including the specified negative sign conjugation. -/
theorem quaternionicOrdinaryCompactProductEval_comp_restriction
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) :
    (quaternionicOrdinaryCompactProductEval s m d g).comp (r).toAlgHom =
      quaternionicCompactProductComplexEval (s + m) s
        (quaternionicOrdinaryCompactProductHom s m ℂ g).1
        (quaternionicOrdinaryCompactProductHom s m ℂ g).2 := by
  apply quaternionicCompactProductCoordinate_ext (s + m) s
  exact (quaternionicOrdinaryCompactProductEval_matrix s m d g).trans
    (quaternionicOrdinaryCompactProductComplexEval_matrix s m g).symm

/-- Every original rational Frobenius map, expressed in the prescribed
coefficient coordinates, intertwines every complex point of the actual
inducing product. The residual factor acts trivially on the coefficient. -/
theorem quaternionicResidualOrdinaryHom_at_symplectic_product
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) (lam : Weight s) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    ∀ (f : Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V)
      (g : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ)
      (v : Fin δ.dim → ℂ),
      quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
        (f (atPoint (quaternionicCompactProductComplexEval (s + m) s
          (quaternionicOrdinaryCompactProductHom s m ℂ g).1
          (quaternionicOrdinaryCompactProductHom s m ℂ g).2) δ.action v)) =
        PiTensorProduct.map (fun i ↦ symmetricPowerLinearMap
          (symplecticLinePairAction (g.1 i).val) (lam i))
          (quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam (f v)) := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  intro f g v
  let p := quaternionicOrdinaryCompactProductEval s m d g
  let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
  have hpoint := quaternionicOrdinaryCompactProductEval_comp_restriction s m g
  have hsource := SectionFour.pairCoordinate_corestrict_atPoint (r) δ.action p v
  have hn := atPoint_natural p f.toLinearMap f.map_coact v
  have he : f (atPoint (quaternionicCompactProductComplexEval (s + m) s
      (quaternionicOrdinaryCompactProductHom s m ℂ g).1
      (quaternionicOrdinaryCompactProductHom s m ℂ g).2) δ.action v) =
      atPoint p (Z lam).coaction (f v) :=
    (congrArg f.toLinearMap
      ((congrArg (fun q ↦ atPoint q δ.action v) hpoint.symm).trans hsource.symm)).trans hn.symm
  exact (congrArg C he).trans
    (quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atSymplecticProduct s m g lam (f v))

end ClassicalFPP.SectionFive
