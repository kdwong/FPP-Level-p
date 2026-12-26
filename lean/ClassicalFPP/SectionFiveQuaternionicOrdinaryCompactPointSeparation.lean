import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProductRestriction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactPointExhaustion

/-! Faithfulness of the prescribed product coordinates and point separation of the ACTUAL compact centralizer. -/

noncomputable section
open Matrix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "D" => quaternionicOrdinaryPrescribedProductCoordinates s m
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "U" => quaternionicOrdinaryPrescribedUniversal s m
local notation "rho" => quaternionicResidualOrdinaryCompactProductRestriction s m
private local instance : CommRing A := inferInstance
private local instance : Algebra ℂ A := inferInstance
private local instance : Module ℂ A := Algebra.toModule
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : Algebra ℝ B := inferInstance
private local instance : IsScalarTower ℝ ℂ B := inferInstance
private local instance : CommRing D := inferInstance
private local instance : Algebra ℂ D := inferInstance
private local instance : Module ℂ D := Algebra.toModule

private def universal_factors :
    (Fin s → Matrix.symplecticGroup (Fin 1) B) × Matrix.symplecticGroup (Fin m) B :=
  (quaternionicResidualOrdinaryCompactPoint_exhaustion s m B (AlgHom.id ℂ B)).choose

private theorem universal_factors_ambient :
    (r).toAlgHom = quaternionicCompactProductComplexEval (s + m) s
      (quaternionicOrdinaryCompactProductHom s m B (universal_factors s m)).1
      (quaternionicOrdinaryCompactProductHom s m B (universal_factors s m)).2 := by
  have hh := (quaternionicResidualOrdinaryCompactPoint_exhaustion s m B (AlgHom.id ℂ B)).choose_spec
  simpa only [AlgHom.id_comp, universal_factors] using hh

/-- Evaluation on the universally obtained actual factors is a reverse algebra map. -/
def quaternionicResidualOrdinaryCompactProductRetraction : D →ₐ[ℂ] B :=
  quaternionicOrdinaryPrescribedProductEval s m (universal_factors s m)

theorem quaternionicResidualOrdinaryCompactProductRetraction_comp_restriction :
    (quaternionicResidualOrdinaryCompactProductRetraction s m).comp rho = AlgHom.id ℂ B := by
  apply Ideal.Quotient.algHom_ext ℂ
  apply quaternionicCompactProductCoordinate_ext (s + m) s
  change ((quaternionicCompactProductMatrix (s + m) s).map
    ((rho).comp (r).toAlgHom)).map (quaternionicResidualOrdinaryCompactProductRetraction s m) =
      (quaternionicCompactProductMatrix (s + m) s).map (r).toAlgHom
  rw [quaternionicResidualOrdinaryCompactProductRestriction_matrix]
  change (quaternionicOrdinaryCompactProductMatrix s m D U).map
    (quaternionicResidualOrdinaryCompactProductRetraction s m).toRingHom = _
  rw [quaternionicOrdinaryCompactProductMatrix_map]
  have hg : quaternionicOrdinaryCompactProductScalarMap s m
      (quaternionicResidualOrdinaryCompactProductRetraction s m).toRingHom U = universal_factors s m :=
    quaternionicOrdinaryPrescribedProductEval_universal s m (universal_factors s m)
  rw [hg, universal_factors_ambient, quaternionicOrdinaryCompactProductComplexEval_matrix]

/-- Restriction to the prescribed product is faithful on the ACTUAL coordinate quotient. -/
theorem quaternionicResidualOrdinaryCompactProductRestriction_injective : Function.Injective rho := by
  have hleft : Function.LeftInverse (quaternionicResidualOrdinaryCompactProductRetraction s m) rho :=
    fun x ↦ AlgHom.congr_fun (quaternionicResidualOrdinaryCompactProductRetraction_comp_restriction s m) x
  exact hleft.injective

/-- Complex algebraic points separate the ACTUAL original compact inducing algebra in every rank. -/
theorem quaternionicResidualOrdinaryCompactAlgebraicPointsSeparate : AlgebraicPointsSeparate B := by
  intro a b hab
  apply quaternionicResidualOrdinaryCompactProductRestriction_injective s m
  apply quaternionicOrdinaryPrescribedProductCoordinates_pointSeparation s m
  intro q
  exact hab (q.comp rho)

end ClassicalFPP.SectionFive
