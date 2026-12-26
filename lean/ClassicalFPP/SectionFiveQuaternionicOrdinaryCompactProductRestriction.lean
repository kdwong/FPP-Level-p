import ClassicalFPP.SectionFiveQuaternionicOrdinaryProductCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactEvaluation
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRegularCoordinates
import ClassicalFPP.SectionFiveQuaternionicProductCoordinateExt

/-! Restriction of the ACTUAL compact centralizer coordinates to the prescribed finite product. -/

noncomputable section
open Matrix ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)

/-- The original defining matrix of product evaluation over any complex algebra. -/
theorem quaternionicOrdinaryCompactProductComplexEval_matrix
    {R : Type} [CommRing R] [Algebra ℂ R]
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) :
    (quaternionicCompactProductMatrix (s + m) s).map
      (quaternionicCompactProductComplexEval (s + m) s
        (quaternionicOrdinaryCompactProductHom s m R g).1
        (quaternionicOrdinaryCompactProductHom s m R g).2) =
      quaternionicOrdinaryCompactProductMatrix s m R g := by
  apply (quaternionicCompactBlockCoordinatesRing (Fin (s + m)) (Fin s) R).injective
  exact (quaternionicCompactProductComplexEval_blocks (s + m) s _ _).trans
    ((quaternionicCompactBlockCoordinatesRing (Fin (s + m)) (Fin s) R).apply_symm_apply _).symm

local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "D" => quaternionicOrdinaryPrescribedProductCoordinates s m
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "U" => quaternionicOrdinaryPrescribedUniversal s m
local notation "I" => quaternionicLieCentralizerHopfIdeal (s + m) s H
private local instance : CommRing A := inferInstance
private local instance : Algebra ℂ A := inferInstance
private local instance : Module ℂ A := Algebra.toModule
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : CommRing D := inferInstance
private local instance : Algebra ℂ D := inferInstance
private local instance : Module ℂ D := Algebra.toModule

private def universal_eval : A →ₐ[ℂ] D :=
  quaternionicCompactProductComplexEval (s + m) s
    (quaternionicOrdinaryCompactProductHom s m D U).1
    (quaternionicOrdinaryCompactProductHom s m D U).2

private theorem universal_eval_point (q : D →ₐ[ℂ] ℂ) :
    q.comp (universal_eval s m) =
      (quaternionicOrdinaryCompactProductEval s m d
        (quaternionicOrdinaryCompactProductScalarMap s m q.toRingHom U)).comp (r).toAlgHom := by
  apply quaternionicCompactProductCoordinate_ext (s + m) s
  change ((quaternionicCompactProductMatrix (s + m) s).map (universal_eval s m)).map q = _
  dsimp only [universal_eval]
  rw [quaternionicOrdinaryCompactProductComplexEval_matrix]
  exact (quaternionicOrdinaryCompactProductMatrix_map s m q.toRingHom U).trans
    (quaternionicOrdinaryCompactProductEval_matrix s m d _).symm

private theorem universal_eval_kernel : (I).toIdeal ≤ RingHom.ker (universal_eval s m).toRingHom := by
  intro a ha
  change universal_eval s m a = 0
  apply quaternionicOrdinaryPrescribedProductCoordinates_pointSeparation s m
  intro q
  have hz : (r).toAlgHom a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  calc
    q (universal_eval s m a) = quaternionicOrdinaryCompactProductEval s m d
        (quaternionicOrdinaryCompactProductScalarMap s m q.toRingHom U) ((r).toAlgHom a) :=
      AlgHom.congr_fun (universal_eval_point s m q) a
    _ = 0 := by rw [hz, map_zero]
    _ = q 0 := (map_zero q).symm

/-- The actual centralizer coordinate algebra restricts to the EXISTING
finite tensor of the independent compact factors. No reducedness is assumed. -/
def quaternionicResidualOrdinaryCompactProductRestriction : B →ₐ[ℂ] D :=
  Ideal.Quotient.liftₐ (I).toIdeal (universal_eval s m) (universal_eval_kernel s m)

theorem quaternionicResidualOrdinaryCompactProductRestriction_matrix :
    (quaternionicCompactProductMatrix (s + m) s).map
      ((quaternionicResidualOrdinaryCompactProductRestriction s m).comp (r).toAlgHom) =
      quaternionicOrdinaryCompactProductMatrix s m D U :=
  quaternionicOrdinaryCompactProductComplexEval_matrix s m U

end ClassicalFPP.SectionFive
